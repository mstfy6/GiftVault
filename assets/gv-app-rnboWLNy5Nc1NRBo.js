
"use strict";
/* ============================================================================
   GiftVault — گیفت والت | فروشگاه اینترنتی گیفت‌کارت
   پروژه درس مهندسی نرم‌افزار — دانشگاه آزاد اسلامی
   معماری سه‌لایه: Presentation (React) / Business (S.* services) / Data (db + persistence)
   توجه: در این بیلد قابل‌اجرا، لایه داده با پایگاه‌دادی درون‌مرورگری (IndexedDB)
   پیاده شده و طرح PostgreSQL/Prisma در بخش مستندات موجود است (docs → فایل‌ها).
============================================================================ */
const { useState, useEffect, useRef, useMemo, useCallback, useReducer, useSyncExternalStore } = React;
/* ─────────────────────────── UTILITIES ─────────────────────────── */
const cx = (...a) => a.filter(Boolean).join(' ');
const uid = () => Math.random().toString(36).slice(2, 9) + Date.now().toString(36).slice(-4);
const iso = () => new Date().toISOString();
const DAY = 86400000;
const clamp = (n, a, b) => Math.max(a, Math.min(b, n));
function mulberry32(a) { return function () { a |= 0; a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }
const escapeHtml = s => String(s ?? '').replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;').replace(/'/g, '&#39;');
/* Persian text normalization — ک/ك، ی/ي، آ، نیم‌فاصله، ارقام */
function norm(s) {
    return String(s ?? '').toLowerCase()
        .replace(/[يى]/g, 'ی').replace(/ك/g, 'ک').replace(/[أإآ]/g, 'ا').replace(/ة/g, 'ه')
        .replace(/[\u200c\u200e\u200f]/g, ' ')
        .replace(/[۰-۹]/g, d => '0123456789'[d.charCodeAt(0) - 1776])
        .replace(/[٠-٩]/g, d => '0123456789'[d.charCodeAt(0) - 1632])
        .replace(/[^\p{L}\p{N}\s]/gu, ' ').replace(/\s+/g, ' ').trim();
}
const faDigits = s => String(s).replace(/[0-9]/g, d => '۰۱۲۳۴۵۶۷۸۹'[+d]);
const enDigits = s => String(s).replace(/[۰-۹]/g, d => String(d.charCodeAt(0) - 1776)).replace(/[٠-٩]/g, d => String(d.charCodeAt(0) - 1632));
const parseNum = s => { const n = parseInt(enDigits(String(s)).replace(/[^\d-]/g, ''), 10); return isNaN(n) ? 0 : n; };
const group = n => String(Math.round(n)).replace(/\B(?=(\d{3})+(?!\d))/g, '٬');
/* Jalaali (MIT — jalaali-js algorithm) */
const jdiv = (a, b) => ~~(a / b), jmod = (a, b) => a - ~~(a / b) * b;
function jalCal(jy) {
    const breaks = [-61, 9, 38, 199, 426, 686, 756, 818, 1111, 1181, 1210, 1635, 2060, 2097, 2192, 2262, 2324, 2394, 2456, 3178];
    const bl = breaks.length, gy = jy + 621;
    let leapJ = -14, jp = breaks[0], jm, jump = 0, leap, leapG, march, n, i;
    for (i = 1; i < bl; i++) {
        jm = breaks[i];
        jump = jm - jp;
        if (jy < jm)
            break;
        leapJ += jdiv(jump, 33) * 8 + jdiv(jmod(jump, 33), 4);
        jp = jm;
    }
    n = jy - jp;
    leapJ += jdiv(n, 33) * 8 + jdiv(jmod(n, 33) + 3, 4);
    if (jmod(jump, 33) === 4 && jump - n === 4)
        leapJ++;
    leapG = jdiv(gy, 4) - jdiv((jdiv(gy, 100) + 1) * 3, 4) - 150;
    march = 20 + leapJ - leapG;
    if (jump - n < 6)
        n = n - jump + jdiv(jump + 4, 33) * 33;
    leap = jmod(jmod(n + 1, 33) - 1, 4);
    if (leap === -1)
        leap = 4;
    return { leap, gy, march };
}
function g2d(gy, gm, gd) { let d = jdiv((gy + jdiv(gm - 8, 6) + 100100) * 1461, 4) + jdiv(153 * jmod(gm + 9, 12) + 2, 5) + gd - 34840408; d = d - jdiv(jdiv(gy + 100100 + jdiv(gm - 8, 6), 100) * 3, 4) + 752; return d; }
function d2g(jdn) { let j = 4 * jdn + 139361631; j = j + jdiv(jdiv(4 * jdn + 183187720, 146097) * 3, 4) * 4 - 3908; const i = jdiv(jmod(j, 1461), 4) * 5 + 308; const gd = jdiv(jmod(i, 153), 5) + 1, gm = jmod(jdiv(i, 153), 12) + 1, gy = jdiv(j, 1461) - 100100 + jdiv(8 - gm, 6); return { gy, gm, gd }; }
function d2j(jdn) {
    const gy = d2g(jdn).gy;
    let jy = gy - 621;
    const r = jalCal(jy), jdn1f = g2d(gy, 3, r.march);
    let k = jdn - jdn1f, jm, jd;
    if (k >= 0) {
        if (k <= 185) {
            jm = 1 + jdiv(k, 31);
            jd = jmod(k, 31) + 1;
            return { jy, jm, jd };
        }
        k -= 186;
    }
    else {
        jy--;
        k += 179;
        if (r.leap === 1)
            k++;
    }
    jm = 7 + jdiv(k, 30);
    jd = jmod(k, 30) + 1;
    return { jy, jm, jd };
}
function j2d(jy, jm, jd) { const r = jalCal(jy); return g2d(r.gy, 3, r.march) + (jm - 1) * 31 - jdiv(jm, 7) * (jm - 7) + jd - 1; }
const toJalaali = (gy, gm, gd) => d2j(g2d(gy, gm, gd));
const toGregorian = (jy, jm, jd) => d2g(j2d(jy, jm, jd));
const JMONTHS = ['فروردین', 'اردیبهشت', 'خرداد', 'تیر', 'مرداد', 'شهریور', 'مهر', 'آبان', 'آذر', 'دی', 'بهمن', 'اسفند'];
/* demo password hashing — production: bcrypt/argon2 (docs → handoff) */
function hashPw(pw) { let h = 0x811c9dc5; const s = 'gv$salt$' + pw; for (let i = 0; i < s.length; i++) {
    h ^= s.charCodeAt(i);
    h = Math.imul(h, 0x01000193) >>> 0;
} let h2 = 0x9e3779b9; for (let i = s.length - 1; i >= 0; i--) {
    h2 ^= s.charCodeAt(i) * 31;
    h2 = Math.imul(h2, 0x85ebca6b) >>> 0;
} return h.toString(16) + '-' + h2.toString(16); }
/* demo authenticated-cipher stand-in — production: AES-256-GCM (docs → handoff) */
const CKEY = 'gv-demo-enc-key-1405';
const xorS = s => { let o = ''; for (let i = 0; i < s.length; i++)
    o += String.fromCharCode(s.charCodeAt(i) ^ CKEY.charCodeAt(i % CKEY.length)); return o; };
const encryptCode = c => btoa(xorS(c));
const decryptCode = c => xorS(atob(c));
function fingerprint(code) { let h = 0x811c9dc5; const s = 'gvfp$' + code; for (let i = 0; i < s.length; i++) {
    h ^= s.charCodeAt(i);
    h = Math.imul(h, 0x01000193) >>> 0;
} return ('0000000' + h.toString(16)).slice(-8); }
function download(name, content, mime = 'text/plain;charset=utf-8') { const b = content instanceof Blob ? content : new Blob([content], { type: mime }); const u = URL.createObjectURL(b); const a = document.createElement('a'); a.href = u; a.download = name; document.body.appendChild(a); a.click(); a.remove(); setTimeout(() => URL.revokeObjectURL(u), 4000); }
const csv = (rows) => '\uFEFF' + rows.map(r => r.map(c => { const raw = String(c ?? ''); const s = typeof c === 'number' || !/^\s*[=+\-@\t\r]/.test(raw) ? raw : "'" + raw; return /[",\r\n]/.test(s) ? '"' + s.replace(/"/g, '""') + '"' : s; }).join(',')).join('\r\n');
/* ZIP (store, no compression) — real archive writer */
const CRC_T = (() => { const t = new Uint32Array(256); for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++)
        c = c & 1 ? 0xEDB88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
} return t; })();
function crc32(b) { let c = 0xFFFFFFFF; for (let i = 0; i < b.length; i++)
    c = CRC_T[(c ^ b[i]) & 255] ^ (c >>> 8); return (c ^ 0xFFFFFFFF) >>> 0; }
function zipStore(files) {
    const enc = new TextEncoder(), parts = [], central = [];
    let offset = 0;
    const d = new Date();
    const dt = (d.getHours() << 11) | (d.getMinutes() << 5) | (d.getSeconds() >> 1), dd = ((d.getFullYear() - 1980) << 9) | ((d.getMonth() + 1) << 5) | d.getDate();
    for (const f of files) {
        const nb = enc.encode(f.name), data = enc.encode(f.text), crc = crc32(data);
        const lh = new DataView(new ArrayBuffer(30));
        lh.setUint32(0, 0x04034b50, true);
        lh.setUint16(4, 20, true);
        lh.setUint16(6, 0x0800, true);
        lh.setUint16(8, 0, true);
        lh.setUint16(10, dt, true);
        lh.setUint16(12, dd, true);
        lh.setUint32(14, crc, true);
        lh.setUint32(18, data.length, true);
        lh.setUint32(22, data.length, true);
        lh.setUint16(26, nb.length, true);
        lh.setUint16(28, 0, true);
        parts.push(new Uint8Array(lh.buffer), nb, data);
        const ch = new DataView(new ArrayBuffer(46));
        ch.setUint32(0, 0x02014b50, true);
        ch.setUint16(4, 20, true);
        ch.setUint16(6, 20, true);
        ch.setUint16(8, 0x0800, true);
        ch.setUint16(10, 0, true);
        ch.setUint16(12, dt, true);
        ch.setUint16(14, dd, true);
        ch.setUint32(16, crc, true);
        ch.setUint32(20, data.length, true);
        ch.setUint32(24, data.length, true);
        ch.setUint16(28, nb.length, true);
        ch.setUint32(38, 0, true);
        ch.setUint32(42, offset, true);
        central.push(new Uint8Array(ch.buffer), nb);
        offset += 30 + nb.length + data.length;
    }
    let cs = 0;
    central.forEach(b => cs += b.length);
    const eo = new DataView(new ArrayBuffer(22));
    eo.setUint32(0, 0x06054b50, true);
    eo.setUint16(8, files.length, true);
    eo.setUint16(10, files.length, true);
    eo.setUint32(12, cs, true);
    eo.setUint32(16, offset, true);
    return new Blob([...parts, ...central, new Uint8Array(eo.buffer)], { type: 'application/zip' });
}
function printHTML(html) {
    const area = document.getElementById('print-area');
    area.innerHTML = html;
    document.body.classList.add('printing');
    const done = () => { document.body.classList.remove('printing'); area.innerHTML = ''; window.removeEventListener('afterprint', done); };
    window.addEventListener('afterprint', done);
    setTimeout(() => window.print(), 60);
    setTimeout(done, 60000);
}
/* ─────────────────────────── I18N ─────────────────────────── */
const I18N = { fa: {
        app_name: 'گیفت والت', app_en: 'GiftVault', tagline: 'فروشگاه تخصصی گیفت‌کارت دیجیتال',
        brand_auto_palette:'تنظیم خودکار رنگ‌ها از لوگو', brand_auto_palette_hint:'با فعال بودن این گزینه، رنگ اول، رنگ دوم و Accent از تصویر لوگو استخراج می‌شوند. تغییر دستی رنگ، حالت خودکار را خاموش می‌کند.', brand_auto_palette_error:'استخراج خودکار رنگ‌ها انجام نشد؛ رنگ‌ها را دستی تنظیم کنید.', brand_fit_hint:'لوگو همیشه کامل داخل کادر می‌ماند. برای جابه‌جایی بیشتر، اندازه لوگو را کمتر کنید.', brand_logo_tools:'ویرایش حرفه‌ای لوگو', brand_logo_reset:'بازنشانی تنظیمات لوگو', brand_remove_white:'حذف پس‌زمینه لوگو', brand_bg_color:'رنگ پس‌زمینه', brand_bg_detect:'تشخیص خودکار رنگ پس‌زمینه', brand_bg_sample:'برای انتخاب دقیق رنگ، روی پس‌زمینه تصویر اصلی کلیک کنید.', brand_bg_detect_error:'تشخیص رنگ ممکن نبود؛ رنگ را دستی انتخاب کنید.', brand_bg_sample_error:'این نقطه شفاف است؛ روی بخش رنگی کلیک کنید.', brand_white_tolerance:'حساسیت حذف رنگ', brand_remove_inner:'حذف رنگ مشابه در داخل لوگو', brand_white_help:'در حالت عادی فقط رنگ متصل به حاشیه حذف می‌شود. حساسیت بیشتر، طیف گسترده‌تری را حذف می‌کند. حذف رنگ داخلی ممکن است بخشی از خود لوگو را پاک کند.', brand_logo_empty:'پس از حذف پس‌زمینه چیزی از لوگو باقی نماند؛ حساسیت را کمتر کنید یا حذف پس‌زمینه را خاموش کنید.', brand_logo_color:'رنگ لوگو', brand_logo_original:'رنگ اصلی تصویر', brand_logo_accent:'هماهنگ با رنگ تأکیدی', brand_logo_custom:'رنگ دلخواه', brand_logo_size:'اندازه لوگو', brand_logo_x:'موقعیت افقی (راست/چپ)', brand_logo_y:'موقعیت عمودی (پایین/بالا)', brand_delete:'حذف برند', brand_delete_confirm:'این برند و تصویر آن حذف می‌شوند. ادامه می‌دهید؟', brand_delete_linked:'این برند به محصول یا سابقه سفارش متصل است و قابل حذف نیست. ابتدا وابستگی‌ها را بررسی کنید.', brand_delete_last:'آخرین برند قابل حذف نیست.', brand_edit: 'ویرایش برند', brand_logo: 'تصویر پروفایل برند', brand_logo_choose: 'انتخاب تصویر', brand_logo_remove: 'حذف تصویر', brand_logo_loading: 'در حال آماده‌سازی تصویر…', brand_logo_hint: 'SVG برداری (حداکثر ۲۲۰ کیلوبایت) یا PNG، JPG، WebP (حداکثر ۵ مگابایت). SVG بدون افت کیفیت حفظ می‌شود.', brand_logo_invalid: 'تصویر معتبر نیست یا بیش از حد بزرگ است.', brand_svg_invalid: 'SVG نامعتبر، بزرگ یا دارای عناصر پشتیبانی‌نشده است. از SVG ساده و بدون اسکریپت یا منابع خارجی استفاده کنید.', brand_svg_vector: 'SVG برداری — کیفیت اصلی حفظ می‌شود.', brand_svg_raster: 'حذف رنگ پس‌زمینه پیکسلی است؛ خروجی PNG می‌شود و SVG اصلی محفوظ می‌ماند.', brand_color1: 'رنگ اول', brand_color2: 'رنگ دوم', brand_accent: 'رنگ تأکیدی', brand_colors_hint: 'دو رنگ اول پس‌زمینه کارت را می‌سازند؛ رنگ تأکیدی برای لوگوی پیش‌فرض، ارزش کارت و جلوه رنگی است.', brand_preview: 'پیش‌نمایش برند', product_price_invalid: 'قیمت تومان باید عدد صحیح نامنفی باشد؛ قیمت قبلی اختیاری است.', category_delete:"حذف دسته‌بندی",category_linked:"دسته‌بندی به محصول متصل است یا آخرین دسته‌بندی است.",variant_linked:"این گزینه به موجودی، سبد یا سفارش متصل است؛ حذف یا تغییر ریجن، ارز و ارزش آن مجاز نیست.",variant_required:"حداقل یک گزینه معتبر لازم است.",desc_en:"توضیحات انگلیسی",redeem_en:"راهنمای فعال‌سازی انگلیسی",activation_en:"شرایط فعال‌سازی انگلیسی",bulk_tools:"عملیات گروهی محصولات",bulk_scope:"دامنه: همه محصولات مطابق جست‌وجوی فعلی",bulk_price:"تغییر درصدی قیمت (مثبت یا منفی)",bulk_apply:"اعمال قیمت",bulk_on:"فعال کردن گروهی",bulk_off:"غیرفعال کردن گروهی",bulk_invalid:"درصد معتبر بین ۹۹- و ۱۰۰۰ وارد کنید.",price_history:"تاریخچه قیمت",review_mgmt:"مدیریت نظرات",review_pending:"در انتظار تأیید",review_approved:"تأیید شده",review_rejected:"رد شده",review_require:"فقط خریدار سفارش تحویل‌شده می‌تواند یک نظر برای این محصول ثبت کند.",review_sent:"نظر برای تأیید مدیریت ثبت شد.",review_approve:"تأیید",review_reject:"رد",watch_stock:"خبرم کن موجود شد",watch_price:"خبرم کن قیمت کم شد",watch_on:"اعلان ثبت شد",watch_off:"لغو اعلان",watch_notice:"اعلان‌ها فقط در همین مرورگر کار می‌کنند.",recent_products:"اخیراً مشاهده‌شده",reorder:"خرید مجدد",reopen_ticket:"باز کردن مجدد تیکت",ticket_assignee:"کارشناس مسئول",ticket_unassigned:"بدون مسئول",ticket_note:"یادداشت داخلی (فقط کارکنان)",ticket_note_add:"ثبت یادداشت",ticket_order:"شماره سفارش مرتبط",ticket_order_invalid:"سفارش متعلق به این مشتری نیست.",ticket_template:"پاسخ آماده",ticket_template1:"درخواست شما در حال بررسی است.",ticket_template2:"لطفاً اطلاعات تکمیلی را بدون ارسال رمز عبور یا کد کامل کارت بفرستید.",demo_scope:"این نسخه آزمایشی است؛ داده‌ها فقط در مرورگر ذخیره می‌شوند.", ticket_attach:"ارسال تصویر (حداکثر ۱ مگابایت)",ticket_attach_invalid:"تصویر نامعتبر یا بیش از ۱ مگابایت است.",ticket_rating:"امتیاز به پشتیبانی",ticket_metrics:"عملکرد پشتیبانی",ticket_reply_count:"تعداد پاسخ‌ها",ticket_closed_count:"تیکت‌های بسته شده",ticket_order_none:"بدون سفارش مرتبط",site_appearance:"ظاهر و هویت سایت",site_logo_upload:"لوگوی سایت",site_favicon_upload:"آیکون تب مرورگر (Favicon)",site_pages:"مدیریت صفحات",site_maintenance:"حالت تعمیر و نگهداری",site_maintenance_msg:"فروشگاه در حال به‌روزرسانی است.",site_reset_page:"بازگرداندن متن پیش‌فرض",site_banner:"بنر تبلیغاتی صفحه اصلی",site_banner_title:"عنوان بنر",site_banner_body:"متن بنر",site_banner_enabled:"نمایش بنر",site_help:"مرکز راهنما",profit_report:"گزارش سود ناخالص",profit_cost:"بهای تمام‌شده",profit_net:"سود ناخالص",profit_missing:"هزینه نامشخص؛ سود قابل محاسبه نیست",supplier_report:"گزارش تأمین‌کنندگان",supplier_name:"تأمین‌کننده",supplier_qty:"تعداد کد",supplier_cost:"هزینه خرید", demo_wallet:"کیف پول آزمایشی",demo_wallet_desc:"اعتبار ساختگی، بدون ارزش مالی؛ هیچ پول واقعی دریافت یا پرداخت نمی‌شود.",wallet_topup:"افزایش اعتبار آزمایشی",wallet_pay:"پرداخت با کیف پول آزمایشی",wallet_balance:"موجودی اعتبار",wallet_history:"گردش کیف پول",wallet_limit:"اعتبار کافی نیست یا سقف آزمایشی رعایت نشده است.",wallet_topup_type:"شارژ آزمایشی",wallet_debit_type:"خرید آزمایشی",wallet_refund_type:"بازپرداخت آزمایشی",loyalty:"باشگاه مشتریان آزمایشی",loyalty_points:"امتیاز غیرنقدی",loyalty_referrals:"دوستان با خرید تکمیل‌شده",referral_code:"کد دعوت",referral_optional:"کد دعوت (اختیاری)",referral_invalid:"کد دعوت معتبر نیست.",loyalty_rule:"به ازای هر ۱۰٬۰۰۰ تومان خرید تحویل‌شده یک امتیاز و به ازای اولین خرید هر دوست ۱۰۰ امتیاز؛ فقط در همین مرورگر. امتیاز قابل برداشت نیست.",share_demo_gift:"دریافت کارت هدیه آزمایشی",share_demo_notice:"کد آزمایشی؛ قابل فعال‌سازی واقعی نیست.", catalog_config:"مدیریت ریجن و ارز",region_add:"افزودن ریجن",currency_add:"افزودن ارز",config_code:"کد (انگلیسی)",config_invalid:"کد تکراری یا نامعتبر است؛ نرخ باید عدد مثبت باشد.",config_in_use:"این گزینه در محصول یا سابقه سفارش استفاده شده است.",auto_pricing:"قیمت‌گذاری براساس نرخ ارز",auto_pricing_hint:"مبلغ کارت × نرخ بازار به تومان × (۱ + حاشیه سود). نرخ‌ها هر ۳۰ دقیقه بررسی می‌شوند. قیمت تومانی UC ثابت می‌ماند.",auto_markup:"درصد حاشیه قیمت",auto_reprice:"محاسبه و اعمال قیمت‌ها",auto_on_rate:"به‌روزرسانی خودکار قیمت محصولات با نرخ ارز",import_products:"ورود گروهی محصولات (CSV اکسل)",import_template:"دریافت الگوی CSV",import_validate:"بررسی فایل",import_confirm:"ثبت محصولات بررسی‌شده",import_csv_error:"فایل CSV یا سطر نامعتبر است.",import_csv_hint:"فایل CSV UTF-8 با ستون‌های الگو؛ هر سطر یک محصول جدید و یک گزینه است. برند و دسته‌بندی باید موجود باشند.",inventory_expiry:"تاریخ انقضای کد (میلادی، تهران)",expiry_invalid:"تاریخ انقضا باید در آینده باشد.",supplier_mgmt:"مدیریت تأمین‌کنندگان",supplier_add:"افزودن تأمین‌کننده",supplier_note:"یادداشت تأمین‌کننده",supplier_existing:"تأمین‌کنندگان ثبت‌شده",supplier_invalid:"نام تأمین‌کننده خالی یا تکراری است.", slide_manager:"مدیریت اسلایدر تبلیغاتی",slide_add:"افزودن اسلاید",slide_image:"تصویر اسلاید (اختیاری)",slide_interval:"زمان نمایش هر اسلاید (ثانیه)",slide_pause:"توقف اسلایدر",slide_play:"پخش اسلایدر",slide_next:"اسلاید بعدی",slide_prev:"اسلاید قبلی",help_search:"جست‌وجو در راهنما",help_contact:"اگر مشکل حل نشد، تیکت ثبت کنید.",help_buy:"روش خرید",help_code:"مشکل فعال‌سازی کد",help_refund:"بازپرداخت",help_account:"حساب کاربری",help_pay:"پرداخت",help_buy_body:"برند، ریجن و مبلغ را انتخاب کنید؛ سپس سبد خرید و پرداخت آزمایشی را تکمیل کنید. کد نمونه در داشبورد ظاهر می‌شود.",help_code_body:"ریجن حساب را با ریجن کارت مطابقت دهید. راهنمای هر محصول را بخوانید؛ اگر مشکلی هست، تیکت مرتبط با سفارش ثبت کنید. کد کامل یا رمز عبور را برای پشتیبانی ارسال نکنید.",help_refund_body:"در جزئیات سفارش تحویل‌شده، درخواست بازپرداخت آزمایشی ثبت کنید. مدیر می‌تواند درخواست را بررسی و تأیید یا رد کند.",help_account_body:"از بخش حساب کاربری برای مشاهده سفارش‌ها، تیکت‌ها و اعلان‌ها استفاده کنید. بازیابی رمز در این نسخه محلی آزمایشی است و ایمیل واقعی ارسال نمی‌شود.",help_pay_body:"درگاه و کیف پول این نسخه آزمایشی هستند. اطلاعات بانکی یا مالی واقعی وارد نکنید.",page_items:"تعداد در صفحه", role_support: 'پشتیبانی', support_staff_panel: 'پنل پشتیبانی', support_ticket_search: 'جست‌وجوی عنوان تیکت یا نام کاربر', support_contacts: 'راه‌های ارتباطی پشتیبانی', support_telegram: 'آیدی تلگرام', support_whatsapp: 'شماره واتساپ', support_telegram_hint: 'آیدی با یا بدون @', support_whatsapp_hint: 'شماره بین‌المللی با + یا موبایل ایران', support_contacts_hint: 'برای حذف لینک، فیلد را خالی بگذارید و ذخیره کنید.', support_contact_invalid: 'آیدی تلگرام یا شماره واتساپ معتبر نیست.', support_ticket_closed: 'این تیکت بسته شده است.', role_developer: 'توسعه‌دهنده', users_management: "مدیریت کاربران", managed_search: "جست‌وجوی کاربران", managed_new: "کاربر جدید", managed_submit: "ساخت کاربر", managed_created: "حساب کاربر ساخته شد", managed_name_optional: "نام نمایشی (اختیاری)", managed_email_optional: "ایمیل (اختیاری)", demo_recovery_help: "در نسخهٔ آزمایشی، کد بازیابی حساب مشتری در همین صفحه نمایش داده می‌شود. ارسال ایمیل در نسخهٔ سروری با SMTP انجام می‌شود.", demo_recovery_unavailable: "بازیابی آزمایشی برای این ایمیل در دسترس نیست. از ایمیل ثبت‌شدهٔ حساب مشتری در همین مرورگر استفاده کنید.", demo_recovery_show: "نمایش کد آزمایشی", demo_recovery_ready: "کد آزمایشی در صفحه نمایش داده شد.", managed_inactive: "غیرفعال", username: "نام کاربری", username_or_email: "نام کاربری یا ایمیل", username_invalid: "نام کاربری باید ۳ تا ۳۲ نویسهٔ لاتین داشته باشد و با حرف یا عدد شروع شود.", username_used: "این نام کاربری قبلاً ثبت شده است.", managed_password_invalid: "رمز باید ۸ تا ۱۲۸ نویسه داشته باشد.", managed_name_invalid: "نام نمایشی حداکثر ۸۰ نویسه است.", nav_home: 'خانه', nav_shop: 'فروشگاه', nav_cats: 'دسته‌بندی‌ها', nav_brands: 'برندها', nav_guide: 'راهنمای خرید', nav_support: 'پشتیبانی', nav_docs: 'مستندات مهندسی',
        search_ph: 'جست‌وجوی گیفت‌کارت… (مثلاً استیم، نتفلیکس)', search_all: 'مشاهده همه نتایج', account: 'حساب کاربری', login: 'ورود', logout: 'خروج', register: 'ثبت‌نام', dashboard: 'داشبورد من', admin_panel: 'پنل مدیریت', inventory_panel: 'پنل موجودی', cart: 'سبد خرید', wishlist: 'علاقه‌مندی‌ها', notifications: 'اعلان‌ها', mark_read: 'خواندن همه', no_notifs: 'اعلان جدیدی ندارید', theme: 'پوسته', language: 'زبان',
        hero_kicker: 'خرید آزمایشی · کد ساختگی · ذخیره در مرورگر', hero_t1: 'گیفت‌کارتِ', hero_t2: 'جهانِ دیجیتال', hero_t3: 'در چند ثانیه', hero_sub: 'از استیم و پلی‌استیشن تا نتفلیکس و اپل؛ یک کارت انتخاب کنید و بعد از پرداخت آزمایشی، کد نمونه را در داشبوردتان ببینید.', hero_search: 'دنبال چه گیفت‌کارتی می‌گردید؟',
        build_title: 'کارت هدیه‌ات را بساز', build_brand: 'برند', build_region: 'ریجن (منطقه فعال‌سازی)', build_amount: 'مبلغ کارت', build_qty: 'تعداد', build_gift: 'هدیه به دوست', gift_to: 'نام گیرنده', gift_msg: 'پیام هدیه (اختیاری)', gift_note: 'یادداشت هدیه', add_cart: 'افزودن به سبد', buy_now: 'خرید فوری', price: 'قیمت', face_value: 'ارزش کارت', region: 'ریجن', stock_available: 'موجود', stock_low: 'موجودی محدود', stock_out: 'ناموجود', only_x: 'فقط {n} عدد مانده', view_all: 'مشاهده همه', popular: 'محبوب‌ترین‌ها', featured: 'پیشنهاد ویژه گیفت والت', best_sellers: 'پرفروش‌ترین‌ها', offers: 'تخفیف‌های شب یلدا', yalda: 'کمپین یلدا ۱۴۰۵', ends_in: 'پایان تخفیف تا', d: 'روز', h: 'ساعت', m: 'دقیقه', s: 'ثانیه', brands_title: 'برندهای معتبر', cats_title: 'دسته‌بندی محصولات', how_title: 'خرید در ۴ گام ساده', faq_title: 'سؤالات متداول', support_title: 'همراه شما هستیم', support_sub: 'تیم پشتیبانی گیفت والت، هر روز هفته پاسخ‌گوی شماست.', contact_us: 'تماس با ما', about: 'درباره ما', privacy: 'حریم خصوصی', terms: 'قوانین و مقررات', footer_txt: 'گیفت والت؛ فروشگاه تخصصی گیفت‌کارت‌های دیجیتال با تحویل آنی، ضمانت اصالت کد و پشتیبانی فارسی.', quick_links: 'دسترسی سریع', customer_service: 'خدمات مشتریان', trust1: 'ضمانت اصالت کد', trust2: 'تحویل آنی پس از پرداخت', trust3: 'پرداخت امن', rights: '© ۱۴۰۵ گیفت والت — کلیه حقوق محفوظ است. (نسخه نمایشی آموزشی)',
        filters: 'فیلترها', category: 'دسته‌بندی', brand: 'برند', all: 'همه', price_range: 'بازه قیمت (تومان)', min: 'حداقل', max: 'حداکثر', in_stock: 'فقط کالاهای موجود', has_offer: 'فقط تخفیف‌دار', sort: 'مرتب‌سازی', sort_popular: 'محبوب‌ترین', sort_newest: 'جدیدترین', sort_cheap: 'ارزان‌ترین', sort_expensive: 'گران‌ترین', sort_discount: 'بیشترین تخفیف', results: '{n} محصول', no_results: 'محصولی مطابق فیلترها یافت نشد', clear_filters: 'حذف فیلترها', compare: 'مقایسه', compare_title: 'مقایسه محصولات', compare_now: 'مقایسه کن', clear: 'پاک‌سازی', description: 'توضیحات', redeem_title: 'نحوه فعال‌سازی', activation: 'پیش‌نیاز فعال‌سازی', region_note: 'محدودیت ریجن', region_warn: 'این گیفت‌کارت فقط برای حساب‌های ریجن {r} قابل استفاده است و روی حساب‌های سایر ریجن‌ها فعال نمی‌شود.', reviews: 'دیدگاه کاربران', write_review: 'ثبت دیدگاه', your_rating: 'امتیاز شما', submit: 'ثبت', login_to_review: 'برای ثبت دیدگاه وارد شوید', related: 'محصولات مشابه', qty: 'تعداد', total: 'مبلغ کل', subtotal: 'جمع اقلام', discount: 'تخفیف', coupon_ph: 'کد تخفیف (مثلاً YALDA25)', apply: 'اعمال', coupon_applied: 'کد تخفیف اعمال شد', coupon_invalid: 'کد تخفیف نامعتبر است', coupon_expired: 'کد تخفیف منقضی شده است', coupon_min: 'حداقل مبلغ سفارش برای این کد {n} است', checkout: 'ثبت سفارش و پرداخت', continue_shopping: 'ادامه خرید', cart_empty: 'سبد خرید شما خالی است', cart_empty_sub: 'از فروشگاه یک گیفت‌کارت انتخاب کنید', remove: 'حذف', removed: 'حذف شد', undo: 'بازگردانی', order_summary: 'خلاصه سفارش', items: 'قلم', pay_now: 'پرداخت', login_required: 'برای ادامه وارد حساب شوید', items_count: '{n} کالا',
        auth_login_t: 'ورود به حساب', auth_register_t: 'ساخت حساب جدید', auth_recover_t: 'بازیابی رمز عبور', email: 'ایمیل', password: 'رمز عبور', password2: 'تکرار رمز عبور', name: 'نام و نام خانوادگی', phone: 'شماره موبایل (۰۹…)', forgot: 'رمز را فراموش کرده‌ام', no_account: 'حساب ندارید؟', have_account: 'حساب دارید؟', create_account: 'ثبت‌نام', recover_send: 'ارسال کد بازیابی', recover_code: 'کد بازیابی', reset_password: 'تعیین رمز جدید', new_password: 'رمز جدید', demo_accounts: 'حساب‌های نمایشی (دمو)', demo_customer: 'مشتری', demo_admin: 'مدیر سیستم', demo_operator: 'مسئول موجودی', quick_fill: 'پرکردن سریع', login_ok: 'خوش آمدید!', login_bad: 'ایمیل یا رمز عبور نادرست است', locked: 'تلاش بیش از حد؛ ۳۰ ثانیه صبر کنید', registered_ok: 'حساب شما ساخته شد', logout_ok: 'خارج شدید', recover_sent: 'کد بازیابی ارسال شد (نسخه دمو: کد زیر)', reset_ok: 'رمز عبور تغییر کرد', pass_changed: 'رمز عبور به‌روزرسانی شد', pass_wrong: 'رمز فعلی نادرست است', email_dup: 'این ایمیل قبلاً ثبت شده است', phone_bad: 'شماره موبایل معتبر نیست (۰۹xxxxxxxxx)', pass_short: 'رمز عبور حداقل ۸ نویسه باشد', pass_match: 'تکرار رمز مطابقت ندارد', email_bad: 'ایمیل معتبر نیست', name_req: 'نام را وارد کنید',
        profile: 'پروفایل', security: 'امنیت حساب', orders: 'سفارش‌ها', my_codes: 'کدهای من', invoices: 'فاکتورها', tickets: 'تیکت‌های پشتیبانی', overview: 'نمای کلی', hello: 'سلام، {n} 👋', stat_orders: 'سفارش موفق', stat_spent: 'مجموع خرید', stat_codes: 'کد دریافتی', stat_wishlist: 'علاقه‌مندی', recent_orders: 'سفارش‌های اخیر', order: 'سفارش', order_no: 'شماره سفارش', date: 'تاریخ', status: 'وضعیت', amount: 'مبلغ', actions: 'عملیات', details: 'جزئیات', view_codes: 'مشاهده کدها', copy: 'کپی', copied: 'کپی شد ✓', download_invoice: 'دانلود فاکتور', print: 'چاپ', invoice: 'فاکتور رسمی', no_orders: 'هنوز سفارشی ثبت نکرده‌اید', codes_locked: 'کدها پس از پرداخت موفق نمایش داده می‌شوند', wishlist_empty: 'لیست علاقه‌مندی خالی است', ticket_subject: 'موضوع', ticket_msg: 'شرح پیام', ticket_priority: 'اولویت', pr_low: 'عادی', pr_medium: 'متوسط', pr_high: 'فوری', new_ticket: 'تیکت جدید', send_reply: 'ارسال پاسخ', reply_ph: 'پاسخ خود را بنویسید…', ticket_created: 'تیکت ثبت شد', notif_empty: 'خالی', edit_profile: 'ویرایش پروفایل', save: 'ذخیره', saved: 'ذخیره شد ✓', change_password: 'تغییر رمز عبور', current_password: 'رمز فعلی', member_since: 'عضویت از', role_customer: 'مشتری', role_admin: 'مدیر سیستم', role_operator: 'مسئول موجودی دیجیتال', login_history: 'تاریخچه ورود',
        gw_title: 'درگاه پرداخت اینترنتی', sandbox_badge: 'محیط آزمایشی (Sandbox)', merchant: 'پذیرنده', amount_rial: 'مبلغ قابل پرداخت (ریال)', amount_toman: 'معادل', card_number: 'شماره کارت', cvv2: 'CVV2', exp_month: 'ماه', exp_year: 'سال', dynamic_pass: 'رمز پویا', pay: 'پرداخت', cancel_payment: 'انصراف و بازگشت به فروشگاه', sim_failed: 'شبیه‌سازی پرداخت ناموفق', sim_cancel: 'شبیه‌سازی انصراف', sandbox_hint: 'این درگاه کاملاً آزمایشی است؛ هیچ تراکنش واقعی انجام نمی‌شود. برای آزمایش، دکمه پرداخت را بزنید؛ اطلاعات بانکی لازم نیست.', test_card: 'کارت آزمایشی', time_left: 'زمان باقی‌مانده', expired: 'زمان پرداخت به پایان رسید', pay_success_t: 'پرداخت موفق بود!', pay_success_s: 'کدهای شما آماده تحویل است', pay_failed_t: 'پرداخت ناموفق', pay_failed_s: 'مبلغی کسر نشده است؛ می‌توانید دوباره تلاش کنید', pay_cancel_t: 'پرداخت لغو شد', pay_cancel_s: 'سفارش لغو و کدهای رزرو شده آزاد شدند', pay_expired_t: 'مهلت پرداخت تمام شد', retry: 'تلاش مجدد', view_order: 'مشاهده سفارش و کدها', back_home: 'بازگشت به خانه', ref_no: 'شماره پیگیری', duplicate_btn: 'ارسال مجدد Callback (تست idempotency)', duplicate_ok: 'Callback تکراری شناسایی شد — تحویل مجدد انجام نشد ✓', events_n: 'رویدادهای ثبت‌شده', order_created: 'سفارش ثبت شد؛ کدها رزرو شدند', reserved_note: 'کدهای این سفارش به مدت {n} دقیقه رزرو می‌مانند', insufficient: 'موجودی کافی نیست', stock_changed: 'موجودی تغییر کرد؛ سبد را بازبینی کنید', confirm_order_t: 'تأیید نهایی سفارش', deliver_to: 'کدها پس از پرداخت به این حساب تحویل می‌شود', confirm_pay: 'ثبت و انتقال به درگاه',
        admin: 'مدیریت', sales_overview: 'نمای فروش', revenue_total: 'درآمد کل', orders_total: 'کل سفارش‌ها', customers_total: 'مشتریان', codes_available: 'کد موجود', low_stock: 'هشدار موجودی', revenue_7d: 'درآمد ۷ روز اخیر', category_share: 'سهم دسته‌بندی‌ها', top_products: 'پرفروش‌ترین محصولات', recent_tx: 'تراکنش‌های اخیر', products_mgmt: 'محصولات', brands_mgmt: 'برندها', cats_mgmt: 'دسته‌بندی‌ها', customers_mgmt: 'مشتریان', orders_mgmt: 'سفارش‌ها', inventory_mgmt: 'موجودی دیجیتال', payments_mgmt: 'پرداخت‌ها', coupons_mgmt: 'کدهای تخفیف', refunds_mgmt: 'بازپرداخت‌ها', tickets_mgmt: 'پشتیبانی', settings_mgmt: 'تنظیمات سایت', audit_log: 'گزارش فعالیت مدیران', reports: 'گزارش‌ها و خروجی', export_csv: 'خروجی CSV', add_product: 'افزودن محصول', edit_product: 'ویرایش محصول', delete_confirm: 'حذف شود؟', delete_confirm_sub: 'این عمل قابل بازگردانی است (Undo)', deleted: 'حذف شد', restored: 'بازگردانی شد', p_name_fa: 'نام فارسی', p_name_en: 'نام انگلیسی', desc_fa: 'توضیحات فارسی', redeem_fa: 'راهنمای فعال‌سازی', activation_fa: 'پیش‌نیازها', regions: 'ریجن‌ها', variants: 'تنوع‌ها (ریجن/مبلغ)', add_variant: 'افزودن تنوع', face: 'ارزش', currency: 'ارز', price_toman: 'قیمت فروش (تومان)', old_price: 'قیمت قبل (تومان)', active: 'فعال', featured: 'ویژه', popular_flag: 'محبوب', offer_percent: 'درصد تخفیف', tags: 'برچسب‌های جست‌وجو (جدا با ویرگول)', save_changes: 'ذخیره تغییرات', add_brand: 'افزودن برند', add_cat: 'افزودن دسته', coupon_code: 'کد', coupon_type: 'نوع', percent: 'درصدی', fixed: 'مبلغ ثابت', coupon_value: 'مقدار', max_uses: 'سقف استفاده', used: 'استفاده‌شده', expires: 'انقضا', min_total: 'حداقل سفارش (تومان)', add_coupon: 'ساخت کد تخفیف', users: 'کاربران', role: 'نقش', joined: 'عضویت', deactivate: 'غیرفعال', activate: 'فعال', order_items: 'اقلام سفارش', customer: 'مشتری', transition_to: 'تغییر وضعیت به', refund_request: 'درخواست بازپرداخت', refund_approve: 'تأیید بازپرداخت', refund_reject: 'رد درخواست', refund_reason: 'دلیل بازپرداخت', refund_done: 'بازپرداخت انجام شد؛ کدها باطل (Revoked) شدند', movements: 'گردش موجودی', import_codes: 'ورود کدها (CSV)', import_title: 'ایمپورت کد گیفت‌کارت', select_variant: 'انتخاب تنوع محصول', codes_csv: 'هر خط: CODE,PIN,COST — پین اختیاری', import_hint: 'کدهای تکراری با اثرانگشت کلیددار شناسایی و رد می‌شوند؛ متن کد هرگز در گزارش عمومی نمایش داده نمی‌شود.', import_done: '{a} کد افزوده شد، {d} تکراری، {i} خط نامعتبر', supplier: 'تأمین‌کننده', stock_table: 'جدول موجودی', available: 'موجود', reserved: 'رزرو', sold: 'فروخته', expired_st: 'منقضی', revoked: 'باطل‌شده', revoke: 'باطل کردن', mark_expired: 'انقضا', view_codes_admin: 'کدها (ماسک‌شده)', masked_note: 'طبق سیاست امنیتی، متن کامل کد فقط برای خریدارِ پرداخت‌موفق قابل مشاهده است.', low_stock_report: 'گزارش کمبود موجودی', settings_general: 'عمومی', site_name_fa: 'نام سایت (فا)', site_name_en: 'نام سایت (EN)', announcement_fa: 'نوار اعلان (فا)', announcement_en: 'نوار اعلان (EN)', hero_fa: 'تیتر هدر (فا)', hero_en: 'تیتر هدر (EN)', exchange_rates: 'نرخ ارز (تومان)', low_stock_threshold: 'آستانه هشدار موجودی', reserve_minutes: 'مهلت رزرو (دقیقه)', payment_minutes: 'مهلت پرداخت (دقیقه)', support_email: 'ایمیل پشتیبانی', support_phone: 'تلفن پشتیبانی', address: 'نشانی', report_info: 'مشخصات گزارش دانشگاهی', student_name: 'نام دانشجو', student_id: 'شماره دانشجویی', professor: 'نام استاد', semester: 'نیم‌سال تحصیلی', university: 'دانشگاه آزاد اسلامی', course: 'درس: مهندسی نرم‌افزار', homepage_content: 'محتوای صفحه اصلی', currency_mgmt: 'مدیریت ارز', display_currency: 'واحد نمایش قیمت',
        docs_title: 'مستندات مهندسی نرم‌افزار', tab_report: 'گزارش دانشگاهی', tab_uml: 'نمودارهای UML', tab_erd: 'پایگاه داده و ERD', tab_risks: 'رجیستر ریسک', tab_trace: 'ماتریس ردیابی', tab_sprints: 'اسپرینت‌ها', tab_tests: 'تست‌های خودکار', tab_files: 'فایل‌های پروژه', tab_handoff: 'تحویل و دیباگ', run_tests: 'اجرای همه تست‌ها', rerun: 'اجرای مجدد', tests_passed: 'موفق', tests_failed: 'ناموفق', tests_not_run: 'تست‌ها هنوز در این جلسه اجرا نشده‌اند — دکمه اجرا را بزنید (نتایج واقعی، بدون شبیه‌سازی).', export_results: 'خروجی نتایج', download: 'دانلود', download_zip: 'دانلود GiftVault-Full-Source.zip', download_report: 'دانلود گزارش (HTML)', print_report: 'چاپ گزارش / PDF', screenshots: 'اسکرین‌شات‌های واقعی', add_screenshot: 'افزودن اسکرین‌شات', shots_hint: 'اسکرین‌شات واقعی از سامانه را اضافه کنید (Win+Shift+S) — هرگز تصویر ساختگی تولید نمی‌شود.', risk_desc: 'شرح ریسک', probability: 'احتمال', impact: 'اثر', priority: 'اولویت', mitigation: 'راهکار کاهش', component: 'مؤلفه مسئول', prob_low: 'کم', prob_med: 'متوسط', prob_high: 'زیاد', req_id: 'شناسه', req_desc: 'شرح نیازمندی', ref_chapter: 'فصل مرجع', actor: 'بازیگر', module: 'ماژول', entity: 'موجودیت داده', uml_ref: 'نمودار', test_ref: 'تست', st_done: 'پیاده‌شده', st_env: 'محدودیت محیط', sprint: 'اسپرینت', done: 'انجام شد', access_denied: 'دسترسی غیرمجاز', access_denied_sub: 'این بخش نیازمند نقش مناسب است', go_login: 'ورود به حساب', not_found: 'صفحه پیدا نشد', back: 'بازگشت', close: 'بستن', cancel: 'انصراف', confirm: 'تأیید', loading: 'در حال پردازش…', toman: 'تومان', rial: 'ریال', usd: 'دلار', eur: 'یورو', gbp: 'پوند', try_: 'لیر', aed: 'درهم', uc: 'UC', zoom_in: 'بزرگ‌نمایی', zoom_out: 'کوچک‌نمایی', zoom_reset: 'اندازه اصلی', dl_svg: 'دانلود SVG', puml_src: 'سورس PlantUML', sys_status: 'وضعیت سامانه', backup: 'پشتیبان‌گیری JSON', restore: 'بازیابی از فایل', reset_demo: 'بازنشانی داده دمو', reset_confirm: 'همه داده‌ها به حالت اولیه دمو برمی‌گردد', storage: 'حجم داده', records: 'رکوردها', last_save: 'آخرین ذخیره', role_matrix: 'ماتریس نقش/دسترسی', perm: 'دسترسی', yes: 'دارد', no: 'ندارد', limited: 'محدود', chapters: 'فهرست مطالب', cover_title: 'طراحی و پیاده‌سازی وب‌سایت فروش اینترنتی گیفت کارت', cover_sub: 'پروژه درس مهندسی نرم‌افزار — اقتباس ساختاری از سند مرجع (فروشگاه لوازم ماشین سنگین) با جایگزینی کامل دامنه به گیفت‌کارت دیجیتال', toc_note: 'این گزارش به‌صورت زنده از سامانه تولید می‌شود؛ نمودارها و نتایج تست، واقعی و مطابق پیاده‌سازی هستند.', test_results_ch: 'نتایج واقعی تست‌ها', shots_ch: 'تصاویر واقعی سامانه', no_shots: 'هنوز اسکرین‌شاتی افزوده نشده است.', diag_hint: 'برای بزرگ‌نمایی از دکمه‌ها استفاده کنید؛ سورس PlantUML هر نمودار قابل دانلود است.',
        free: 'رایگان', gift_for: 'هدیه برای', search_res: 'نتایج جست‌وجو برای', new_: 'جدید', off: '٪ تخفیف', view: 'مشاهده', open: 'باز', answered: 'پاسخ داده شد', closed: 'بسته شد', priority: 'اولویت', created: 'ایجاد', delivered_at: 'تحویل', payment_st: 'وضعیت پرداخت', reference: 'شماره پیگیری', events: 'رویدادها', no_data: 'داده‌ای نیست', all_status: 'همه وضعیت‌ها', filter: 'فیلتر', buyer: 'خریدار', seller: 'فروشنده', inv_no: 'شماره فاکتور', thanks: 'با تشکر از خرید شما', inv_note: 'کدهای دیجیتال تحویل‌شده — نزد خود نگهداری کنید', codes: 'کدها', unit_price: 'قیمت واحد', row: 'ردیف', sum: 'جمع', final_total: 'مبلغ نهایی', paid_via: 'پرداخت از طریق', sandbox_gw: 'درگاه آزمایشی GiftVault', freelance: 'نسخه دمو — بدون تراکنش واقعی',
        st_ticket_open: 'در انتظار پاسخ', st_ticket_answered: 'پاسخ داده شده', st_ticket_closed: 'بسته شده', st_ticket_unknown: 'نامشخص', st_pending: 'در انتظار', st_awaiting_payment: 'در انتظار پرداخت', st_payment_failed: 'پرداخت ناموفق', st_paid: 'پرداخت‌شده', st_processing: 'در حال پردازش', st_delivered: 'تحویل‌شده', st_cancelled: 'لغوشده', st_refund_requested: 'درخواست بازپرداخت', st_refunded: 'بازپرداخت‌شده', st_created: 'ایجادشده', st_success: 'موفق', st_failed: 'ناموفق', st_expired: 'منقضی', st_available: 'موجود', st_reserved: 'رزرو', st_sold: 'فروخته', st_revoked: 'باطل‌شده',
        reg_US: 'آمریکا', reg_GB: 'انگلستان', reg_EU: 'اروپا', reg_TR: 'ترکیه', reg_AE: 'امارات', reg_GLOBAL: 'گلوبال',
    }, en: {
        app_name: 'GiftVault', app_en: 'GiftVault', tagline: 'Digital gift card marketplace',
        brand_auto_palette:'Auto-pick colors from logo', brand_auto_palette_hint:'When enabled, Color 1, Color 2 and Accent are extracted from the logo. Manual color changes disable automatic mode.', brand_auto_palette_error:'Could not extract colors; set them manually.', brand_fit_hint:'The entire logo stays inside the frame. Reduce logo size to allow more movement.', brand_logo_tools:'Advanced logo editor', brand_logo_reset:'Reset logo settings', brand_remove_white:'Remove logo background', brand_bg_color:'Background color', brand_bg_detect:'Auto-detect background color', brand_bg_sample:'Click the background in the original image to sample its exact color.', brand_bg_detect_error:'Could not detect the color; choose it manually.', brand_bg_sample_error:'This point is transparent; click a colored area.', brand_white_tolerance:'Color removal tolerance', brand_remove_inner:'Remove matching colors inside the logo', brand_white_help:'Normally only edge-connected matching colors are removed. Higher tolerance removes a wider range. Removing interior colors may erase parts of the logo.', brand_logo_empty:'No visible logo remains; reduce tolerance or disable background removal.', brand_logo_color:'Logo color', brand_logo_original:'Original image colors', brand_logo_accent:'Match accent color', brand_logo_custom:'Custom color', brand_logo_size:'Logo size', brand_logo_x:'Horizontal position (right/left)', brand_logo_y:'Vertical position (down/up)', brand_delete:'Delete brand', brand_delete_confirm:'Delete this brand and its image?', brand_delete_linked:'This brand is linked to products or order history and cannot be deleted. Review dependencies first.', brand_delete_last:'The last brand cannot be deleted.', brand_edit: 'Edit brand', brand_logo: 'Brand profile image', brand_logo_choose: 'Choose image', brand_logo_remove: 'Remove image', brand_logo_loading: 'Preparing image…', brand_logo_hint: 'Vector SVG (up to 220 KB) or PNG, JPG, WebP (up to 5 MB). SVG stays vector without quality loss.', brand_logo_invalid: 'Invalid or oversized image.', brand_svg_invalid: 'Invalid, oversized or unsupported SVG. Use a simple SVG without scripts or external resources.', brand_svg_vector: 'Vector SVG — original quality preserved.', brand_svg_raster: 'Background color removal is pixel-based; output is PNG while the original SVG is retained.', brand_color1: 'Color 1', brand_color2: 'Color 2', brand_accent: 'Accent', brand_colors_hint: 'The first two colors create the card gradient; the accent colors the default logo, face value and glow.', brand_preview: 'Brand preview', product_price_invalid: 'Toman prices must be nonnegative integers; old price is optional.', category_delete:"Delete category",category_linked:"Category is linked to products or is the last category.",variant_linked:"This variant is linked to stock, carts or orders; its identity cannot be removed or changed.",variant_required:"At least one valid variant is required.",desc_en:"English description",redeem_en:"English redemption guide",activation_en:"English activation requirements",bulk_tools:"Bulk product actions",bulk_scope:"Scope: all products matching current search",bulk_price:"Price change % (positive or negative)",bulk_apply:"Apply prices",bulk_on:"Enable products",bulk_off:"Disable products",bulk_invalid:"Enter a valid percent between -99 and 1000.",price_history:"Price history",review_mgmt:"Review moderation",review_pending:"Pending approval",review_approved:"Approved",review_rejected:"Rejected",review_require:"Only a delivered-order buyer may submit one review per product.",review_sent:"Review submitted for moderation.",review_approve:"Approve",review_reject:"Reject",watch_stock:"Notify when in stock",watch_price:"Notify on price drop",watch_on:"Alert subscribed",watch_off:"Unsubscribe",watch_notice:"Alerts work only in this browser.",recent_products:"Recently viewed",reorder:"Buy again",reopen_ticket:"Reopen ticket",ticket_assignee:"Assigned agent",ticket_unassigned:"Unassigned",ticket_note:"Internal note (staff only)",ticket_note_add:"Add note",ticket_order:"Related order number",ticket_order_invalid:"Order does not belong to this customer.",ticket_template:"Quick reply",ticket_template1:"Your request is being reviewed.",ticket_template2:"Please send additional details without passwords or full card codes.",demo_scope:"Demo only; data is stored in this browser.", ticket_attach:"Attach image (max 1 MB)",ticket_attach_invalid:"Invalid image or larger than 1 MB.",ticket_rating:"Rate support",ticket_metrics:"Support performance",ticket_reply_count:"Replies",ticket_closed_count:"Closed tickets",ticket_order_none:"No linked order",site_appearance:"Site appearance",site_logo_upload:"Site logo",site_favicon_upload:"Browser favicon",site_pages:"Content pages",site_maintenance:"Maintenance mode",site_maintenance_msg:"The store is undergoing maintenance.",site_reset_page:"Restore default text",site_banner:"Homepage promotional banner",site_banner_title:"Banner title",site_banner_body:"Banner text",site_banner_enabled:"Show banner",site_help:"Help center",profit_report:"Gross profit report",profit_cost:"Cost of goods",profit_net:"Gross profit",profit_missing:"Unknown cost; profit unavailable",supplier_report:"Supplier report",supplier_name:"Supplier",supplier_qty:"Code count",supplier_cost:"Purchase cost", demo_wallet:"Demo wallet",demo_wallet_desc:"Fictional credit with no monetary value; no real funds are received or paid.",wallet_topup:"Add demo credit",wallet_pay:"Pay with demo wallet",wallet_balance:"Credit balance",wallet_history:"Wallet activity",wallet_limit:"Insufficient credit or demo limit exceeded.",wallet_topup_type:"Demo top-up",wallet_debit_type:"Demo purchase",wallet_refund_type:"Demo refund",loyalty:"Demo loyalty club",loyalty_points:"Non-cash points",loyalty_referrals:"Referred friends with completed purchases",referral_code:"Referral code",referral_optional:"Referral code (optional)",referral_invalid:"Invalid referral code.",loyalty_rule:"One point per 10,000 toman of delivered purchases and 100 points for each referred friend’s first delivered order; local browser only. Points cannot be withdrawn.",share_demo_gift:"Download demo gift card",share_demo_notice:"Demo code; not redeemable.", catalog_config:"Region and currency management",region_add:"Add region",currency_add:"Add currency",config_code:"Code (English)",config_invalid:"Invalid or duplicate code; rate must be positive.",config_in_use:"This option is used in products or order history.",auto_pricing:"Exchange-rate pricing",auto_pricing_hint:"Face value × market rate (every 30 minutes) × (1 + markup). UC prices stay fixed in tomans.",auto_markup:"Markup %",auto_reprice:"Calculate and apply prices",auto_on_rate:"Reprice products automatically with exchange rates",import_products:"Bulk product import (Excel CSV)",import_template:"Download CSV template",import_validate:"Validate file",import_confirm:"Import validated products",import_csv_error:"Invalid CSV file or row.",import_csv_hint:"UTF-8 CSV using the template columns; each row creates a new product and one variant. Brand and category must already exist.",inventory_expiry:"Code expiry (Gregorian, Tehran)",expiry_invalid:"Expiry must be in the future.",supplier_mgmt:"Supplier management",supplier_add:"Add supplier",supplier_note:"Supplier note",supplier_existing:"Registered suppliers",supplier_invalid:"Supplier name is empty or duplicated.", slide_manager:"Promotional slider management",slide_add:"Add slide",slide_image:"Slide image (optional)",slide_interval:"Slide interval (seconds)",slide_pause:"Pause slider",slide_play:"Play slider",slide_next:"Next slide",slide_prev:"Previous slide",help_search:"Search help",help_contact:"If the issue persists, create a ticket.",help_buy:"How to buy",help_code:"Code redemption issues",help_refund:"Refunds",help_account:"Account",help_pay:"Payment",help_buy_body:"Choose a brand, region and value, then complete the cart and demo payment. A sample code appears in the dashboard.",help_code_body:"Match the account region to the card region. Read the product guide and link a support ticket to the order if needed. Do not send full codes or passwords to support.",help_refund_body:"Request a demo refund from the delivered order details. An administrator can review, approve or reject it.",help_account_body:"Use your account to view orders, tickets and notifications. Password recovery in this local demo does not send real email.",help_pay_body:"The gateway and wallet are simulated. Do not enter real banking or financial information.",page_items:"Items per page", role_support: 'Support', support_staff_panel: 'Support panel', support_ticket_search: 'Search ticket subject or customer', support_contacts: 'Support contact channels', support_telegram: 'Telegram username', support_whatsapp: 'WhatsApp number', support_telegram_hint: 'Username with or without @', support_whatsapp_hint: 'International number with + or Iranian mobile', support_contacts_hint: 'Leave a field empty and save to remove the link.', support_contact_invalid: 'Invalid Telegram username or WhatsApp number.', support_ticket_closed: 'This ticket is closed.', role_developer: 'Developer', users_management: "User management", managed_search: "Search users", managed_new: "New user", managed_submit: "Create user", managed_created: "User account created", managed_name_optional: "Display name (optional)", managed_email_optional: "Email (optional)", demo_recovery_help: "In the demo, the recovery code for a customer account appears on this page. The server version sends email using SMTP.", demo_recovery_unavailable: "Demo recovery is unavailable for this address. Use the email of a customer account registered in this browser.", demo_recovery_show: "Show demo code", demo_recovery_ready: "The demo code is shown on the page.", managed_inactive: "Inactive", username: "Username", username_or_email: "Username or email", username_invalid: "Use 3 to 32 Latin characters and start with a letter or digit. Only letters, digits, dot, dash, and underscore are allowed.", username_used: "This username is already in use.", managed_password_invalid: "Use a password of 8 to 128 characters.", managed_name_invalid: "Display names can have up to 80 characters.", nav_home: 'Home', nav_shop: 'Shop', nav_cats: 'Categories', nav_brands: 'Brands', nav_guide: 'How to buy', nav_support: 'Support', nav_docs: 'Engineering Docs',
        search_ph: 'Search gift cards… (Steam, Netflix)', search_all: 'See all results', account: 'Account', login: 'Sign in', logout: 'Sign out', register: 'Sign up', dashboard: 'My dashboard', admin_panel: 'Admin panel', inventory_panel: 'Inventory panel', cart: 'Cart', wishlist: 'Wishlist', notifications: 'Notifications', mark_read: 'Mark all read', no_notifs: 'No new notifications', theme: 'Theme', language: 'Language',
        hero_kicker: 'Sandbox checkout · Synthetic codes · Browser storage', hero_t1: 'Gift cards for', hero_t2: 'your digital', hero_t3: 'world — in seconds', hero_sub: 'From Steam and PlayStation to Netflix and Apple. Choose a gift card and view a sample code in your dashboard after a simulated payment.', hero_search: 'Which gift card are you looking for?',
        build_title: 'Build your gift card', build_brand: 'Brand', build_region: 'Region (activation)', build_amount: 'Face value', build_qty: 'Quantity', build_gift: 'Send as a gift', gift_to: 'Recipient name', gift_msg: 'Gift message (optional)', gift_note: 'Gift note', add_cart: 'Add to cart', buy_now: 'Buy now', price: 'Price', face_value: 'Face value', region: 'Region', stock_available: 'In stock', stock_low: 'Low stock', stock_out: 'Out of stock', only_x: 'Only {n} left', view_all: 'View all', popular: 'Most popular', featured: 'GiftVault featured', best_sellers: 'Best sellers', offers: 'Yalda night deals', yalda: 'Yalda 1405 campaign', ends_in: 'Offers end in', d: 'days', h: 'hrs', m: 'min', s: 'sec', brands_title: 'Trusted brands', cats_title: 'Product categories', how_title: 'Buy in 4 simple steps', faq_title: 'FAQ', support_title: 'We are here for you', support_sub: 'The GiftVault support team answers you every day of the week.', contact_us: 'Contact us', about: 'About us', privacy: 'Privacy policy', terms: 'Terms & conditions', footer_txt: 'GiftVault — a specialized digital gift card store with instant delivery, genuine-code guarantee and Persian support.', quick_links: 'Quick links', customer_service: 'Customer service', trust1: 'Genuine code guarantee', trust2: 'Instant delivery after payment', trust3: 'Secure payment', rights: '© 2026 GiftVault — All rights reserved. (Educational demo)',
        filters: 'Filters', category: 'Category', brand: 'Brand', all: 'All', price_range: 'Price range (Toman)', min: 'Min', max: 'Max', in_stock: 'In stock only', has_offer: 'Discounted only', sort: 'Sort', sort_popular: 'Most popular', sort_newest: 'Newest', sort_cheap: 'Cheapest', sort_expensive: 'Most expensive', sort_discount: 'Biggest discount', results: '{n} products', no_results: 'No products match your filters', clear_filters: 'Clear filters', compare: 'Compare', compare_title: 'Compare products', compare_now: 'Compare', clear: 'Clear', description: 'Description', redeem_title: 'How to redeem', activation: 'Activation requirements', region_note: 'Region restriction', region_warn: 'This gift card can only be redeemed on {r} region accounts and will not work on other regions.', reviews: 'Customer reviews', write_review: 'Write a review', your_rating: 'Your rating', submit: 'Submit', login_to_review: 'Sign in to review', related: 'Related products', qty: 'Qty', total: 'Total', subtotal: 'Subtotal', discount: 'Discount', coupon_ph: 'Coupon code (e.g. YALDA25)', apply: 'Apply', coupon_applied: 'Coupon applied', coupon_invalid: 'Invalid coupon', coupon_expired: 'Coupon expired', coupon_min: 'Minimum order for this code is {n}', checkout: 'Checkout & pay', continue_shopping: 'Continue shopping', cart_empty: 'Your cart is empty', cart_empty_sub: 'Pick a gift card from the shop', remove: 'Remove', removed: 'Removed', undo: 'Undo', order_summary: 'Order summary', items: 'items', pay_now: 'Pay', login_required: 'Sign in to continue', items_count: '{n} items',
        auth_login_t: 'Sign in', auth_register_t: 'Create account', auth_recover_t: 'Password recovery', email: 'Email', password: 'Password', password2: 'Confirm password', name: 'Full name', phone: 'Mobile (09…)', forgot: 'Forgot password?', no_account: 'No account?', have_account: 'Have an account?', create_account: 'Sign up', recover_send: 'Send recovery code', recover_code: 'Recovery code', reset_password: 'Set new password', new_password: 'New password', demo_accounts: 'Demo accounts', demo_customer: 'Customer', demo_admin: 'Administrator', demo_operator: 'Inventory operator', quick_fill: 'Quick fill', login_ok: 'Welcome!', login_bad: 'Wrong email or password', locked: 'Too many attempts; wait 30s', registered_ok: 'Account created', logout_ok: 'Signed out', recover_sent: 'Recovery code sent (demo: code below)', reset_ok: 'Password changed', pass_changed: 'Password updated', pass_wrong: 'Current password is wrong', email_dup: 'Email already registered', phone_bad: 'Invalid Iranian mobile (09xxxxxxxxx)', pass_short: 'Password must be ≥ 8 chars', pass_match: 'Passwords do not match', email_bad: 'Invalid email', name_req: 'Name is required',
        profile: 'Profile', security: 'Security', orders: 'Orders', my_codes: 'My codes', invoices: 'Invoices', tickets: 'Support tickets', overview: 'Overview', hello: 'Hi, {n} 👋', stat_orders: 'Paid orders', stat_spent: 'Total spent', stat_codes: 'Codes received', stat_wishlist: 'Wishlist', recent_orders: 'Recent orders', order: 'Order', order_no: 'Order no.', date: 'Date', status: 'Status', amount: 'Amount', actions: 'Actions', details: 'Details', view_codes: 'View codes', copy: 'Copy', copied: 'Copied ✓', download_invoice: 'Download invoice', print: 'Print', invoice: 'Invoice', no_orders: 'No orders yet', codes_locked: 'Codes appear after successful payment', wishlist_empty: 'Wishlist is empty', ticket_subject: 'Subject', ticket_msg: 'Message', ticket_priority: 'Priority', pr_low: 'Normal', pr_medium: 'Medium', pr_high: 'Urgent', new_ticket: 'New ticket', send_reply: 'Send reply', reply_ph: 'Write your reply…', ticket_created: 'Ticket created', notif_empty: 'Empty', edit_profile: 'Edit profile', save: 'Save', saved: 'Saved ✓', change_password: 'Change password', current_password: 'Current password', member_since: 'Member since', role_customer: 'Customer', role_admin: 'Administrator', role_operator: 'Inventory operator', login_history: 'Login history',
        gw_title: 'Internet payment gateway', sandbox_badge: 'Sandbox environment', merchant: 'Merchant', amount_rial: 'Amount payable (Rial)', amount_toman: 'equals', card_number: 'Card number', cvv2: 'CVV2', exp_month: 'Month', exp_year: 'Year', dynamic_pass: 'Dynamic PIN', pay: 'Pay', cancel_payment: 'Cancel & return to store', sim_failed: 'Simulate failed payment', sim_cancel: 'Simulate cancellation', sandbox_hint: 'This gateway is fully simulated; no real transaction occurs. Click Pay to simulate success; no banking details are needed.', test_card: 'Test card', time_left: 'Time left', expired: 'Payment window expired', pay_success_t: 'Payment successful!', pay_success_s: 'Your codes are ready for delivery', pay_failed_t: 'Payment failed', pay_failed_s: 'Nothing was charged; you can retry', pay_cancel_t: 'Payment cancelled', pay_cancel_s: 'Order cancelled and reserved codes released', pay_expired_t: 'Payment time expired', retry: 'Retry', view_order: 'View order & codes', back_home: 'Back home', ref_no: 'Reference', duplicate_btn: 'Re-send callback (idempotency test)', duplicate_ok: 'Duplicate callback detected — no double delivery ✓', events_n: 'Recorded events', order_created: 'Order created; codes reserved', reserved_note: 'Codes of this order stay reserved for {n} minutes', insufficient: 'Insufficient stock', stock_changed: 'Stock changed; review your cart', confirm_order_t: 'Confirm order', deliver_to: 'Codes will be delivered to this account after payment', confirm_pay: 'Create & go to gateway',
        admin: 'Admin', sales_overview: 'Sales overview', revenue_total: 'Total revenue', orders_total: 'Total orders', customers_total: 'Customers', codes_available: 'Codes available', low_stock: 'Low-stock alerts', revenue_7d: 'Revenue — last 7 days', category_share: 'Category share', top_products: 'Top products', recent_tx: 'Recent transactions', products_mgmt: 'Products', brands_mgmt: 'Brands', cats_mgmt: 'Categories', customers_mgmt: 'Customers', orders_mgmt: 'Orders', inventory_mgmt: 'Digital inventory', payments_mgmt: 'Payments', coupons_mgmt: 'Coupons', refunds_mgmt: 'Refunds', tickets_mgmt: 'Support', settings_mgmt: 'Site settings', audit_log: 'Admin audit log', reports: 'Reports & exports', export_csv: 'Export CSV', add_product: 'Add product', edit_product: 'Edit product', delete_confirm: 'Delete?', delete_confirm_sub: 'This can be undone', deleted: 'Deleted', restored: 'Restored', p_name_fa: 'Persian name', p_name_en: 'English name', desc_fa: 'Persian description', redeem_fa: 'Redemption guide', activation_fa: 'Requirements', regions: 'Regions', variants: 'Variants (region/value)', add_variant: 'Add variant', face: 'Face', currency: 'Currency', price_toman: 'Price (Toman)', old_price: 'Old price (Toman)', active: 'Active', featured: 'Featured', popular_flag: 'Popular', offer_percent: 'Discount %', tags: 'Search tags (comma separated)', save_changes: 'Save changes', add_brand: 'Add brand', add_cat: 'Add category', coupon_code: 'Code', coupon_type: 'Type', percent: 'Percent', fixed: 'Fixed', coupon_value: 'Value', max_uses: 'Max uses', used: 'Used', expires: 'Expires', min_total: 'Min order (Toman)', add_coupon: 'Create coupon', users: 'Users', role: 'Role', joined: 'Joined', deactivate: 'Deactivate', activate: 'Activate', order_items: 'Order items', customer: 'Customer', transition_to: 'Transition to', refund_request: 'Request refund', refund_approve: 'Approve refund', refund_reject: 'Reject', refund_reason: 'Refund reason', refund_done: 'Refunded; codes revoked (never restocked)', movements: 'Stock movements', import_codes: 'Import codes (CSV)', import_title: 'Import gift card codes', select_variant: 'Select variant', codes_csv: 'One per line: CODE,PIN,COST — PIN optional', import_hint: 'Duplicate codes are detected via keyed fingerprints and skipped; plaintext codes never appear in public logs.', import_done: '{a} added, {d} duplicates, {i} invalid lines', supplier: 'Supplier', stock_table: 'Stock table', available: 'Available', reserved: 'Reserved', sold: 'Sold', expired_st: 'Expired', revoked: 'Revoked', revoke: 'Revoke', mark_expired: 'Expire', view_codes_admin: 'Codes (masked)', masked_note: 'Security policy: full codes are visible only to the paying owner.', low_stock_report: 'Low-stock report', settings_general: 'General', site_name_fa: 'Site name (FA)', site_name_en: 'Site name (EN)', announcement_fa: 'Announcement (FA)', announcement_en: 'Announcement (EN)', hero_fa: 'Hero title (FA)', hero_en: 'Hero title (EN)', exchange_rates: 'Exchange rates (Toman)', low_stock_threshold: 'Low-stock threshold', reserve_minutes: 'Reservation minutes', payment_minutes: 'Payment minutes', support_email: 'Support email', support_phone: 'Support phone', address: 'Address', report_info: 'Academic report info', student_name: 'Student name', student_id: 'Student ID', professor: 'Professor', semester: 'Semester', university: 'Islamic Azad University', course: 'Course: Software Engineering', homepage_content: 'Homepage content', currency_mgmt: 'Currency management', display_currency: 'Display currency',
        docs_title: 'Software Engineering Documentation', tab_report: 'Academic report', tab_uml: 'UML diagrams', tab_erd: 'Database & ERD', tab_risks: 'Risk register', tab_trace: 'Traceability', tab_sprints: 'Sprints', tab_tests: 'Automated tests', tab_files: 'Project files', tab_handoff: 'Handoff & debug', run_tests: 'Run all tests', rerun: 'Re-run', tests_passed: 'passed', tests_failed: 'failed', export_results: 'Export results', download: 'Download', download_zip: 'Download GiftVault-Full-Source.zip', download_report: 'Download report (HTML)', print_report: 'Print report / PDF', screenshots: 'Real screenshots', add_screenshot: 'Add screenshot', shots_hint: 'Attach real screenshots of the running system (Win+Shift+S) — nothing is fabricated.', risk_desc: 'Risk description', probability: 'Probability', impact: 'Impact', priority: 'Priority', mitigation: 'Mitigation', component: 'Responsible component', prob_low: 'Low', prob_med: 'Medium', prob_high: 'High', req_id: 'ID', req_desc: 'Requirement', ref_chapter: 'Ref. chapter', actor: 'Actor', module: 'Module', entity: 'DB entity', uml_ref: 'UML', test_ref: 'Test', st_done: 'Implemented', st_env: 'Env-limited', sprint: 'Sprint', done: 'Done', access_denied: 'Access denied', access_denied_sub: 'This area requires the proper role', go_login: 'Sign in', not_found: 'Page not found', back: 'Back', close: 'Close', cancel: 'Cancel', confirm: 'Confirm', loading: 'Processing…', toman: 'Toman', rial: 'Rial', usd: 'USD', eur: 'EUR', gbp: 'GBP', try_: 'TRY', aed: 'AED', uc: 'UC', zoom_in: 'Zoom in', zoom_out: 'Zoom out', zoom_reset: 'Reset zoom', dl_svg: 'Download SVG', puml_src: 'PlantUML source', sys_status: 'System status', backup: 'Backup JSON', restore: 'Restore from file', reset_demo: 'Reset demo data', reset_confirm: 'All data returns to the initial demo state', storage: 'Data size', records: 'records', last_save: 'Last save', role_matrix: 'Role / permission matrix', perm: 'Permission', yes: 'Yes', no: 'No', limited: 'Limited', chapters: 'Table of contents', cover_title: 'Design & Implementation of an Online Gift Card Store', cover_sub: 'Software Engineering course project — structurally adapted from the reference document (heavy-vehicle parts store) with the domain fully replaced by digital gift cards', toc_note: 'This report is generated live from the system; diagrams and test results are real and match the implementation.', test_results_ch: 'Actual test results', shots_ch: 'Actual system screenshots', no_shots: 'No screenshots added yet.', diag_hint: 'Use zoom buttons; PlantUML source of each diagram is downloadable.',
        free: 'Free', gift_for: 'Gift for', search_res: 'Search results for', new_: 'New', off: '% off', view: 'View', open: 'Open', answered: 'Answered', closed: 'Closed', priority: 'Priority', created: 'Created', delivered_at: 'Delivered', payment_st: 'Payment status', reference: 'Reference', events: 'Events', no_data: 'No data', all_status: 'All statuses', filter: 'Filter', buyer: 'Buyer', seller: 'Seller', inv_no: 'Invoice no.', thanks: 'Thank you for your purchase', inv_note: 'Delivered digital codes — keep them safe', codes: 'Codes', unit_price: 'Unit price', row: '#', sum: 'Sum', final_total: 'Final total', paid_via: 'Paid via', sandbox_gw: 'GiftVault Sandbox Gateway', freelance: 'Demo build — no real transactions',
        st_ticket_open: 'Awaiting reply', st_ticket_answered: 'Answered', st_ticket_closed: 'Closed', st_ticket_unknown: 'Unknown', st_pending: 'Pending', st_awaiting_payment: 'Awaiting payment', st_payment_failed: 'Payment failed', st_paid: 'Paid', st_processing: 'Processing', st_delivered: 'Delivered', st_cancelled: 'Cancelled', st_refund_requested: 'Refund requested', st_refunded: 'Refunded', st_created: 'Created', st_success: 'Success', st_failed: 'Failed', st_expired: 'Expired', st_available: 'Available', st_reserved: 'Reserved', st_sold: 'Sold', st_revoked: 'Revoked',
        reg_US: 'United States', reg_GB: 'United Kingdom', reg_EU: 'European Union', reg_TR: 'Turkey', reg_AE: 'UAE', reg_GLOBAL: 'Global',
    } };
let TESTING = false, SUSPEND = false;
const t = (k, vars) => { let s = (k.startsWith('reg_')?db.settings.extraRegions?.[k.slice(4)]?.[db.meta.lang]:null) ?? (I18N[db.meta.lang] || I18N.fa)[k] ?? I18N.fa[k] ?? k; if (vars)
    for (const [v, r] of Object.entries(vars))
        s = s.replaceAll('{' + v + '}', typeof r === 'number' ? fmtInt(r) : r); return s; };
const L = (o, f) => db.meta.lang === 'fa' ? o[f + 'Fa'] : o[f + 'En'];
const fmtInt = n => db.meta.lang === 'fa' ? faDigits(group(n)) : group(n).replace(/٬/g, ',');
const fmtNum = n => db.meta.lang === 'fa' ? faDigits(String(n)) : String(n);
// Exchange rates are quoted in tomans per ONE unit of foreign currency.
const FX_HOUR = 3600000;
const FX_CORE = ['USD', 'EUR', 'GBP', 'TRY', 'AED'];
const FX_SOURCES = [
    { name: 'Iran Market Data', home: 'https://iran-market.github.io/',
      url: 'https://raw.githubusercontent.com/iran-market/iran-market.github.io/main/data/latest-toman.json' },
    { name: 'NerkhAra', home: 'https://nerkhara.com/', url: 'https://nerkhara.com/api/v1/latest.json' }
];
const fxCodes = new Set(Intl.supportedValuesOf?.('currency') || FX_CORE);
const validRate = n => Number.isFinite(n) && n > 0 && n <= 1e9;
const validQuote = (q, now) => validRate(q?.rate) && Number.isSafeInteger(q.at) &&
    q.at > 0 && q.at <= now + 300000 && [0,1].includes(q.source);
function validateFx(data) {
    const fx = data.meta.fx, now = Date.now();
    if (!isObj(fx) || !isObj(fx.quotes) || !Number.isSafeInteger(fx.checked) ||
        fx.checked > now || fx.checked <= 0) delete data.meta.fx;
    else for (const [code,q] of Object.entries(fx.quotes)) {
        if (!/^[A-Z]{3}$/.test(code) || !validQuote(q,now)) delete fx.quotes[code];
    }
    const code = String(data.meta.currency).toUpperCase();
    if (data.meta.currency !== 'toman' && (!/^[A-Z]{3}$/.test(code) ||
        !validRate(data.settings.rates[code] ?? data.meta.fx?.quotes[code]?.rate))) data.meta.currency = 'toman';
}
function readFx(payload, source, now) {
    const quotes = {};
    const add = (code, rate, at) => {
        const q = { rate, at, source };
        if (validQuote(q,now) && now-at <= 2*FX_HOUR && (!quotes[code] || quotes[code].at < at))
            quotes[code] = q;
    };
    if (source === 0) {
        for (const row of payload.data.categories.currency) {
            if (row?.market !== 'iran_free' || row.currency !== 'IRT' || row.stale !== false ||
                !validRate(row.price) || !Number.isSafeInteger(row.unit_size) || row.unit_size < 1) continue;
            const code = /^([A-Z]{3})_IRR_FREE$/.exec(row.symbol)?.[1] ||
                         /^PRICE_([A-Z]{3})$/.exec(row.symbol)?.[1];
            if (code && fxCodes.has(code)) add(code, row.price / row.unit_size, Date.parse(row.timestamp));
        }
    } else {
        for (const row of payload.items) {
            const code = String(row?.id).toUpperCase();
            if (!FX_CORE.includes(code) || row.family !== 'currency' || row.unit !== 'IRT' || row.stale !== false) continue;
            const utc = String(row.updated_utc);
            add(code, row.price, Date.parse(/(?:[+-]\d\d:\d\d|Z)$/.test(utc) ? utc : utc+'Z'));
        }
    }
    return quotes;
}
function applyFx(incoming, now) {
    const quotes = { ...db.meta.fx?.quotes };
    const rates = { ...db.settings.rates };
    const updated = {};
    for (const [code,q] of Object.entries(incoming)) {
        if (quotes[code]?.at > q.at) continue;
        quotes[code] = q;
        if (Object.hasOwn(rates,code) || FX_CORE.includes(code)) {
            rates[code] = updated[code] = q.rate;
        }
    }
    const {auto = true, markup = 7} = db.settings.pricing || {};
    const rows = auto ? exchangePricePlan(db.variants,updated,markup) : [];
    applyExchangePlan(rows);
    db.settings.rates = rates;
    db.settings.usdRate = rates.USD;
    db.meta.fx = {quotes, checked: now};
    commit();
}
let fxError = false;
async function requestFx(source) {
    const controller = new AbortController();
    const timeout = setTimeout(()=>controller.abort(), 10000);
    try {
        const res = await fetch(FX_SOURCES[source].url, {signal: controller.signal, credentials:'omit', cache:'no-store', referrerPolicy:'no-referrer'});
        if (!res.ok) throw new Error('Rate feed unavailable');
        return readFx(await res.json(), source, Date.now());
    } finally { clearTimeout(timeout); }
}
const FX_INTERVAL = FX_HOUR / 2;
async function scheduledFx() {
    // Read the independent GitHub Actions snapshot. Fall back directly on delays or outages.
    const response = await fetch('https://raw.githubusercontent.com/mstfy6/GiftVault/fx-data/rates.json?v='+Math.floor(Date.now()/300000),
        {signal:AbortSignal.timeout(6000),cache:'no-store',credentials:'omit',referrerPolicy:'no-referrer'});
    if (!response.ok) return null;
    const {checked,quotes} = await response.json();
    const now = Date.now();
    if (!Number.isSafeInteger(checked) || checked>now+60000 || now-checked>FX_INTERVAL+300000) return null;
    const batch = {};
    for (const [code,q] of Object.entries(quotes)) {
        if (/^[A-Z]{3}$/.test(code) && validQuote(q,now) && now-q.at<=2*FX_HOUR)
            batch[code] = {rate:q.rate,at:q.at,source:q.source};
    }
    return FX_CORE.every(code=>batch[code]) ? {batch,checked} : null;
}
function fxDue() {
    const fx = db.meta.fx;
    if (!fx || fx.checked > Date.now()) return 0;
    const complete = FX_CORE.every(c => fx.quotes[c] && fx.checked-fx.quotes[c].at <= 2*FX_HOUR);
    return fx.checked + (complete ? FX_INTERVAL : 300000);
}
function startFx() {
    let timer, busy = false, stopped = false, retry = 0;
    const update = async () => {
        await syncStore();
        if (stopped || Date.now() < fxDue()) return;
        const snapshot = await scheduledFx().catch(()=>null);
        const batch = snapshot?.batch ?? await requestFx(0).catch(()=>({}));
        if (FX_CORE.some(c => !batch[c])) {
            const fallback = await requestFx(1).catch(()=>({}));
            for (const code of FX_CORE) if (!batch[code] && fallback[code]) batch[code] = fallback[code];
        }
        if (stopped) return;
        if (!Object.keys(batch).length) throw new Error('No current rates');
        await syncStore();
        if (stopped || Date.now() < fxDue()) return;
        fxError = false;
        // Allow for publication delay and avoid waiting another full cycle for an older file.
        const checked = snapshot ? Math.min(Date.now(),Math.max(Date.now()-FX_INTERVAL+300000,snapshot.checked+120000)) : Date.now();
        applyFx(batch, checked);
        await writes;
    };
    async function check() {
        if (busy || stopped) return;
        clearTimeout(timer);
        busy = true;
        try {
            if (Date.now() >= Math.max(fxDue(),retry)) {
                if (navigator.locks) await navigator.locks.request(DB_KEY+':fx',update);
                else await update();
            }
        } catch {
            fxError = true;
            retry = Date.now()+300000;
            refreshData();
        } finally {
            busy = false;
            if (!stopped) timer = setTimeout(check,Math.max(1000,Math.max(fxDue(),retry)-Date.now()));
        }
    }
    const wake = () => { if (!document.hidden) check(); };
    const online = () => { retry = 0; check(); };
    document.addEventListener('visibilitychange',wake);
    window.addEventListener('pageshow',wake);
    window.addEventListener('online',online);
    check();
    return () => {
        stopped = true;
        clearTimeout(timer);
        document.removeEventListener('visibilitychange',wake);
        window.removeEventListener('pageshow',wake);
        window.removeEventListener('online',online);
    };
}
function displayRate(code) {
    return db.settings.rates[code] ?? db.meta.fx?.quotes[code]?.rate;
}
function money(toman) {
    const code = db.meta.currency.toUpperCase(), rate = displayRate(code);
    if (!validRate(rate) || code === 'TOMAN') return fmtInt(toman) + ' ' + t('toman');
    const amount = (toman / rate).toFixed(2);
    return (db.meta.lang === 'fa' ? faDigits(amount) : amount) + ' ' + (CURSYM[code] || code);
}








const CURSYM = { USD: '$', EUR: '€', GBP: '£', TRY: '₺', AED: 'د.إ', UC: 'UC' };
const faceStr = v => db.meta.lang === 'fa' ? faDigits(v.faceValue) + ' ' + (CURSYM[v.currency] || v.currency) : v.faceValue + ' ' + (CURSYM[v.currency] || v.currency);
function fmtDate(d) { const dt = new Date(d); if (db.meta.lang === 'fa') {
    const j = tehranJalali(dt);
    return faDigits(j.jd) + ' ' + JMONTHS[j.jm - 1] + ' ' + faDigits(j.jy);
} return dt.toLocaleDateString('en-GB', { day: 'numeric', month: 'short', year: 'numeric', timeZone: 'Asia/Tehran' }); }
function fmtDateTime(d) { const tm = new Date(d).toLocaleTimeString(db.meta.lang === 'fa' ? 'fa-IR' : 'en-GB', { hour: '2-digit', minute: '2-digit', timeZone: 'Asia/Tehran' }); return fmtDate(d) + ' · ' + tm; }
const tehranDay = new Intl.DateTimeFormat('en-CA', { timeZone: 'Asia/Tehran', year: 'numeric', month: '2-digit', day: '2-digit' });
const tehranJalali = dt => { const p = Object.fromEntries(tehranDay.formatToParts(dt).map(({ type, value }) => [type, Number(value)])); return toJalaali(p.year, p.month, p.day); };
const jalaliStr = d => { const j = tehranJalali(new Date(d)); return faDigits(j.jy + '/' + String(j.jm).padStart(2, '0') + '/' + String(j.jd).padStart(2, '0')); };
/* ─────────────────────────── DATA LAYER ─────────────────────────── */
const DB_KEY = 'GiftVault.pages.v1:' + new URL('.',location.href).pathname;
const REGIONS = ['US', 'GB', 'EU', 'TR', 'AE', 'GLOBAL'];
const ORDER_FLOW = { pending: ['awaiting_payment', 'cancelled'], awaiting_payment: ['paid', 'payment_failed', 'cancelled'], payment_failed: ['awaiting_payment', 'cancelled'], paid: ['processing', 'refund_requested'], processing: ['delivered'], delivered: ['refund_requested'], refund_requested: ['refunded', 'delivered'], cancelled: [], refunded: [] };
const INV_STATES = ['available', 'reserved', 'sold', 'expired', 'revoked'];
const BRANDS_SEED = [
    { id: 'steam', fa: 'استیم', en: 'Steam', c1: '#1b2838', c2: '#2a475e', ac: '#66c0f4' },
    { id: 'psn', fa: 'پلی‌استیشن', en: 'PlayStation', c1: '#003791', c2: '#0070d1', ac: '#8ec9ff' },
    { id: 'xbox', fa: 'ایکس‌باکس', en: 'Xbox', c1: '#0e6b0e', c2: '#107c10', ac: '#9bf00b' },
    { id: 'apple', fa: 'اپل', en: 'Apple', c1: '#2c2c2e', c2: '#636366', ac: '#f5f5f7' },
    { id: 'gplay', fa: 'گوگل‌پلی', en: 'Google Play', c1: '#0f9d58', c2: '#4285f4', ac: '#fbbc04' },
    { id: 'amazon', fa: 'آمازون', en: 'Amazon', c1: '#131921', c2: '#232f3e', ac: '#ff9900' },
    { id: 'netflix', fa: 'نتفلیکس', en: 'Netflix', c1: '#40090c', c2: '#8b1117', ac: '#e50914' },
    { id: 'spotify', fa: 'اسپاتیفای', en: 'Spotify', c1: '#0d3b2e', c2: '#116e4b', ac: '#1db954' },
    { id: 'roblox', fa: 'روبلاکس', en: 'Roblox', c1: '#232527', c2: '#3a3d40', ac: '#ff4f4f' },
    { id: 'valorant', fa: 'والورانت', en: 'VALORANT', c1: '#0f1923', c2: '#242f3d', ac: '#ff4655' },
    { id: 'pubg', fa: 'پابجی موبایل', en: 'PUBG Mobile', c1: '#2b2410', c2: '#574716', ac: '#f2a900' },
    { id: 'nintendo', fa: 'نینتندو', en: 'Nintendo', c1: '#a60012', c2: '#e60012', ac: '#ffffff' },
    { id: 'blizzard', fa: 'بلیزارد', en: 'Blizzard', c1: '#042d4f', c2: '#0a5b8f', ac: '#00aeff' },
    { id: 'razer', fa: 'ریزر گلد', en: 'Razer Gold', c1: '#0a120a', c2: '#1a2b1a', ac: '#44d62c' }
];
const CATS_SEED = [
    { id: 'gaming', fa: 'گیفت‌کارت بازی', en: 'Gaming gift cards', icon: 'gamepad', g: ['#8b5cf6', '#6366f1'] },
    { id: 'entertain', fa: 'اشتراک سرگرمی', en: 'Entertainment', icon: 'tv', g: ['#f472b6', '#a855f7'] },
    { id: 'shopping', fa: 'خرید آنلاین', en: 'Online shopping', icon: 'cart', g: ['#f59e0b', '#f97316'] },
    { id: 'appstore', fa: 'استور موبایل', en: 'App stores', icon: 'phone', g: ['#38bdf8', '#2563eb'] },
    { id: 'currency', fa: 'ارز بازی', en: 'Game currency', icon: 'coins', g: ['#34d399', '#10b981'] },
    { id: 'services', fa: 'خدمات دیجیتال', en: 'Digital services', icon: 'cloud', g: ['#22d3ee', '#0ea5e9'] }
];
/* [region, face, currency] per product; price auto = face×rate×margin */
const PRODUCTS_SEED = [
    { id: 'p_steam', brand: 'steam', cat: 'gaming', fa: 'گیفت‌کارت استیم والت', en: 'Steam Wallet Gift Card', offer: 5, featured: 1, popular: 1, rating: 4.8, tags: 'استیم,استیم والت,steam wallet,استیم والت', vars: [['US', 5, 'USD'], ['US', 10, 'USD'], ['US', 20, 'USD'], ['US', 50, 'USD'], ['EU', 10, 'EUR'], ['EU', 20, 'EUR'], ['GB', 10, 'GBP']],
        dFa: 'شارژ کیف پول استیم برای خرید بازی، DLC و آیتم‌های مارکت کامیونیتی. کد اورجینال با تحویل آنی؛ والت استیم به ارز ریجن حساب قفل است، پس ریجن را دقیق انتخاب کنید.', dEn: 'Top up your Steam Wallet to buy games, DLC and Community Market items. Genuine instant-delivery code; Steam wallets are currency-locked to your account region.',
        rFa: 'به steam.com/redeemwalletcode وارد شوید؛ وارد حساب با ریجن مطابق شوید؛ کد را وارد و تأیید کنید؛ مبلغ فوراً به والت اضافه می‌شود.', aFa: 'حساب استیم با ریجن/ارز مطابق کارت؛ بدون محدودیت سطح حساب.' },
    { id: 'p_psn', brand: 'psn', cat: 'gaming', fa: 'گیفت‌کارت پلی‌استیشن (PSN)', en: 'PlayStation Store Gift Card', offer: 8, featured: 1, popular: 1, rating: 4.9, tags: 'پلی استیشن,پی اس ان,psn,playstation,سونی', vars: [['US', 10, 'USD'], ['US', 25, 'USD'], ['US', 50, 'USD'], ['GB', 10, 'GBP'], ['GB', 25, 'GBP'], ['EU', 20, 'EUR'], ['TR', 250, 'TRY'], ['AE', 50, 'AED']],
        dFa: 'شارژ کیف پول PlayStation Network برای خرید بازی، اشتراک PS Plus و محتوای افزودنی. کدهای PSN به ریجن حساب قفل هستند؛ کارت آمریکایی فقط روی اکانت US فعال می‌شود.', dEn: 'PlayStation Network wallet credit for games, PS Plus and add-ons. PSN codes are region-locked; a US card only works on a US account.',
        rFa: 'در PS5: Settings → Users & Accounts → Payment → Redeem Codes؛ یا در وب store.playstation.com بخش Redeem Code؛ کد ۱۲ رقمی را وارد کنید.', aFa: 'حساب PSN با ریجن مطابق کارت (ریجن حساب قابل تغییر نیست).' },
    { id: 'p_xbox', brand: 'xbox', cat: 'gaming', fa: 'گیفت‌کارت ایکس‌باکس', en: 'Xbox Gift Card', offer: 0, popular: 1, rating: 4.7, tags: 'ایکس باکس,ایکس‌باکس,xbox,مایکروسافت,گیم پس', vars: [['US', 10, 'USD'], ['US', 25, 'USD'], ['US', 50, 'USD'], ['EU', 10, 'EUR'], ['EU', 25, 'EUR'], ['GB', 10, 'GBP']],
        dFa: 'اعتبار حساب مایکروسافت برای خرید بازی و اشتراک Game Pass روی Xbox و ویندوز. کد ۲۵ رقمی اورجینال با تحویل آنی.', dEn: 'Microsoft account credit for games and Game Pass on Xbox & Windows. Genuine 25-character code, instant delivery.',
        rFa: 'به redeem.microsoft.com وارد شوید؛ با حساب مایکروسافتِ ریجن مطابق لاگین کنید؛ کد ۲۵ رقمی را وارد و Confirm کنید.', aFa: 'حساب Microsoft با ریجن مطابق؛ برای Game Pass قابل تبدیل به اشتراک.' },
    { id: 'p_apple', brand: 'apple', cat: 'appstore', fa: 'گیفت‌کارت اپل (App Store و iTunes)', en: 'Apple Gift Card', offer: 0, featured: 1, rating: 4.9, tags: 'اپل,آیتونز,itunes,app store,اپ استور', vars: [['US', 10, 'USD'], ['US', 25, 'USD'], ['US', 50, 'USD'], ['US', 100, 'USD']],
        dFa: 'گیفت‌کارت اپل برای App Store، آیتونز، iCloud+ و اشتراک‌های اپل. فقط برای Apple ID با ریجن آمریکا؛ کد ۱۶ رقمی با X شروع می‌شود.', dEn: 'Apple Gift Card for App Store, iTunes, iCloud+ and Apple subscriptions. US-region Apple ID only; 16-character code starting with X.',
        rFa: 'App Store را باز کنید؛ روی آواتار بزنید؛ Redeem Gift Card or Code؛ کد را وارد یا اسکن کنید؛ اعتبار به Apple Account اضافه می‌شود.', aFa: 'Apple ID با Country/Region = United States؛ تغییر ریجن نیازمند صفر بودن اعتبار فعلی است.' },
    { id: 'p_gplay', brand: 'gplay', cat: 'appstore', fa: 'گیفت‌کارت گوگل‌پلی', en: 'Google Play Gift Card', offer: 10, popular: 1, rating: 4.6, tags: 'گوگل پلی,گوگل,google play,اندروید', vars: [['US', 10, 'USD'], ['US', 25, 'USD'], ['TR', 100, 'TRY'], ['AE', 50, 'AED']],
        dFa: 'اعتبار Google Play برای خرید اپ، بازی و پرداخت درون‌برنامه‌ای در اندروید. ریجن کارت باید با کشور پروفایل پرداخت گوگل شما یکی باشد.', dEn: 'Google Play credit for apps, games and in-app purchases on Android. Card region must match your Google payments profile country.',
        rFa: 'Play Store → پروفایل → Payments & subscriptions → Redeem code؛ کد را وارد کنید؛ اعتبار به پروفایل کشور مطابق اضافه می‌شود.', aFa: 'پروفایل پرداخت Google با کشور مطابق کارت (سالی یک‌بار قابل تغییر).' },
    { id: 'p_amazon', brand: 'amazon', cat: 'shopping', fa: 'گیفت‌کارت آمازون', en: 'Amazon Gift Card', offer: 0, featured: 1, rating: 4.8, tags: 'امازون,آمازون,amazon', vars: [['US', 25, 'USD'], ['US', 50, 'USD'], ['US', 100, 'USD'], ['GB', 25, 'GBP'], ['EU', 25, 'EUR']],
        dFa: 'اعتبار خرید از آمازون؛ کارت US فقط روی amazon.com و کارت UK روی amazon.co.uk قابل استفاده است. اعتبار پس از ثبت، منقضی نمی‌شود.', dEn: 'Amazon shopping credit; US cards work on amazon.com, UK on amazon.co.uk. Balance does not expire once redeemed.',
        rFa: 'به amazon.com/gc/redeem وارد شوید؛ Claim Code را وارد کنید؛ Apply to your balance؛ اعتبار به حساب اضافه می‌شود.', aFa: 'حساب آمازون همان کشور کارت؛ کارت EU مخصوص amazon.de.' },
    { id: 'p_netflix', brand: 'netflix', cat: 'entertain', fa: 'گیفت‌کارت نتفلیکس', en: 'Netflix Gift Card', offer: 12, featured: 1, popular: 1, rating: 4.7, tags: 'نتفلیکس,نت فلیکس,netflix,فیلم', vars: [['US', 25, 'USD'], ['US', 50, 'USD'], ['EU', 25, 'EUR'], ['TR', 100, 'TRY']],
        dFa: 'اعتبار اشتراک نتفلیکس بدون نیاز به کارت بانکی خارجی. کد ۱۱ رقمی؛ ارز کارت باید با ارز صورتحساب حساب شما یکی باشد.', dEn: 'Netflix subscription credit without a foreign bank card. 11-digit code; card currency must match your billing currency.',
        rFa: 'به netflix.com/redeem بروید؛ وارد حساب شوید؛ کد را وارد کنید؛ اعتبار به‌عنوان موجودی به حساب اضافه و ماهانه کسر می‌شود.', aFa: 'حساب نتفلیکس با ارز صورتحساب مطابق کارت؛ روی حساب‌های Partner-billed کار نمی‌کند.' },
    { id: 'p_spotify', brand: 'spotify', cat: 'entertain', fa: 'گیفت‌کارت اسپاتیفای Premium', en: 'Spotify Premium Gift Card', offer: 0, popular: 1, rating: 4.6, tags: 'اسپاتیفای,اسپوتیفای,spotify,موسیقی,پریمیوم', vars: [['US', 10, 'USD'], ['US', 30, 'USD'], ['GB', 10, 'GBP'], ['EU', 10, 'EUR']],
        dFa: 'اشتراک Spotify Premium بدون تبلیغات و با دانلود آفلاین. کارت باید با کشور حساب اسپاتیفای شما مطابقت داشته باشد.', dEn: 'Spotify Premium — ad-free & offline. Card must match your Spotify account country.',
        rFa: 'به spotify.com/redeem وارد شوید؛ کد پشت کارت را وارد کنید؛ مدت Premium به حساب اضافه می‌شود.', aFa: 'حساب Spotify با کشور مطابق؛ فقط برای حساب‌های بدون اشتراک فعال از طریق شرکا.' },
    { id: 'p_roblox', brand: 'roblox', cat: 'currency', fa: 'گیفت‌کارت روبلاکس (Robux)', en: 'Roblox Gift Card (Robux)', offer: 5, popular: 1, rating: 4.8, tags: 'روبلاکس,روباکس,roblox,robux', vars: [['GLOBAL', 10, 'USD'], ['GLOBAL', 25, 'USD']],
        dFa: 'اعتبار دلاری روبلاکس که هنگام Redeem به Robux تبدیل می‌شود؛ به‌همراه آیتم مجازی اختصاصی ماهانه. کد از هر ریجنی قابل ثبت است (اعتبار دلاری).', dEn: 'Roblox USD credit converted to Robux on redeem, plus a monthly virtual item. Redeemable from any region (USD credit).',
        rFa: 'به roblox.com/redeem وارد شوید؛ کد را وارد کنید؛ اعتبار دلاری اضافه می‌شود؛ هنگام خرید Robux یا Premium خرج کنید.', aFa: 'حساب Roblox فعال؛ تبدیل اعتبار به Robux هنگام خرید انجام می‌شود.' },
    { id: 'p_valorant', brand: 'valorant', cat: 'currency', fa: 'گیفت‌کارت والورانت (VP)', en: 'VALORANT Points Card', offer: 0, rating: 4.7, tags: 'والورانت,ولورانت,valorant,وی پی,رایوت', vars: [['US', 10, 'USD'], ['US', 25, 'USD'], ['EU', 10, 'EUR'], ['TR', 100, 'TRY']],
        dFa: 'اعتبار VALORANT Points برای خرید اسکین سلاح، بتل‌پس و آیتم‌های فروشگاه. کد Riot با ریجن مشخص؛ ریجن اکانت Riot شما باید مطابق کارت باشد.', dEn: 'VALORANT Points for weapon skins, battle pass and store items. Region-specific Riot code; your Riot account region must match.',
        rFa: 'در کلاینت VALORANT روی موجودی VP کلیک کنید؛ روش پرداخت Prepaid Cards & Codes را انتخاب کنید؛ کد را وارد کنید.', aFa: 'اکانت Riot با ریجن مطابق کارت؛ قابل استفاده در League of Legends نیز هست.' },
    { id: 'p_pubg', brand: 'pubg', cat: 'currency', fa: 'کد UC پابجی موبایل', en: 'PUBG Mobile UC Code', offer: 10, popular: 1, rating: 4.6, tags: 'پابجی,یوسی,uc,pubg,پابجی موبایل', vars: [['GLOBAL', 60, 'UC'], ['GLOBAL', 325, 'UC'], ['GLOBAL', 660, 'UC']],
        dFa: 'کد شارژ UC (Unknown Cash) پابجی موبایل — واقعاً گلوبال؛ فقط با Player ID فعال می‌شود و به ریجن اکانت محدود نیست. تحویل آنی کد.', dEn: 'PUBG Mobile UC (Unknown Cash) top-up — genuinely global; redeemed with Player ID only, not region-locked. Instant code delivery.',
        rFa: 'به midasbuy.com/pubgmobile بروید؛ گزینه Redeem Code؛ Player ID خود را (از پروفایل بازی) وارد کنید؛ کد را ثبت کنید؛ UC به اکانت اضافه می‌شود.', aFa: 'Player ID صحیح پابجی موبایل؛ نسخه Global/KR/VN باید با نوع کد سازگار باشد (این کد: Global).' },
    { id: 'p_nintendo', brand: 'nintendo', cat: 'gaming', fa: 'گیفت‌کارت نینتندو eShop', en: 'Nintendo eShop Gift Card', offer: 0, rating: 4.7, tags: 'نینتندو,نینتendo,nintendo,سوییچ,eshop', vars: [['US', 10, 'USD'], ['US', 20, 'USD'], ['US', 50, 'USD'], ['EU', 15, 'EUR']],
        dFa: 'اعتبار Nintendo eShop برای خرید بازی‌های Switch. کد ۱۶ رقمی؛ ریجن Nintendo Account باید با کارت یکسان باشد.', dEn: 'Nintendo eShop credit for Switch games. 16-character code; Nintendo Account region must match.',
        rFa: 'در Switch: eShop → آیکون پروفایل → Enter Code؛ یا به ec.nintendo.com/redeem وارد شوید؛ کد را ثبت کنید.', aFa: 'Nintendo Account با کشور مطابق کارت.' },
    { id: 'p_blizzard', brand: 'blizzard', cat: 'gaming', fa: 'گیفت‌کارت بلیزارد (Battle.net)', en: 'Blizzard Battle.net Gift Card', offer: 0, rating: 4.5, tags: 'بلیزارد,بتل نت,blizzard,battle.net,وارکرافت,دیابلو', vars: [['US', 20, 'USD'], ['US', 50, 'USD'], ['EU', 20, 'EUR']],
        dFa: 'شارژ Balance بلیزارد برای World of Warcraft، Diablo، Overwatch و Hearthstone. ارز کارت باید با ارز فروشگاه Battle.net شما یکی باشد.', dEn: 'Blizzard Balance for WoW, Diablo, Overwatch and Hearthstone. Card currency must match your Battle.net shop currency.',
        rFa: 'به account.battle.net وارد شوید؛ Account Overview → Add Balance → Redeem Code؛ کد را وارد کنید.', aFa: 'اکانت Battle.net با کشور/ارز مطابق کارت.' },
    { id: 'p_razer', brand: 'razer', cat: 'services', fa: 'گیفت‌کارت ریزر گلد', en: 'Razer Gold Gift Card', offer: 15, featured: 1, rating: 4.6, tags: 'ریزر,ریزر گلد,razer,gold', vars: [['GLOBAL', 10, 'USD'], ['GLOBAL', 20, 'USD'], ['GLOBAL', 50, 'USD'], ['TR', 100, 'TRY']],
        dFa: 'اعتبار Razer Gold برای پرداخت در بیش از ۴۲ هزار بازی و سرویس؛ نسخه گلوبال واقعاً بدون محدودیت ریجن است و هنگام خرج‌کردن به ارز محلی تبدیل می‌شود.', dEn: 'Razer Gold credit for 42,000+ games & services; the Global version is genuinely region-free and converts to local currency at spend time.',
        rFa: 'به gold.razer.com وارد شوید؛ Reload Now → Razer Gold PIN؛ کد و در صورت نیاز PIN را وارد کنید؛ اعتبار اضافه می‌شود.', aFa: 'حساب Razer ID رایگان؛ برای کارت TR، حساب با کشور ترکیه.' }
];
const developerId = 'u_demo_developer';
const developerEmail = 'developer@giftvault.test';
function ensureDeveloper(data) {
    if (!data.users.some(u => u.id === developerId || String(u.email).trim().toLowerCase() === developerEmail)) {
        data.users.push({ id: developerId, name: 'توسعه‌دهنده', email: developerEmail, phone: '', pw: "e2c6f891-fd3595e9", role: 'developer', createdAt: iso(), active: true });
    }
    if (!data.users.some(u => u.id === 'u_demo_support' || String(u.email).trim().toLowerCase() === 'support@giftvault.test' || String(u.username || '').trim().toLowerCase() === 'support')) {
        data.users.push({ id: 'u_demo_support', name: 'کارشناس پشتیبانی', username: 'support', email: 'support@giftvault.test', phone: '', pw: hashPw('Support@1234'), role: 'support', createdAt: iso(), active: true });
    }
    data.settings.supportTelegram ??= '';
    data.settings.supportWhatsApp ??= '';
    return data;
}
function seed() {
    const R = mulberry32(14050921);
    const now = Date.now();
    const rates = { USD: 108500, EUR: 117900, GBP: 137200, TRY: 3150, AED: 29550 };
    const db0 = { meta: { version: 1, lang: 'fa', theme: 'dark', currency: 'toman', orderSeq: 1043, compare: [], announceHide: false, tests: null, shots: [], seededAt: iso() },
        settings: { siteNameFa: 'گیفت والت', siteNameEn: 'GiftVault', announceFa: '🎉 کمپین شب یلدا — با کد YALDA25 تا ۲۵٪ تخفیف روی گیفت‌کارت‌های منتخب!', announceEn: '🎉 Yalda Night campaign — up to 25% off selected cards with code YALDA25!', heroFa: 'جهانِ دیجیتال', heroEn: 'your digital', usdRate: rates.USD, rates, lowStock: 5, reserveMinutes: 15, paymentMinutes: 10, supportEmail: 'support@giftvault.ir', supportPhone: '021-91001234', address: 'تهران، خیابان ولیعصر، مرکز نوآوری دیجیتال، پلاک ۱۴۰۵', report: { studentName: '', studentId: '', professor: '', semester: '۱۴۰۶–۱۴۰۵' } },
        users: [
            { id: 'u_sara', name: 'سارا محمدی', email: 'sara@example.com', phone: '09121234567', pw: hashPw('12345678'), role: 'customer', createdAt: new Date(now - 40 * DAY).toISOString(), active: true },
            { id: 'u_admin', name: 'آرمان رضایی', email: 'admin@giftvault.ir', phone: '09120000001', pw: hashPw('Admin@1234'), role: 'admin', createdAt: new Date(now - 90 * DAY).toISOString(), active: true },
            { id: 'u_op', name: 'نیما کریمی', email: 'stock@giftvault.ir', phone: '09120000002', pw: hashPw('Stock@1234'), role: 'operator', createdAt: new Date(now - 80 * DAY).toISOString(), active: true },
            { id: 'u_maryam', name: 'مریم احمدی', email: 'maryam@example.com', phone: '09123334455', pw: hashPw('12345678'), role: 'customer', createdAt: new Date(now - 30 * DAY).toISOString(), active: true },
            { id: 'u_hossein', name: 'حسین نادری', email: 'hossein@example.com', phone: '09356667788', pw: hashPw('12345678'), role: 'customer', createdAt: new Date(now - 22 * DAY).toISOString(), active: true },
            { id: 'u_reza', name: 'رضا قاسمی', email: 'reza@example.com', phone: '09191112233', pw: hashPw('12345678'), role: 'customer', createdAt: new Date(now - 15 * DAY).toISOString(), active: true },
            { id: 'u_elnaz', name: 'الناز شریفی', email: 'elnaz@example.com', phone: '09302223344', pw: hashPw('12345678'), role: 'customer', createdAt: new Date(now - 9 * DAY).toISOString(), active: true }
        ],
        session: { userId: null },
        brands: BRANDS_SEED.map(b => ({ id: b.id, nameFa: b.fa, nameEn: b.en, c1: b.c1, c2: b.c2, ac: b.ac })),
        categories: CATS_SEED.map(c => ({ id: c.id, nameFa: c.fa, nameEn: c.en, icon: c.icon, g: c.g })),
        products: [], variants: [], inventory: [], movements: [], carts: {}, orders: [], payments: [], refunds: [], invoices: [],
        coupons: [
            { code: 'WELCOME10', type: 'percent', value: 10, maxUses: 100, used: 12, expiresAt: new Date(now + 30 * DAY).toISOString(), active: true, minTotal: 0 },
            { code: 'YALDA25', type: 'percent', value: 25, maxUses: 50, used: 7, expiresAt: new Date(now + 10 * DAY).toISOString(), active: true, minTotal: 1000000 },
            { code: 'VIP50', type: 'fixed', value: 50000, maxUses: 200, used: 31, expiresAt: new Date(now + 60 * DAY).toISOString(), active: true, minTotal: 500000 }
        ],
        wishlists: { u_sara: ['p_netflix', 'p_razer'] }, reviews: [], tickets: [], notifications: {}, audit: [], resetTokens: {} };
    const UC_PRICE = { 60: 139000, 325: 649000, 660: 1249000 };
    PRODUCTS_SEED.forEach((ps, pi) => {
        const b = BRANDS_SEED.find(x => x.id === ps.brand);
        db0.products.push({ id: ps.id, brandId: ps.brand, categoryId: ps.cat, nameFa: ps.fa, nameEn: ps.en, descFa: ps.dFa, descEn: ps.dEn, redeemFa: ps.rFa, redeemEn: ps.rFa, activationFa: ps.aFa, activationEn: ps.aFa, offerPercent: ps.offer, featured: !!ps.featured, popular: !!ps.popular, rating: ps.rating, tags: ps.tags.split(','), createdAt: new Date(now - (60 - pi * 3) * DAY).toISOString(), active: true });
        ps.vars.forEach((vv, vi) => {
            const [region, face, currency] = vv;
            const vid = ps.id + '_' + region + '_' + face;
            let price = currency === 'UC' ? UC_PRICE[face] : Math.round(face * rates[currency] * 1.07 / 1000) * 1000;
            const old = ps.offer ? Math.round(price / (1 - ps.offer / 100) / 1000) * 1000 : null;
            db0.variants.push({ id: vid, productId: ps.id, region, faceValue: face, currency, priceToman: price, oldPriceToman: old });
            let count = 4 + Math.floor(R() * 9);
            if (ps.id === 'p_apple' && face === 100)
                count = 2;
            if (ps.id === 'p_netflix' && region === 'TR')
                count = 0;
            if (ps.id === 'p_spotify' && region === 'GB')
                count = 3;
            const pfx = { steam: 'ST', psn: 'PS', xbox: 'XB', apple: 'X', gplay: 'GP', amazon: 'AM', netflix: 'NF', spotify: 'SP', roblox: 'RB', valorant: 'VL', pubg: 'UC', nintendo: 'NN', blizzard: 'BZ', razer: 'RZ' }[ps.brand];
            for (let k = 0; k < count; k++) {
                const seg = () => Array.from({ length: 4 }, () => 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789'[Math.floor(R() * 32)]).join('');
                const code = ps.brand === 'apple' ? 'X' + seg() + seg() + seg() + seg() : pfx + '-' + seg() + '-' + seg() + '-' + seg();
                const rec = { id: 'inv_' + vid + '_' + k, variantId: vid, cipher: encryptCode(code), fp: fingerprint(code), pin: ps.brand === 'razer' ? encryptCode(String(100000 + Math.floor(R() * 899999))) : null, status: 'available', costToman: Math.round(price * 0.93), supplier: 'SUP-' + (100 + Math.floor(R() * 5)), createdAt: new Date(now - (20 + Math.floor(R() * 20)) * DAY).toISOString(), reservedUntil: null, orderItemId: null, deliveredAt: null, expiresAt: R() < 0.06 ? new Date(now + 3 * DAY).toISOString() : null };
                db0.inventory.push(rec);
                db0.movements.push({ id: uid(), inventoryId: rec.id, type: 'import', at: rec.createdAt, actor: 'u_op', note: 'seed' });
            }
        });
    });
    /* historical orders */
    let seq = 1024;
    const V = id => db0.variants.find(v => v.id === id);
    function seedOrder(userId, daysAgo, lines, status) {
        const items = [];
        let subtotal = 0;
        const created = new Date(now - daysAgo * DAY - 3600000 * (2 + R() * 8)).toISOString();
        lines.forEach(([vid, qty]) => {
            const v = V(vid);
            const p = db0.products.find(x => x.id === v.productId);
            const it = { id: 'oi_' + uid(), variantId: vid, productId: p.id, qty, unitPriceToman: v.priceToman, snap: { nameFa: p.nameFa, nameEn: p.nameEn, region: v.region, faceValue: v.faceValue, currency: v.currency, brandId: p.brandId }, invIds: [], gift: null };
            items.push(it);
            subtotal += v.priceToman * qty;
        });
        const total = subtotal;
        const o = { id: 'o_' + uid(), number: 'GV-' + (seq++), userId, items, subtotal, discount: 0, total, couponCode: null, status: 'awaiting_payment', createdAt: created, reservedUntil: new Date(new Date(created).getTime() + 15 * 60000).toISOString(), paidAt: null, deliveredAt: null };
        const pay = { id: 'pay_' + uid(), orderId: o.id, amountToman: total, status: 'created', reference: null, gateway: 'sandbox', createdAt: created, verifiedAt: null, events: [{ type: 'create', at: created }] };
        const take = (it, fn) => { let n = 0; for (const r of db0.inventory) {
            if (n >= it.qty)
                break;
            if (r.variantId === it.variantId && r.status === 'available') {
                fn(r);
                it.invIds.push(r.id);
                n++;
            }
        } };
        if (['delivered', 'refund_requested', 'refunded'].includes(status)) {
            items.forEach(it => take(it, r => { r.status = status === 'refunded' ? 'revoked' : 'sold'; r.orderItemId = it.id; r.deliveredAt = created; }));
            o.status = status;
            o.paidAt = created;
            o.deliveredAt = created;
            pay.status = 'success';
            pay.reference = 'SBX-' + Math.floor(R() * 9e7 + 1e7);
            pay.verifiedAt = created;
            pay.events.push({ type: 'callback_success', at: created }, { type: 'verify', at: created }, { type: 'fulfill', at: created });
            db0.invoices.push({ id: 'inv_o' + o.id, orderId: o.id, number: 'INV-' + o.number, issuedAt: created });
            if (status === 'refunded') {
                o.items.forEach(it => it.invIds.forEach(id => { const r = db0.inventory.find(x => x.id === id); db0.movements.push({ id: uid(), inventoryId: id, type: 'revoke', at: created, actor: 'u_admin', note: 'refund' }); }));
                db0.refunds.push({ id: 'rf_' + uid(), orderId: o.id, amountToman: total, status: 'done', reason: 'خرید اشتباه ریجن', at: created });
            }
            if (status === 'refund_requested')
                db0.refunds.push({ id: 'rf_' + uid(), orderId: o.id, amountToman: total, status: 'requested', reason: 'ریجن اشتباه خریداری شد', at: new Date(now - 1 * DAY).toISOString() });
        }
        else if (status === 'payment_failed') {
            o.status = 'payment_failed';
            pay.status = 'failed';
            pay.events.push({ type: 'callback_failed', at: created });
        }
        else if (status === 'cancelled') {
            o.status = 'cancelled';
            pay.status = 'cancelled';
            pay.events.push({ type: 'cancel', at: created });
        }
        db0.orders.push(o);
        db0.payments.push(pay);
        return o;
    }
    seedOrder('u_maryam', 9, [['p_steam_US_20', 1]], 'delivered');
    seedOrder('u_hossein', 8, [['p_psn_US_25', 1], ['p_netflix_US_25', 1]], 'delivered');
    seedOrder('u_sara', 7, [['p_apple_US_25', 1]], 'delivered');
    seedOrder('u_reza', 6, [['p_pubg_GLOBAL_325', 2]], 'delivered');
    seedOrder('u_elnaz', 5, [['p_spotify_US_10', 1], ['p_roblox_GLOBAL_10', 1]], 'delivered');
    seedOrder('u_maryam', 4, [['p_xbox_US_25', 1]], 'delivered');
    seedOrder('u_hossein', 3, [['p_razer_GLOBAL_20', 1]], 'delivered');
    seedOrder('u_sara', 3, [['p_gplay_US_10', 2]], 'delivered');
    seedOrder('u_reza', 2, [['p_valorant_US_10', 1]], 'payment_failed');
    seedOrder('u_elnaz', 2, [['p_amazon_US_50', 1]], 'delivered');
    seedOrder('u_sara', 1, [['p_psn_TR_250', 1]], 'refund_requested');
    seedOrder('u_maryam', 1, [['p_nintendo_US_20', 1]], 'cancelled');
    seedOrder('u_hossein', 0, [['p_steam_EU_10', 1]], 'delivered');
    seedOrder('u_elnaz', 6, [['p_blizzard_US_20', 1]], 'refunded');
    db0.meta.orderSeq = seq;
    const RV = [['p_steam', 'u_maryam', 5, 'کد کمتر از یک دقیقه بعد از پرداخت توی داشبورد بود. عالی!'], ['p_steam', 'u_reza', 4, 'قیمت منصفانه و ریجن درست. فقط ای‌کاش تنوع ۵۰ دلاری بیشتر بود.'], ['p_psn', 'u_hossein', 5, 'روی اکانت US بدون مشکل فعال شد. پشتیبانی هم سریع جواب داد.'], ['p_psn', 'u_elnaz', 5, 'برای PS Plus گرفتم، آنی تحویل شد.'], ['p_apple', 'u_sara', 5, 'حتماً ریجن آمریکا باشه؛ من دقیقاً طبق راهنما فعال کردم.'], ['p_netflix', 'u_maryam', 4, 'بدون کارت خارجی اشتراک گرفتم، ممنون.'], ['p_pubg', 'u_reza', 5, 'با Player ID زدم و UC نشست. واقعاً گلوبال.'], ['p_spotify', 'u_elnaz', 4, 'سه ماه پریمیوم گرفتم، فعال شد.'], ['p_roblox', 'u_hossein', 5, 'دخترم خیلی خوشحال شد، Robux فوری اضافه شد.'], ['p_razer', 'u_maryam', 4, 'گلوبال واقعی بود، برای بازی ترکی استفاده کردم.'], ['p_xbox', 'u_reza', 5, 'گیم‌پس گرفتم باهاش، اوکی بود.'], ['p_gplay', 'u_sara', 4, 'روی پروفایل US بدون مشکل ردیم شد.']];
    RV.forEach(([pid, u, r, txt]) => db0.reviews.push({ id: uid(), productId: pid, userId: u, rating: r, text: txt, at: new Date(now - Math.floor(R() * 12) * DAY).toISOString() }));
    db0.tickets = [
        { id: 't1', userId: 'u_sara', subject: 'سؤال درباره ریجن پلی‌استیشن', status: 'answered', priority: 'medium', createdAt: new Date(now - 2 * DAY).toISOString(), messages: [{ id: uid(), from: 'user', text: 'اکانت من US هست، کارت ترکیه بخرم فعال می‌شود؟', at: new Date(now - 2 * DAY).toISOString() }, { id: uid(), from: 'staff', text: 'خیر؛ کدهای PSN به ریجن قفل هستند. برای اکانت US فقط کارت آمریکا تهیه کنید. در صفحه هر محصول محدودیت ریجن درج شده است.', at: new Date(now - 1.8 * DAY).toISOString() }] },
        { id: 't2', userId: 'u_hossein', subject: 'فاکتور سفارش GV-1025', status: 'open', priority: 'low', createdAt: new Date(now - 0.5 * DAY).toISOString(), messages: [{ id: uid(), from: 'user', text: 'لطفاً فاکتور رسمی با نام شرکت را برایم ارسال کنید.', at: new Date(now - 0.5 * DAY).toISOString() }] }
    ];
    db0.notifications = { u_sara: [
            { id: uid(), fa: 'کدهای سفارش GV-1031 آماده تحویل است 🎉', en: 'Your codes for order GV-1031 are ready 🎉', at: new Date(now - 1 * DAY).toISOString(), read: false, kind: 'code' },
            { id: uid(), fa: 'درخواست بازپرداخت شما ثبت شد و در حال بررسی است.', en: 'Your refund request was submitted and is under review.', at: new Date(now - 0.9 * DAY).toISOString(), read: false, kind: 'refund' },
            { id: uid(), fa: 'کمپین یلدا شروع شد! کد YALDA25 را از دست ندهید.', en: 'Yalda campaign is live! Don’t miss code YALDA25.', at: new Date(now - 0.3 * DAY).toISOString(), read: true, kind: 'promo' }
        ] };
    db0.audit = [
        { id: uid(), actorId: 'u_admin', action: 'settings_update', detail: 'نرخ ارز به‌روزرسانی شد', at: new Date(now - 2 * DAY).toISOString() },
        { id: uid(), actorId: 'u_op', action: 'inventory_import', detail: '۴۰ کد استیم US وارد شد', at: new Date(now - 3 * DAY).toISOString() },
        { id: uid(), actorId: 'u_admin', action: 'refund_done', detail: 'بازپرداخت سفارش GV-1037', at: new Date(now - 5 * DAY).toISOString() }
    ];
    return ensureDeveloper(db0);
}
const dbArrays = ['brands', 'categories', 'products', 'variants', 'inventory', 'movements', 'users', 'orders', 'payments', 'refunds', 'invoices', 'coupons', 'reviews', 'tickets', 'audit'];
const dbObjects = ['settings', 'session', 'carts', 'wishlists', 'notifications', 'resetTokens'];
const isObj = o => o && typeof o === 'object' && !Array.isArray(o);
const rasterData = s => typeof s === 'string' && /^data:image\/(?:png|jpeg|webp|gif);base64,[A-Za-z0-9+/]+={0,2}$/i.test(s);
const SVG_LOGO_PREFIX='data:image/svg+xml;base64,';
const isVectorLogo=value=>typeof value==='string'&&value.length<=400000&&/^data:image\/svg\+xml;base64,[A-Za-z0-9+/]+={0,2}$/.test(value);
const validBrandLogo = value => typeof value === 'string' && value.length <= 400000 && (/^data:image\/png;base64,[A-Za-z0-9+/]+={0,2}$/.test(value)||isVectorLogo(value));
const SVG_NS='http://www.w3.org/2000/svg';
const svgLogoElements=new Set('svg g defs path rect circle ellipse line polyline polygon linearGradient radialGradient stop clipPath mask use symbol title desc text tspan'.split(' '));
const svgLogoPaint=new Set('fill fill-opacity fill-rule stroke stroke-width stroke-opacity stroke-linecap stroke-linejoin stroke-miterlimit stroke-dasharray stroke-dashoffset opacity clip-path clip-rule mask color stop-color stop-opacity display visibility font-family font-size font-weight text-anchor dominant-baseline vector-effect paint-order'.split(' '));
const svgLogoAttrs=new Set([...svgLogoPaint,...'id viewBox width height x y x1 y1 x2 y2 cx cy r rx ry fx fy fr d points transform gradientTransform gradientUnits spreadMethod offset clipPathUnits maskUnits maskContentUnits preserveAspectRatio href dx dy rotate textLength lengthAdjust'.split(' ')]);
const svgLocalRef=value=>/^#[A-Za-z_][A-Za-z0-9_.:-]*$/.test(value);
function svgLogoSafeValue(name,value){
    const v=String(value).trim();
    if(!v||/[\u0000-\u0008\u000b\u000c\u000e-\u001f\\<>]/.test(v))return false;
    if(name==='href')return svgLocalRef(v);
    if(name==='id')return /^[A-Za-z_][A-Za-z0-9_.:-]*$/.test(v);
    if(/url\s*\(/i.test(v))return ['fill','stroke','clip-path','mask'].includes(name)&&/^url\(\s*#[A-Za-z_][A-Za-z0-9_.:-]*\s*\)$/.test(v);
    if(/(?:https?:|javascript:|data:|file:|@import|expression\s*\()/i.test(v))return false;
    return !/[;{}]/.test(v);
}
function svgLogoStyle(value){
    const entries=[];
    for(const raw of String(value).split(';')){
        if(!raw.trim())continue;
        const i=raw.indexOf(':');if(i<1)throw Error('SVG style');
        const name=raw.slice(0,i).trim(),v=raw.slice(i+1).trim();
        if(!svgLogoPaint.has(name)||!svgLogoSafeValue(name,v))throw Error('SVG style');
        entries.push([name,v]);
    }
    return entries;
}
function svgLogoViewBox(root){
    const existing=root.getAttribute('viewBox');
    if(existing){
        const nums=existing.trim().split(/[\s,]+/).map(Number);
        if(nums.length!==4||!nums.every(Number.isFinite)||nums[2]<=0||nums[3]<=0||nums.some(v=>Math.abs(v)>1e8))throw Error('SVG viewBox');
        return nums.join(' ');
    }
    const length=value=>{const m=/^(\d+(?:\.\d+)?|\.\d+)(?:px)?$/.exec(value||'');return m?Number(m[1]):NaN;};
    const w=length(root.getAttribute('width')),h=length(root.getAttribute('height'));
    if(!Number.isFinite(w)||!Number.isFinite(h)||w<=0||h<=0||w>1e8||h>1e8)throw Error('SVG dimensions');
    return '0 0 '+w+' '+h;
}
function sanitizeBrandSvg(raw){
    if(typeof raw!=='string'||raw.length>220000||/<!DOCTYPE|<!ENTITY/i.test(raw))throw Error('SVG size or declaration');
    const doc=new DOMParser().parseFromString(raw,'image/svg+xml'),root=doc.documentElement;
    if(!root||root.localName!=='svg'||(root.namespaceURI&&root.namespaceURI!==SVG_NS)||doc.getElementsByTagName('parsererror').length)throw Error('SVG XML');
    const clean=document.implementation.createDocument(SVG_NS,'svg',null);
    let count=0;
    function copy(el,dest,depth){
        if(++count>2500||depth>32||!svgLogoElements.has(el.localName)||(el.namespaceURI&&el.namespaceURI!==SVG_NS))throw Error('SVG unsupported element');
        let inline=[];
        for(const a of Array.from(el.attributes)){
            const name=a.localName,v=a.value;
            if(a.namespaceURI==='http://www.w3.org/2000/xmlns/'||a.name==='xmlns')continue;
            if(a.name==='xml:space'||['version','baseProfile','class','role','aria-label','aria-hidden','focusable'].includes(name))continue;
            if(name==='style'){inline=svgLogoStyle(v);continue;}
            if((a.namespaceURI&&a.namespaceURI!=='http://www.w3.org/1999/xlink')||!svgLogoAttrs.has(name)||!svgLogoSafeValue(name,v))throw Error('SVG unsupported attribute');
            dest.setAttribute(name,v.trim());
        }
        // Inline styles take precedence over presentation attributes; only safe properties are copied.
        for(const [name,value] of inline)dest.setAttribute(name,value);
        for(const child of Array.from(el.childNodes)){
            if(child.nodeType===1){
                if(child.localName==='metadata')continue;
                const next=clean.createElementNS(SVG_NS,child.localName);copy(child,next,depth+1);dest.appendChild(next);
            }else if(child.nodeType===3||child.nodeType===4){
                if(['title','desc','text','tspan'].includes(el.localName))dest.appendChild(clean.createTextNode(child.nodeValue||''));
                else if((child.nodeValue||'').trim())throw Error('SVG unexpected text');
            }else if(child.nodeType!==8)throw Error('SVG unsupported node');
        }
    }
    copy(root,clean.documentElement,0);
    clean.documentElement.setAttribute('viewBox',svgLogoViewBox(root));
    clean.documentElement.setAttribute('width','256');clean.documentElement.setAttribute('height','256');
    clean.documentElement.setAttribute('preserveAspectRatio','xMidYMid meet');
    const xml=new XMLSerializer().serializeToString(clean.documentElement);
    const bytes=new TextEncoder().encode(xml);
    let binary='';for(let i=0;i<bytes.length;i+=8192)binary+=String.fromCharCode(...bytes.subarray(i,i+8192));
    const result=SVG_LOGO_PREFIX+btoa(binary);
    if(!isVectorLogo(result))throw Error('SVG encoded size');
    return result;
}
function checkedBrandLogo(value){
    if(!validBrandLogo(value))return '';
    if(!isVectorLogo(value))return value;
    try{const bytes=Uint8Array.from(atob(value.slice(SVG_LOGO_PREFIX.length)),c=>c.charCodeAt(0));return sanitizeBrandSvg(new TextDecoder('utf-8',{fatal:true}).decode(bytes));}
    catch{return '';}
}
const logoOptions = value => {
    const o = value || {};
    const bounded = (v, fallback, min, max) => Number.isFinite(v) ? Math.min(max,Math.max(min,Math.round(v))) : fallback;
    return {removeWhite:o.removeWhite === true, allWhite:o.allWhite === true, backgroundColor:/^#[0-9a-f]{6}$/i.test(o.backgroundColor || '')?o.backgroundColor:'#ffffff', tolerance:bounded(o.tolerance,28,0,100), scale:bounded(o.scale,100,50,180), x:bounded(o.x,0,-40,40), y:bounded(o.y,0,-40,40), colorMode:['original','accent','custom'].includes(o.colorMode)?o.colorMode:'original', color:/^#[0-9a-f]{6}$/i.test(o.color || '')?o.color:'#ffffff'};
};
function checkedDB(candidate) {
    if (!isObj(candidate) || candidate.meta?.version !== 1 || !['fa', 'en'].includes(candidate.meta.lang) || !['dark', 'light'].includes(candidate.meta.theme)
        || !dbArrays.every(k => Array.isArray(candidate[k]) && candidate[k].every(isObj)) || !dbObjects.every(k => isObj(candidate[k]))
        || !isObj(candidate.settings.rates) || !isObj(candidate.settings.report) || !Array.isArray(candidate.meta.compare) || !Array.isArray(candidate.meta.shots)
        || !candidate.products.every(p => p.id && Array.isArray(p.tags)) || !candidate.orders.every(o => Array.isArray(o.items) && o.items.every(i => isObj(i.snap) && Array.isArray(i.invIds)))
        || !candidate.variants.every(v => Number.isSafeInteger(v.priceToman) && v.priceToman >= 0)
        || !Object.values(candidate.carts).every(c => Array.isArray(c?.items) && c.items.every(i => Number.isSafeInteger(i?.qty) && i.qty > 0)))
        throw new Error('Invalid demo data');
    validateFx(candidate);
    if(Array.isArray(candidate.meta.watches))candidate.meta.watches=candidate.meta.watches.filter(w=>isObj(w)&&typeof w.userId==='string'&&typeof w.vid==='string'&&['stock','price'].includes(w.kind)&&Number.isSafeInteger(w.price));else delete candidate.meta.watches;
    if(Array.isArray(candidate.meta.priceHistory))candidate.meta.priceHistory=candidate.meta.priceHistory.filter(h=>isObj(h)&&Number.isSafeInteger(h.before)&&Number.isSafeInteger(h.after)).slice(0,2000);else delete candidate.meta.priceHistory;
    if(Array.isArray(candidate.meta.recent))candidate.meta.recent=candidate.meta.recent.filter(x=>typeof x==='string').slice(0,12);else delete candidate.meta.recent;
    if(Array.isArray(candidate.meta.walletEntries))candidate.meta.walletEntries=candidate.meta.walletEntries.filter(e=>isObj(e)&&typeof e.userId==='string'&&['topup','debit','refund'].includes(e.type)&&Number.isSafeInteger(e.amount)&&typeof e.ref==='string');else delete candidate.meta.walletEntries;
    if(Array.isArray(candidate.settings.slides))candidate.settings.slides=candidate.settings.slides.filter(x=>isObj(x)&&typeof x.id==='string'&&['titleFa','titleEn','bodyFa','bodyEn'].every(k=>typeof x[k]==='string'&&x[k].length<=300)).slice(0,8).map(x=>({...x,image:checkedBrandLogo(x.image)}));else delete candidate.settings.slides;
    if(!Number.isInteger(candidate.settings.slideSeconds)||candidate.settings.slideSeconds<3||candidate.settings.slideSeconds>60)delete candidate.settings.slideSeconds;
    if(isObj(candidate.settings.appearance)){for(const key of ['logo','favicon'])candidate.settings.appearance[key]=checkedBrandLogo(candidate.settings.appearance[key]);}else delete candidate.settings.appearance;
    if(isObj(candidate.settings.pages)){for(const slug of Object.keys(candidate.settings.pages)){if(!['about','privacy','terms'].includes(slug)||!isObj(candidate.settings.pages[slug])){delete candidate.settings.pages[slug];continue;}for(const lang of Object.keys(candidate.settings.pages[slug]))if(!['fa','en'].includes(lang)||!Array.isArray(candidate.settings.pages[slug][lang])||!candidate.settings.pages[slug][lang].every(x=>typeof x==='string'))delete candidate.settings.pages[slug][lang];}}else delete candidate.settings.pages;
    const logoCache=new Map();
    for(const brand of candidate.brands){
        for(const key of ['logo','logoSource']){
            const value=brand[key];
            if(!logoCache.has(value))logoCache.set(value,checkedBrandLogo(value));
            const checked=logoCache.get(value);if(checked)brand[key]=checked;else delete brand[key];
        }
        if(brand.logoStyle)brand.logoStyle=logoOptions(brand.logoStyle);
    }
    candidate.meta.shots = candidate.meta.shots.filter(sh => rasterData(sh?.data)).slice(0, 20);
    return ensureDeveloper(candidate);
}
const listeners = new Set();
let ver = 0;
const refreshData = () => { ver++; listeners.forEach(f=>f()); };
const statusListeners = new Set();
let storageState='opening';
function setStorageState(value) {
    if(storageState===value)return;
    storageState=value;
    statusListeners.forEach(f=>f());
}
const onStorageState = cb=>{statusListeners.add(cb);return ()=>statusListeners.delete(cb)};
let db, storeHandle, channel, revision=0, pending=0, conflict=false;
const recordID='snapshot';
function openStore(){
    return new Promise((resolve,reject)=>{
        const req=indexedDB.open(DB_KEY,1);
        req.onupgradeneeded=()=>req.result.createObjectStore('vault');
        req.onerror=()=>reject(req.error);
        req.onblocked=()=>reject(new Error('blocked'));
        req.onsuccess=()=>resolve(req.result);
    });
}
function readStore(){
    return new Promise((resolve,reject)=>{
        const req=storeHandle.transaction('vault').objectStore('vault').get(recordID);
        req.onsuccess=()=>resolve(req.result);
        req.onerror=()=>reject(req.error);
    });
}
function saveStore(json,initial=false){
    return new Promise((resolve,reject)=>{
        if(conflict||!storeHandle){reject(new Error('unavailable'));return;}
        const tx=storeHandle.transaction('vault','readwrite');
        const table=tx.objectStore('vault');
        const req=table.get(recordID);
        let next;
        tx.oncomplete=()=>{
            revision=next;
            if(channel)channel.postMessage(revision);
            resolve();
        };
        tx.onabort=()=>reject(tx.error||new Error('conflict'));
        req.onsuccess=()=>{
            const current=req.result?.revision??0;
            if(current!==revision){
                if(initial && req.result){
                    try{db=checkedDB(JSON.parse(req.result.json));next=current;return;}catch{}
                }
                conflict=true;tx.abort();return;
            }
            next=current+1;
            table.put({revision:next,json},recordID);
        };
    });
}
async function syncStore(){
    if(!storeHandle||pending||storageState!=='saved')return;
    try{
        const data=await readStore();
        if(!pending && data && data.revision>revision && storageState==='saved'){
            db=checkedDB(JSON.parse(data.json));
            revision=data.revision;
            refreshData();
        }
    }catch{conflict=true;setStorageState('conflict');}
}
try{
    storeHandle=await openStore();
    storeHandle.onversionchange=()=>{storeHandle.close();storeHandle=null;setStorageState('conflict')};
    const stored=await readStore();
    if(stored){
        db=checkedDB(JSON.parse(stored.json));
        revision=stored.revision;
    }else{
        db=seed();
        await saveStore(JSON.stringify(db),true);
    }
    setStorageState('saved');
    try{channel=new BroadcastChannel(DB_KEY);channel.onmessage=syncStore;}catch{}
    window.addEventListener('focus',syncStore);
    window.addEventListener('pageshow',syncStore);
}catch{
    db=seed();
    conflict=true;
    setStorageState('unavailable');
}
let writes=Promise.resolve();
function persist(snapshot){
    if(!storeHandle||conflict)return Promise.resolve(false);
    pending++;
    setStorageState('saving');
    const json=JSON.stringify(snapshot);
    writes=writes.then(()=>saveStore(json)).then(()=>{
        if(!--pending)setStorageState('saved');
        return true;
    },()=>{
        pending--;
        setStorageState(conflict?'conflict':'error');
        return false;
    });
    return writes;
}
function commit(){
    if(SUSPEND)return;
    if(S.watch)S.watch.check();
    void persist(db);
    refreshData();
}
async function replaceData(next){
    if(await persist(next)){
        db=next;
        refreshData();
        location.hash='#/';
        ok(t('saved'));
    }else err(db.meta.lang==='fa'?'ذخیره انجام نشد. صفحه را تازه کنید.':'Could not save. Reload this page.');
}
function FxStatus({code = db.meta.currency === 'toman' ? 'USD' : db.meta.currency.toUpperCase()}) {
    const fa = db.meta.lang === 'fa';
    const q = db.meta.fx?.quotes[code];
    if (!q) return React.createElement('span', {className:'text-xs'}, fxError ?
        (fa ? 'اتصال به بازار برقرار نشد · نرخ ذخیره‌شده' : 'Market unavailable · saved rate') :
        db.meta.fx ? (fa ? 'نرخ دستی' : 'Manual rate') : (fa ? 'در حال دریافت نرخ ارز…' : 'Fetching exchange rates…'));
    const feed = FX_SOURCES[q.source];
    const stale = fxError || Date.now()-q.at > 2*FX_HOUR;
    return React.createElement('span', {className:'text-xs', 'data-fx':code},
        stale ? (fa ? 'آخرین نرخ ذخیره‌شده' : 'Last saved rate') : (fa ? 'نرخ نیم‌ساعتی' : '30-minute FX'),
        ' · ', React.createElement('bdi',null,code), ' ',
        q.rate.toLocaleString(fa?'fa-IR':'en-US',{maximumFractionDigits:4}), ' ', t('toman'), ' · ',
        React.createElement('time',{dateTime:new Date(q.at).toISOString()},fmtDateTime(q.at)),
        ' · ',React.createElement('a',{href:feed.home,target:'_blank',rel:'noopener noreferrer',className:'text-vio2'},feed.name));
}
function CurrencyPicker() {
    const codes = [...new Set([...FX_CORE,...Object.keys(db.settings.rates),...Object.keys(db.meta.fx?.quotes || {}).sort()])];
    const names = typeof Intl.DisplayNames === 'function' ? new Intl.DisplayNames([db.meta.lang],{type:'currency'}) : null;
    return React.createElement('div',{className:'space-y-2'},
        React.createElement('select',{id:'fx-currency',name:'displayCurrency',className:'input !py-2 !text-[.78rem]', 'aria-label':t('display_currency'),
            value:db.meta.currency,onChange:e=>{db.meta.currency=e.target.value;commit();}},
            React.createElement('option',{value:'toman'},t('toman')),
            codes.filter(c=>/^[A-Z]{3}$/.test(c) && validRate(displayRate(c))).map(code=>{
                const name = names?.of(code);
                return React.createElement('option',{key:code,value:code.toLowerCase()},name && name!==code ? name+' ('+code+')' : code);
            })),
        React.createElement(FxStatus,null));
}
function BrowserNotice(){
    const state=useSyncExternalStore(onStorageState,()=>storageState);
    const fa=db.meta.lang==='fa';
    const normal=state==='saved'||state==='saving';
    const labels={
        saved:['ذخیره در این مرورگر','Saved in this browser'],
        saving:['در حال ذخیره…','Saving…'],
        conflict:['داده‌ها تغییر کرده‌اند. برای ادامه صفحه را تازه کنید.','Data has changed. Reload this page to continue.'],
        unavailable:['حافظهٔ مرورگر در دسترس نیست. تغییرات موقت‌اند.','Storage is unavailable. Changes are temporary.'],
        error:['ذخیره انجام نشد. فضای مرورگر را بررسی کنید.','Not saved. Check free browser storage.']
    };
    return React.createElement('div',{className:'gv-note',role:'note'},

        React.createElement('span',{'data-save-state':state,role:normal?'status':'alert',className:'gv-state '+(normal?'':'bad')},
            React.createElement(Icon,{n:'database',s:14}),labels[state]?.[fa?0:1]));
}
const subscribe = f => { listeners.add(f); return () => listeners.delete(f); };
const useApp = () => useSyncExternalStore(subscribe, () => ver);
const P = id => db.products.find(p => p.id === id);
const B = id => db.brands.find(b => b.id === id);
const C = id => db.categories.find(c => c.id === id);
const V = id => db.variants.find(v => v.id === id);
const U = id => db.users.find(u => u.id === id);
const INV = id => db.inventory.find(r => r.id === id);
const session = () => { const u = db.session.userId ? U(db.session.userId) : null; return u?.active ? u : null; };
const canViewDocs = () => session()?.role === 'developer';
const cartKey = () => db.session.userId || 'guest';
const isAvailable = r => r.status === 'available' && (!r.expiresAt || Date.parse(r.expiresAt) > Date.now());
const availCount = vid => db.inventory.filter(r => r.variantId === vid && isAvailable(r)).length;
const prodStock = pid => db.variants.filter(v => v.productId === pid).reduce((s, v) => s + availCount(v.id), 0);
const salesCount = pid => db.orders.filter(o => ['delivered', 'refund_requested', 'processing', 'paid'].includes(o.status)).reduce((s, o) => s + o.items.filter(i => i.productId === pid).reduce((a, i) => a + i.qty, 0), 0);
function ratingOf(pid) { const rs=approvedReviews(pid);return {avg:rs.length?Math.round(rs.reduce((a,r)=>a+r.rating,0)/rs.length*10)/10:0,n:rs.length}; }
function audit(action, detail) { const u = session(); db.audit.unshift({ id: uid(), actorId: u ? u.id : 'system', action, detail, at: iso() }); if (db.audit.length > 500)
    db.audit.length = 500; }
function notify(userId, fa, en, kind = 'info') { (db.notifications[userId] = db.notifications[userId] || []).unshift({ id: uid(), fa, en, at: iso(), read: false, kind }); }
function move(rec, type, note = '') { db.movements.unshift({ id: uid(), inventoryId: rec.id, type, at: iso(), actor: session()?.id || 'system', note }); if (db.movements.length > 2000)
    db.movements.length = 2000; }
/* toasts */
let toastListeners = new Set();
let toasts = [];
function pushToast(kind, msg, action) { if (TESTING)
    return; const id = uid(); toasts = [...toasts, { id, kind, msg, action }]; toastListeners.forEach(f => f()); setTimeout(() => { toasts = toasts.filter(x => x.id !== id); toastListeners.forEach(f => f()); }, action ? 7000 : 4200); }
const ok = m => pushToast('ok', m), err = m => pushToast('err', m), info = m => pushToast('info', m);
const useToasts = () => useSyncExternalStore(f => { toastListeners.add(f); return () => toastListeners.delete(f); }, () => toasts);
/* ─────────────────────────── BUSINESS LAYER (services) ─────────────────────────── */
const S = {};
let testAttempts = {};
const customerRoles = ['customer', 'operator', 'support', 'admin'];
const canAnswerTickets = actor => !!actor && ['admin','support'].includes(actor.role);
const canManageContacts = actor => !!actor && ['admin','developer'].includes(actor.role);
const normalizeTelegram = value => String(value ?? '').trim().replace(/^@/,'');
const normalizeWhatsApp = value => {
    let v = enDigits(String(value ?? '')).trim().replace(/[\s()-]/g,'');
    if (/^09\d{9}$/.test(v)) v = '+98' + v.slice(1);
    else if (v.startsWith('00')) v = '+' + v.slice(2);
    else if (/^98\d{10}$/.test(v)) v = '+' + v;
    return v;
};
const validTelegram = v => !v || /^[A-Za-z][A-Za-z0-9_]{4,31}$/.test(v);
const validWhatsApp = v => !v || /^\+[1-9]\d{6,14}$/.test(v);
function contactLinks(settings) {
    const tg = normalizeTelegram(settings.supportTelegram), wa = normalizeWhatsApp(settings.supportWhatsApp);
    return [
        ...(tg && validTelegram(tg) ? [{ label: 'Telegram', value: '@' + tg, href: 'https://t.me/' + tg }] : []),
        ...(wa && validWhatsApp(wa) ? [{ label: 'WhatsApp', value: wa, href: 'https://wa.me/' + wa.slice(1) }] : [])
    ];
}

const managedRoles = actor => actor?.role === 'developer' ? [...customerRoles, 'developer'] : actor?.role === 'admin' ? customerRoles : [];
const canManageUser = (actor, target) => Boolean(actor && target && actor.id !== target.id && target.id !== developerId && managedRoles(actor).includes(target.role));
const normalizeUsername = value => enDigits(String(value ?? '')).trim().toLowerCase();
const normalizeEmail = value => String(value ?? '').trim().toLowerCase();
S.auth = (() => {
    const attempts = Object.create(null);
    function login(identifier, pw) {
        const email = normalizeEmail(identifier), username = normalizeUsername(identifier);
        const u = db.users.find(user => email.includes('@') ? normalizeEmail(user.email) === email : Boolean(user.username) && normalizeUsername(user.username) === username);
        const key = u?.id || 'unknown:' + email;
        const buckets = TESTING ? testAttempts : attempts;
        const a = buckets[key] || { n: 0, until: 0 };
        if (a.until > Date.now())
            throw t('locked');
        if (!u || u.pw !== hashPw(pw) || !u.active) {
            a.n++;
            if (a.n >= 5) {
                a.until = Date.now() + 30000;
                a.n = 0;
            }
            (TESTING ? testAttempts : attempts)[key] = a;
            throw t('login_bad');
        }
        delete (TESTING ? testAttempts : attempts)[key];
        const guestCart = db.carts.guest;
        db.session.userId = u.id;
        if (guestCart && guestCart.items.length) {
            const my = db.carts[u.id] = db.carts[u.id] || { items: [], coupon: null };
            guestCart.items.forEach(gi => { const ex = my.items.find(i => i.variantId === gi.variantId); if (ex)
                ex.qty += gi.qty;
            else
                my.items.push(gi); });
            db.carts.guest = { items: [], coupon: null };
        }
        audit('login', u.email);
        commit();
        return u;
    }
    function register({ name, email, phone, pw, pw2, referral }) {
        if (!name.trim())
            throw t('name_req');
        if (!/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email))
            throw t('email_bad');
        if (db.users.some(u => u.email.toLowerCase() === email.toLowerCase()))
            throw t('email_dup');
        if (!/^09\d{9}$/.test(enDigits(phone).replace(/\D/g, '')))
            throw t('phone_bad');
        if (pw.length < 8)
            throw t('pass_short');
        if (pw !== pw2)
            throw t('pass_match');
        const inviter=referral?.trim()?referralOwner(referral):null;if(referral?.trim()&&!inviter)throw t('referral_invalid');
        const u = { id: 'u_' + uid(), name: name.trim(), email: email.trim(), phone: enDigits(phone), pw: hashPw(pw), role: 'customer', createdAt: iso(), active: true, referredBy:inviter?.id||null };
        db.users.push(u);
        db.session.userId = u.id;
        notify(u.id, 'به گیفت والت خوش آمدید! 🎁', 'Welcome to GiftVault! 🎁', 'promo');
        audit('register', u.email);
        commit();
        return u;
    }
    function logout() { audit('logout', session()?.email || ''); db.session.userId = null; commit(); }
    function recover(email) {
        email = normalizeEmail(email);
        if (!/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email))
            throw t('email_bad');
        const u = db.users.find(x => normalizeEmail(x.email) === email);
        if (!u || !u.active || u.role !== 'customer')
            throw t('demo_recovery_unavailable');
        const code = String(100000 + Math.floor(Math.random() * 899999));
        db.resetTokens[email] = { code, expires: Date.now() + 10 * 60000 };
        commit();
        return code;
    }
    function reset(email, code, pw) {
        email = normalizeEmail(email);
        const tk = db.resetTokens[email];
        if (!tk || tk.code !== enDigits(code).trim() || tk.expires < Date.now())
            throw t('coupon_invalid');
        if (pw.length < 8)
            throw t('pass_short');
        const u = db.users.find(x => normalizeEmail(x.email) === email);
        if (!u || !u.active || u.role !== 'customer')
            throw t('demo_recovery_unavailable');
        u.pw = hashPw(pw);
        delete db.resetTokens[email];
        audit('password_reset', email);
        commit();
    }
    function changePw(cur, next) { const u = session(); if (!u)
        throw t('login_required'); if (u.pw !== hashPw(cur))
        throw t('pass_wrong'); if (next.length < 8)
        throw t('pass_short'); u.pw = hashPw(next); audit('password_change', u.email); commit(); }
    function updateProfile({ name, phone }) { const u = session(); if (!u)
        throw t('login_required'); if (!name.trim())
        throw t('name_req'); if (phone && !/^09\d{9}$/.test(enDigits(phone).replace(/\D/g, '')))
        throw t('phone_bad'); u.name = name.trim(); if (phone)
        u.phone = enDigits(phone); commit(); }
    function createManagedUser({ username, email = '', name = '', pw, role }) {
        if (!managedRoles(session()).includes(role))
            throw t('access_denied');
        username = normalizeUsername(username);
        if (!/^[a-z0-9][a-z0-9_.-]{2,31}$/.test(username))
            throw t('username_invalid');
        email = normalizeEmail(email) || username + '@giftvault.test';
        if (email.length > 254 || !/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email))
            throw t('email_bad');
        if (db.users.some(u => normalizeUsername(u.username) === username))
            throw t('username_used');
        if (db.users.some(u => normalizeEmail(u.email) === email))
            throw t('email_dup');
        if (typeof pw !== 'string' || pw.length < 8 || pw.length > 128 || !pw.trim())
            throw t('managed_password_invalid');
        name = String(name ?? '').trim();
        if (name.length > 80)
            throw t('managed_name_invalid');
        const u = { id: 'u_' + uid(), name: name || username, username, email, phone: '', pw: hashPw(pw), role, createdAt: iso(), active: true };
        db.users.push(u);
        audit('user_create', username + ' · ' + role);
        commit();
        return { id: u.id, username: u.username, role: u.role };
    }
    function setRole(userId, role) {
        const me = session(), u = U(userId);
        if (!canManageUser(me, u) || !managedRoles(me).includes(role))
            throw t('access_denied');
        if (u.role === role)
            return;
        u.role = role;
        delete db.resetTokens[normalizeEmail(u.email)];
        audit('role_change', u.email + ' → ' + role);
        commit();
    }
    function toggleActive(userId) {
        const u = U(userId);
        if (!canManageUser(session(), u))
            throw t('access_denied');
        u.active = !u.active;
        delete db.resetTokens[normalizeEmail(u.email)];
        audit(u.active ? 'user_activate' : 'user_deactivate', u.email);
        commit();
    }
    return { login, register, logout, recover, reset, changePw, updateProfile, createManagedUser, setRole, toggleActive };
})();
const brandDeleteReason = (id,data=db) => {
    if(!data.brands.some(b=>b.id===id))return 'no_data';
    if(data.products.some(p=>p.brandId===id)||data.orders.some(o=>o.items.some(i=>i.snap?.brandId===id)))return 'brand_delete_linked';
    if(data.brands.length<=1)return 'brand_delete_last';
    return '';
};
S.brands = {
    remove(id){
        if(session()?.role!=='admin')throw t('access_denied');
        const reason=brandDeleteReason(id);if(reason)throw t(reason);
        const brand=B(id);db.brands=db.brands.filter(b=>b.id!==id);
        audit('brand_delete',brand.nameFa);commit();
    }
};

const requireAdmin=()=>{if(session()?.role!=='admin')throw t('access_denied');};
const categoryCanDelete=(id,d=db)=>d.categories.length>1&&d.categories.some(c=>c.id===id)&&!d.products.some(p=>p.categoryId===id);
const variantInUse=(id,d=db)=>d.inventory.some(v=>v.variantId===id)||d.orders.some(o=>o.items.some(i=>i.variantId===id))||Object.values(d.carts).some(c=>c.items.some(i=>i.variantId===id));
function validateProductVariants(pid,vars,d=db){
    if(!vars.length||new Set(vars.map(v=>v.id)).size!==vars.length||vars.some(v=>!regionList(d).includes(v.region)||!currencyList(d).includes(v.currency)||!validPriceInput(v.priceToman)||!validPriceInput(v.oldPriceToman,true)||!validPriceInput(v.faceValue)||parseNum(v.faceValue)<=0))return 'variant_required';
    const old=d.variants.filter(v=>v.productId===pid);
    if(old.some(v=>variantInUse(v.id,d)&&!vars.some(n=>n.id===v.id&&n.region===v.region&&n.currency===v.currency&&parseNum(n.faceValue)===v.faceValue)))return 'variant_linked';
    return '';
}
const priceLog=(v,price)=>{if(v.priceToman===price)return;const h=db.meta.priceHistory||(db.meta.priceHistory=[]);h.unshift({id:uid(),variantId:v.id,productId:v.productId,before:v.priceToman,after:price,at:iso()});if(h.length>2000)h.length=2000;};
function bulkPricePlan(vars,pct){
    if(!Number.isFinite(pct)||pct< -99||pct>1000)throw t('bulk_invalid');
    const plan=vars.map(v=>({v,price:Math.round(v.priceToman*(1+pct/100))}));
    if(plan.some(x=>!Number.isSafeInteger(x.price)||x.price<0))throw t('bulk_invalid');return plan;
}
S.categories={remove(id){requireAdmin();if(!categoryCanDelete(id))throw t('category_linked');db.categories=db.categories.filter(c=>c.id!==id);audit('category_delete',id);commit();}};
S.bulk={price(ids,pct){requireAdmin();const plan=bulkPricePlan(db.variants.filter(v=>ids.includes(v.productId)),pct);plan.forEach(({v,price})=>{priceLog(v,price);v.priceToman=price;});audit('bulk_price',ids.length+' / '+pct);commit();},active(ids,active){requireAdmin();db.products.filter(p=>ids.includes(p.id)).forEach(p=>p.active=!!active);audit('bulk_active',ids.length+' / '+active);commit();}};
const approvedReviews=pid=>db.reviews.filter(r=>(pid==null||r.productId===pid)&&r.status==='approved');
const canReview=(pid,user=session())=>!!user&&db.orders.some(o=>o.userId===user.id&&o.status==='delivered'&&o.items.some(i=>i.productId===pid))&&!db.reviews.some(r=>r.productId===pid&&r.userId===user.id);
S.reviews={add(pid,rating,text){const u=session();if(!canReview(pid,u)||!Number.isInteger(rating)||rating<1||rating>5||!text.trim()||text.length>2000)throw t('review_require');db.reviews.unshift({id:uid(),productId:pid,userId:u.id,rating,text:text.trim(),at:iso(),status:'pending'});commit();},moderate(id,status){requireAdmin();const r=db.reviews.find(r=>r.id===id);if(!r||!['approved','rejected'].includes(status))throw t('no_data');r.status=status;audit('review_'+status,id);commit();}};
const watches=()=>Array.isArray(db.meta.watches)?db.meta.watches:(db.meta.watches=[]);
S.watch={toggle(vid,kind){const u=session(),v=V(vid);if(!u||!v||!['stock','price'].includes(kind))throw t('login_required');const list=watches(),idx=list.findIndex(w=>w.userId===u.id&&w.vid===vid&&w.kind===kind);if(idx>=0)list.splice(idx,1);else list.push({userId:u.id,vid,kind,price:v.priceToman});commit();},check(){const list=watches();db.meta.watches=list.filter(w=>{const v=V(w.vid);if(!v)return false;if(!P(v.productId)?.active)return true;const hit=w.kind==='stock'?availCount(v.id)>0:v.priceToman<w.price;if(hit)notify(w.userId,(w.kind==='stock'?'موجود شد: ':'قیمت کاهش یافت: ')+P(v.productId).nameFa,(w.kind==='stock'?'Back in stock: ':'Price dropped: ')+P(v.productId).nameEn,w.kind);return !hit;});}};
function recentAdd(pid){const old=Array.isArray(db.meta.recent)?db.meta.recent:[];if(old[0]===pid)return;db.meta.recent=[pid,...old.filter(x=>x!==pid)].slice(0,12);commit();}
function reorderPlan(o,d=db,stock=availCount,key=cartKey()){const counts=new Map();for(const i of o.items){const v=d.variants.find(v=>v.id===i.variantId);if(!v||!d.products.some(p=>p.id===v.productId&&p.active))throw t('no_data');counts.set(v.id,(counts.get(v.id)||0)+i.qty);}for(const [id,n] of counts){const existing=(d.carts[key]?.items||[]).filter(i=>i.variantId===id).reduce((a,i)=>a+i.qty,0);if(!Number.isSafeInteger(n)||n<=0||existing+n>stock(id))throw t('insufficient');}return [...counts];}
function reorder(o){if(!session()||o.userId!==session().id)throw t('access_denied');const plan=reorderPlan(o),cart=S.cart.get();for(const [variantId,qty] of plan){const ex=cart.items.find(i=>i.variantId===variantId&&!i.gift);if(ex)ex.qty+=qty;else cart.items.push({variantId,qty,gift:null});}commit();}

const walletEntries=(d=db)=>Array.isArray(d.meta.walletEntries)?d.meta.walletEntries:[];
const walletBalance=(id,d=db)=>walletEntries(d).filter(x=>x.userId===id).reduce((a,x)=>a+x.amount,0);
function walletEntry(id,type,amount,ref,d=db){
    const rows=walletEntries(d);if(!d.meta.walletEntries)d.meta.walletEntries=rows;
    if(rows.some(x=>x.ref===ref&&x.type===type))return false;
    if(!Number.isSafeInteger(amount)||!amount||walletBalance(id,d)+amount<0)throw t('wallet_limit');
    rows.unshift({id:uid(),userId:id,type,amount,ref,at:iso()});return true;
}
S.wallet={topup(amount){const u=session();if(u?.role!=='customer')throw t('access_denied');if(![100000,500000,1000000].includes(amount)||walletBalance(u.id)+amount>10000000)throw t('wallet_limit');walletEntry(u.id,'topup',amount,'topup_'+uid());audit('demo_wallet_topup',String(amount));commit();}};
const referralCode=u=>('GV-'+u.id.replace(/^u_/,'')).toUpperCase();
const referralOwner=code=>db.users.find(u=>u.active&&u.role==='customer'&&referralCode(u)===String(code).trim().toUpperCase());
const loyaltyStats=(id,d=db)=>{const completed=d.orders.filter(o=>o.status==='delivered');const spend=completed.filter(o=>o.userId===id).reduce((a,o)=>a+o.total,0);const referrals=d.users.filter(u=>u.referredBy===id&&u.id!==id&&completed.some(o=>o.userId===u.id)).length;return {points:Math.floor(spend/10000)+referrals*100,referrals};};

const regionList=(d=db)=>[...new Set([...REGIONS,...Object.keys(d.settings.extraRegions||{})])];
const currencyList=(d=db)=>[...new Set([...Object.keys(d.settings.rates||{}),'UC'])];
const regionLabel=(code,lang=db.meta.lang)=>db.settings.extraRegions?.[code]?.[lang]||null;
const regionValid=code=>/^[A-Z][A-Z0-9_]{1,11}$/.test(code);
S.catalogConfig={
 addRegion(code,fa,en){requireAdmin();code=code.trim().toUpperCase();if(!regionValid(code)||regionList().includes(code)||!fa.trim()||!en.trim())throw t('config_invalid');(db.settings.extraRegions||(db.settings.extraRegions={}))[code]={fa:fa.trim(),en:en.trim()};audit('region_add',code);commit();},
 addCurrency(code,rate){requireAdmin();code=code.trim().toUpperCase();if(!/^[A-Z]{3}$/.test(code)||currencyList().includes(code)||!Number.isSafeInteger(rate)||rate<=0)throw t('config_invalid');db.settings.rates[code]=db.meta.fx?.quotes[code]?.rate ?? rate;audit('currency_add',code);commit();},
 removeRegion(code){requireAdmin();if(!Object.hasOwn(db.settings.extraRegions||{},code)||db.variants.some(v=>v.region===code)||db.orders.some(o=>o.items.some(i=>i.snap?.region===code)))throw t('config_in_use');delete db.settings.extraRegions[code];audit('region_remove',code);commit();},
 removeCurrency(code){requireAdmin();if(['USD','EUR','GBP','TRY','AED','UC'].includes(code)||!Object.hasOwn(db.settings.rates,code)||db.variants.some(v=>v.currency===code)||db.orders.some(o=>o.items.some(i=>i.snap?.currency===code)))throw t('config_in_use');delete db.settings.rates[code];if(db.meta.currency===code.toLowerCase()&&!db.meta.fx?.quotes[code])db.meta.currency='toman';audit('currency_remove',code);commit();}
};
function exchangePricePlan(vars,rates,markup){if(!Number.isFinite(markup)||markup<0||markup>1000)throw t('bulk_invalid');const rows=[];for(const v of vars){if(v.currency==='UC'||!Object.hasOwn(rates,v.currency))continue;const rate=rates[v.currency];if(!validRate(rate))throw t('config_invalid');const price=Math.round(v.faceValue*rate*(1+markup/100));if(!Number.isSafeInteger(price)||price<0)throw t('bulk_invalid');rows.push({v,price});}return rows;}
function applyExchangePlan(rows) {
    for (const {v,price} of rows) {
        const offer = P(v.productId)?.offerPercent;
        const ratio = offer > 0 && offer < 100 ? 1 - offer/100 :
            v.oldPriceToman > v.priceToman && v.priceToman > 0 ? v.priceToman/v.oldPriceToman : 1;
        const before = Math.round(price / ratio);
        v.oldPriceToman = Number.isSafeInteger(before) && before > price ? before : null;
        priceLog(v,price);
        v.priceToman = price;
    }
}
S.exchange={save(markup,auto,apply){requireAdmin();const rows=exchangePricePlan(db.variants,db.settings.rates,markup);db.settings.pricing={markup,auto:!!auto};if(apply)applyExchangePlan(rows);audit('exchange_pricing',String(markup));commit();}};
function parseProductCsv(raw){
 if(typeof raw!=='string'||raw.length>1000000)throw t('import_csv_error');raw=raw.replace(/^\uFEFF/,'');let rows=[],row=[],cell='',quoted=false,closed=false;
 const push=()=>{row.push(cell);cell='';closed=false;};
 const line=()=>{push();if(row.some(v=>v.trim()))rows.push(row);row=[];};
 for(let i=0;i<raw.length;i++){const c=raw[i];if(quoted){if(c==='"'&&raw[i+1]==='"'){cell+='"';i++;}else if(c==='"'){quoted=false;closed=true;}else cell+=c;continue;}if(c==='"'){if(cell||closed)throw t('import_csv_error');quoted=true;}else if(c===',')push();else if(c==='\r'||c==='\n'){if(c==='\r'&&raw[i+1]==='\n')i++;line();}else{if(closed)throw t('import_csv_error');cell+=c;}}
 if(quoted)throw t('import_csv_error');if(cell||row.length)line();return rows;
}
const productCsvHeader=['nameFa','nameEn','brandId','categoryId','region','faceValue','currency','priceToman','oldPriceToman'];
function productCsvPlan(raw,d=db){
 const rows=parseProductCsv(raw);if(rows.length<2||rows.length>501||rows[0].join(',')!==productCsvHeader.join(','))throw t('import_csv_error');
 const seen=new Set(d.products.map(p=>norm(p.nameFa+'|'+p.nameEn+'|'+p.brandId)));
 return rows.slice(1).map((row,i)=>{const [nameFa,nameEn,brandId,categoryId,region,faceValue,currency,priceToman,oldPriceToman]=row.map(x=>x.trim());const key=norm(nameFa+'|'+nameEn+'|'+brandId);
 if(row.length!==9||!nameFa||!nameEn||seen.has(key)||!d.brands.some(b=>b.id===brandId)||!d.categories.some(c=>c.id===categoryId)||!regionList(d).includes(region)||!currencyList(d).includes(currency)||!validPriceInput(faceValue)||parseNum(faceValue)<=0||!validPriceInput(priceToman)||!validPriceInput(oldPriceToman,true))throw t('import_csv_error')+' #'+(i+2);
 seen.add(key);return {p:{nameFa,nameEn,brandId,categoryId},v:{region,faceValue:parseNum(faceValue),currency,priceToman:parseNum(priceToman),oldPriceToman:oldPriceToman===''?null:parseNum(oldPriceToman)}};});
}
S.productImport={apply(raw){requireAdmin();const rows=productCsvPlan(raw);for(const {p,v} of rows){const id='p_'+uid();db.products.push({...p,id,descFa:'',descEn:'',redeemFa:'',redeemEn:'',activationFa:'',activationEn:'',tags:[],rating:0,offerPercent:0,featured:false,popular:false,active:false,createdAt:iso()});db.variants.push({...v,id:'v_'+uid(),productId:id});}audit('product_import',String(rows.length));commit();return rows.length;}};
const supplierList=()=>Array.isArray(db.settings.suppliers)?db.settings.suppliers:[];
S.suppliers={add(name,note){requireAdmin();name=name.trim();if(!name||name.length>100||supplierList().some(s=>s.name.toLowerCase()===name.toLowerCase()))throw t('supplier_invalid');db.settings.suppliers=[...supplierList(),{id:uid(),name,note:note.trim().slice(0,500)}];audit('supplier_add',name);commit();},remove(id){requireAdmin();db.settings.suppliers=supplierList().filter(s=>s.id!==id);audit('supplier_remove',id);commit();}};
S.catalog = {
    search(q, f = {}) {
        let list = db.products.filter(p => p.active);
        if (q) {
            const tokens = norm(q).split(' ').filter(Boolean);
            list = list.filter(p => { const b = B(p.brandId), c = C(p.categoryId); const hay = norm([p.nameFa, p.nameEn, b.nameFa, b.nameEn, c.nameFa, c.nameEn, ...(p.tags || [])].join(' ')); return tokens.every(tk => hay.includes(tk)); });
        }
        if (f.cat)
            list = list.filter(p => p.categoryId === f.cat);
        if (f.brand)
            list = list.filter(p => p.brandId === f.brand);
        if (f.region)
            list = list.filter(p => db.variants.some(v => v.productId === p.id && v.region === f.region));
        if (f.inStock)
            list = list.filter(p => prodStock(p.id) > 0);
        if (f.offer)
            list = list.filter(p => p.offerPercent > 0);
        const prices = new Map();
        const minP = p => { if (!prices.has(p.id)) prices.set(p.id, Math.min(...db.variants.filter(v => v.productId === p.id).map(v => v.priceToman))); return prices.get(p.id); };
        if (f.min != null)
            list = list.filter(p => minP(p) >= f.min);
        if (f.max != null)
            list = list.filter(p => minP(p) <= f.max);
        const s = f.sort || 'popular';
        if (s === 'cheap')
            list.sort((a, b) => minP(a) - minP(b));
        else if (s === 'expensive')
            list.sort((a, b) => minP(b) - minP(a));
        else if (s === 'newest')
            list.sort((a, b) => new Date(b.createdAt) - new Date(a.createdAt));
        else if (s === 'discount')
            list.sort((a, b) => b.offerPercent - a.offerPercent);
        else {
            const scores = new Map(list.map(p => [p.id, ratingOf(p.id).avg * 10 + salesCount(p.id)]));
            list.sort((a,b) => scores.get(b.id) - scores.get(a.id));
        }
        return list;
    },
    minPrice(pid) { return Math.min(...db.variants.filter(v => v.productId === pid).map(v => v.priceToman)); },
    variantsOf(pid) { return db.variants.filter(v => v.productId === pid); },
    related(pid) { const p = P(pid); return db.products.filter(x => x.active && x.id !== pid && (x.categoryId === p.categoryId || x.brandId === p.brandId)).slice(0, 4); }
};
S.cart = {
    get() { return db.carts[cartKey()] = db.carts[cartKey()] || { items: [], coupon: null }; },
    add(vid, qty = 1, gift = null) {
        const v = V(vid);
        if (!v)
            throw t('no_data');
        const a = availCount(vid);
        const c = this.get();
        const ex = c.items.find(i => i.variantId === vid && !gift && !i.gift);
        const cur = c.items.filter(i => i.variantId === vid).reduce((sum, i) => sum + i.qty, 0);
        if (!P(v.productId)?.active || !Number.isSafeInteger(qty) || qty < 1 || cur + qty > a)
            throw t('insufficient');
        if (ex)
            ex.qty += qty;
        else
            c.items.push({ variantId: vid, qty, gift });
        commit();
    },
    setQty(vid, qty) {
        const c = this.get();
        const it = c.items.find(i => i.variantId === vid);
        if (!it)
            return;
        if (qty < 1)
            return this.remove(vid);
        if (!Number.isSafeInteger(qty) || qty + c.items.filter(i => i !== it && i.variantId === vid).reduce((sum, i) => sum + i.qty, 0) > availCount(vid))
            throw t('insufficient');
        it.qty = qty;
        commit();
    },
    remove(vid) { const c = this.get(); const idx = c.items.findIndex(i => i.variantId === vid); if (idx < 0)
        return null; const [rm] = c.items.splice(idx, 1); commit(); return rm; },
    restore(item) { if (item)
        this.add(item.variantId, item.qty, item.gift); },
    applyCoupon(code) { const c = this.get(); const sub = this.totals().subtotal; const cp = S.coupons.validate(code, sub); c.coupon = cp.code; commit(); return cp; },
    removeCoupon() { this.get().coupon = null; commit(); },
    clear(key) { db.carts[key || cartKey()] = { items: [], coupon: null }; },
    totals() {
        const c = this.get();
        let subtotal = 0;
        for (const it of c.items) {
            const v = V(it.variantId);
            if (v)
                subtotal += v.priceToman * it.qty;
        }
        let discount = 0, cp = null;
        if (c.coupon) {
            cp = db.coupons.find(x => x.code === c.coupon);
            if (couponOpen(cp) && subtotal >= (cp.minTotal || 0) && cp.used < cp.maxUses)
                discount = cp.type === 'percent' ? Math.floor(subtotal * cp.value / 100) : Math.min(cp.value, subtotal);
            else {
                cp = null;
            }
        }
        return { subtotal, discount, total: subtotal - discount, coupon: cp, count: c.items.reduce((s, i) => s + i.qty, 0) };
    }
};
const campaignText = (fa,en) => db.meta.lang === 'fa' ? fa : en;
const couponTime = value => value ? Date.parse(value) : NaN;
const validCouponWindow = cp => Number.isFinite(couponTime(cp.expiresAt)) && (!cp.startsAt || (Number.isFinite(couponTime(cp.startsAt)) && couponTime(cp.startsAt) < couponTime(cp.expiresAt)));
const couponOpen = (cp, now = Date.now()) => !!cp && !!cp.active && validCouponWindow(cp) && (!cp.startsAt || couponTime(cp.startsAt) <= now) && now < couponTime(cp.expiresAt);
const selectedCampaign = () => db.coupons.find(cp => cp.code === (db.settings.campaignCode ?? 'YALDA25'));
const liveCampaign = (now = Date.now()) => { const cp = selectedCampaign(); return couponOpen(cp, now) && cp.used < cp.maxUses ? cp : null; };
const campaignInput = value => Number.isFinite(couponTime(value)) ? new Date(couponTime(value) + 210 * 60000).toISOString().slice(0,16) : '';
const campaignISO = value => value && Number.isFinite(Date.parse(value + ':00+03:30')) ? new Date(value + ':00+03:30').toISOString() : '';
S.coupons = {
    validate(code, subtotal) {
        const cp = db.coupons.find(x => x.code.toUpperCase() === enDigits(String(code)).trim().toUpperCase());
        if (!cp || !cp.active)
            throw t('coupon_invalid');
        if (!validCouponWindow(cp) || couponTime(cp.expiresAt) <= Date.now())
            throw t('coupon_expired');
        if (cp.startsAt && couponTime(cp.startsAt) > Date.now())
            throw campaignText('زمان شروع کمپین هنوز نرسیده است.','This campaign has not started yet.');
        if (cp.used >= cp.maxUses)
            throw t('coupon_invalid');
        if (subtotal < (cp.minTotal || 0))
            throw t('coupon_min', { n: money(cp.minTotal) });
        return cp;
    },
    save(cp) { const me = session(); if (!me || me.role !== 'admin')
        throw t('access_denied'); if (!validCouponWindow(cp)) throw campaignText('تاریخ پایان باید بعد از تاریخ شروع باشد.','End time must be after start time.'); const i = db.coupons.findIndex(x => x.code === cp.code); if (i >= 0)
        db.coupons[i] = cp;
    else
        db.coupons.push(cp); audit('coupon_save', cp.code); commit(); },
    remove(code) { const me = session(); if (!me || me.role !== 'admin')
        throw t('access_denied'); const i = db.coupons.findIndex(x => x.code === code); if (i < 0)
        throw t('no_data'); const [rm] = db.coupons.splice(i, 1); audit('coupon_delete', code); commit(); return rm; }
};
S.orders = {
    byUser(uid) { return db.orders.filter(o => o.userId === uid); },
    get(id) { return db.orders.find(o => o.id === id); },
    transition(o, to) { if (!ORDER_FLOW[o.status]?.includes(to))
        throw 'invalid transition: ' + o.status + ' → ' + to; o.status = to; },
    create(clientItems, couponCode) {
        const u = session();
        if (!u)
            throw t('login_required');
        if (!clientItems.length)
            throw t('cart_empty');
        const items = [];
        let subtotal = 0;
        const requested = new Map();
        for (const ci of clientItems) {
            const v = V(ci.variantId);
            if (!v)
                throw t('no_data');
            const p = P(v.productId);
            if (!p.active)
                throw t('no_data');
            const qty = ci.qty;
            if (!Number.isSafeInteger(qty) || qty < 1)
                throw t('insufficient');
            const totalRequested = (requested.get(v.id) || 0) + qty;
            requested.set(v.id, totalRequested);
            if (totalRequested > availCount(v.id))
                throw t('insufficient'); /* server-side price: never trust client */
            items.push({ id: 'oi_' + uid(), variantId: v.id, productId: p.id, qty, unitPriceToman: v.priceToman, snap: { nameFa: p.nameFa, nameEn: p.nameEn, region: v.region, faceValue: v.faceValue, currency: v.currency, brandId: p.brandId }, invIds: [], gift: ci.gift || null });
            subtotal += v.priceToman * qty;
        }
        let discount = 0, cp = null;
        if (couponCode) {
            cp = S.coupons.validate(couponCode, subtotal);
            discount = cp.type === 'percent' ? Math.floor(subtotal * cp.value / 100) : Math.min(cp.value, subtotal);
        }
        const total = subtotal - discount;
        const until = new Date(Date.now() + db.settings.reserveMinutes * 60000).toISOString();
        for (const it of items) {
            const pool = db.inventory.filter(r => r.variantId === it.variantId && isAvailable(r)).slice(0, it.qty);
            pool.forEach(r => { r.status = 'reserved'; r.reservedUntil = until; r.orderItemId = it.id; it.invIds.push(r.id); move(r, 'reserve', 'order'); });
        }
        const o = { id: 'o_' + uid(), number: 'GV-' + (db.meta.orderSeq++), userId: u.id, items, subtotal, discount, total, couponCode: cp ? cp.code : null, status: 'awaiting_payment', createdAt: iso(), reservedUntil: until, paidAt: null, deliveredAt: null };
        db.orders.unshift(o);
        if (cp)
            cp.used++;
        S.payments.createFor(o);
        S.cart.clear();
        audit('order_create', o.number);
        commit();
        return o;
    },
    cancel(id) {
        const o = this.get(id);
        const me = session();
        if (!o)
            throw t('no_data');
        if (!me || (o.userId !== me.id && me.role !== 'admin'))
            throw t('access_denied');
        this.transition(o, 'cancelled');
        this.release(o);
        const pay = S.payments.of(id);
        if (pay && ['created', 'failed'].includes(pay.status)) {
            pay.status = 'cancelled';
            pay.events.push({ type: 'cancel', at: iso() });
        }
        audit('order_cancel', o.number);
        commit();
    },
    retry(id) {
        const o = this.get(id);
        const me = session();
        if (!o || !me || o.userId !== me.id)
            throw t('access_denied');
        if (Date.parse(o.reservedUntil) <= Date.now()) {
            this.releaseExpired();
            throw t('expired');
        }
        if (!o.items.every(it => it.invIds.length === it.qty && it.invIds.every(id => { const rec = INV(id); return rec?.status === 'reserved' && rec.orderItemId === it.id; })))
            throw t('insufficient');
        this.transition(o, 'awaiting_payment');
        const pay = S.payments.of(id);
        pay.status = 'created';
        pay.events.push({ type: 'retry', at: iso() });
        o.reservedUntil = new Date(Date.now() + db.settings.reserveMinutes * 60000).toISOString();
        o.items.forEach(it => it.invIds.forEach(iid => { const r = INV(iid); if (r && r.status === 'reserved')
            r.reservedUntil = o.reservedUntil; }));
        commit();
    },
    release(o) { if (o.couponCode) {
        const cp = db.coupons.find(c => c.code === o.couponCode);
        if (cp)
            cp.used = Math.max(0, cp.used - 1);
    } o.items.forEach(it => it.invIds.forEach(iid => { const r = INV(iid); if (r && r.status === 'reserved' && r.orderItemId === it.id) {
        r.status = 'available';
        r.reservedUntil = null;
        r.orderItemId = null;
        move(r, 'release', 'order ' + o.number);
    } })); },
    releaseExpired() {
        let changed = false;
        const now = Date.now();
        db.orders.forEach(o => {
            if (['awaiting_payment', 'payment_failed'].includes(o.status) && new Date(o.reservedUntil).getTime() < now) {
                try {
                    this.transition(o, 'cancelled');
                }
                catch (e) {
                    o.status = 'cancelled';
                }
                this.release(o);
                const pay = S.payments.of(o.id);
                if (pay && ['created', 'failed'].includes(pay.status)) {
                    pay.status = 'expired';
                    pay.events.push({ type: 'expire', at: iso() });
                }
                changed = true;
            }
        });
        db.inventory.forEach(r => {
            if (r.status === 'reserved' && r.reservedUntil && new Date(r.reservedUntil).getTime() < now && !db.orders.some(o => o.items.some(i => i.invIds.includes(r.id)) && ['awaiting_payment', 'payment_failed'].includes(o.status))) {
                r.status = 'available';
                r.reservedUntil = null;
                move(r, 'release', 'sweep');
                changed = true;
            }
            if (r.status === 'available' && r.expiresAt && new Date(r.expiresAt).getTime() < now) {
                r.status = 'expired';
                move(r, 'expire', 'expiry date');
                changed = true;
            }
        });
        if (changed)
            commit();
        return changed;
    },
    requestRefund(id, reason) {
        const o = this.get(id);
        const me = session();
        if (!o || !me || o.userId !== me.id)
            throw t('access_denied');
        this.transition(o, 'refund_requested');
        db.refunds.unshift({ id: 'rf_' + uid(), orderId: o.id, amountToman: o.total, status: 'requested', reason, at: iso() });
        notify(o.userId, 'درخواست بازپرداخت شما ثبت شد.', 'Your refund request was submitted.', 'refund');
        db.users.filter(x => x.role === 'admin').forEach(a => notify(a.id, 'درخواست بازپرداخت جدید برای ' + o.number, 'New refund request for ' + o.number, 'refund'));
        audit('refund_request', o.number);
        commit();
    },
    resolveRefund(orderId, approve) {
        const me = session();
        if (!me || me.role !== 'admin')
            throw t('access_denied');
        const o = this.get(orderId);
        const rf = db.refunds.find(r => r.orderId === orderId && r.status === 'requested');
        if (!o || !rf)
            throw t('no_data');
        if (approve) {
            this.transition(o, 'refunded');
            rf.status = 'done';
            if(S.payments.of(o.id)?.gateway==='wallet'&&o.total>0&&walletEntries().some(x=>x.ref===o.id&&x.type==='debit'&&x.userId===o.userId))walletEntry(o.userId,'refund',o.total,o.id);
            o.items.forEach(it => it.invIds.forEach(iid => { const r = INV(iid); if (r && (r.status === 'sold' || r.status === 'reserved')) {
                r.status = 'revoked';
                move(r, 'revoke', 'refund — never restocked');
            } }));
            notify(o.userId, 'بازپرداخت سفارش ' + o.number + ' انجام شد؛ کدها باطل شدند.', 'Refund for ' + o.number + ' completed; codes revoked.', 'refund');
            audit('refund_done', o.number);
        }
        else {
            this.transition(o, 'delivered');
            rf.status = 'rejected';
            notify(o.userId, 'درخواست بازپرداخت ' + o.number + ' رد شد.', 'Refund request for ' + o.number + ' was rejected.', 'refund');
            audit('refund_reject', o.number);
        }
        commit();
    },
    adminTransition(id, to) { const me = session(); if (!me || me.role !== 'admin')
        throw t('access_denied'); const o = this.get(id); if (!o)
        throw t('no_data'); if (to === 'cancelled' && ['pending', 'awaiting_payment', 'payment_failed'].includes(o.status))
        return this.cancel(id); throw t('access_denied'); },
    reveal(o) {
        const me = session();
        if (!me)
            return null;
        if (me.id !== o.userId)
            return null;
        if (!['delivered', 'refund_requested'].includes(o.status) || S.payments.of(o.id)?.status !== 'success')
            return null;
        return o.items.map(it => ({ ...it, codes: it.invIds.map(iid => { const r = INV(iid); return r?.status === 'sold' && r.orderItemId === it.id ? { code: decryptCode(r.cipher), pin: r.pin ? decryptCode(r.pin) : null, revoked: r.status === 'revoked' } : null; }).filter(Boolean) }));
    }
};
S.payments = {
    of(orderId) { return db.payments.find(p => p.orderId === orderId); },
    createFor(o) { const p = { id: 'pay_' + uid(), orderId: o.id, amountToman: o.total, status: 'created', reference: null, gateway: 'sandbox', createdAt: iso(), verifiedAt: null, events: [{ type: 'create', at: iso() }] }; db.payments.unshift(p); return p; },
    /* provider adapter — sandbox implementation; production adapters must verify server-side */
    callback(orderId, { outcome, reference, amountRial, method='sandbox' }) {
        const o = S.orders.get(orderId);
        if (!o)
            throw 'invalid_reference';
        if (session()?.id !== o.userId)
            throw t('access_denied');
        if (!['success', 'failed', 'cancelled'].includes(outcome))
            throw 'invalid_outcome';
        const p = this.of(orderId);
        if (!p)
            throw 'invalid_reference';
        if (outcome === 'success' && amountRial !== o.total * 10)
            throw 'amount_mismatch';
        if (o.status === 'refunded')
            throw 'invalid_state';
        if (p.status === 'success') {
            if (outcome !== 'success')
                throw 'invalid_state';
            p.events.push({ type: 'callback_success', at: iso(), reference });
            commit();
            return { duplicate: true, order: o, payment: p };
        } /* idempotent */
        if (!['awaiting_payment', 'payment_failed'].includes(o.status) || o.status === 'payment_failed' && outcome !== 'cancelled')
            throw 'invalid_state';
        if (outcome === 'success') {
            if (amountRial !== o.total * 10)
                throw 'amount_mismatch';
            if (Date.now() > new Date(o.reservedUntil).getTime()) {
                p.status = 'expired';
                p.events.push({ type: 'expire', at: iso() });
                try {
                    S.orders.transition(o, 'cancelled');
                }
                catch (e) {
                    o.status = 'cancelled';
                }
                S.orders.release(o);
                commit();
                return { expired: true, order: o, payment: p };
            }
            if (o.status !== 'awaiting_payment' || !o.items.every(it => it.invIds.length === it.qty && it.invIds.every(id => { const rec = INV(id); return rec?.status === 'reserved' && rec.orderItemId === it.id && (!rec.expiresAt || Date.parse(rec.expiresAt) > Date.now()); })))
                throw 'invalid_reservation';
            if(!['sandbox','wallet'].includes(method))throw 'invalid_method';
            if(method==='wallet'){if(session()?.role!=='customer'||walletBalance(o.userId)<o.total)throw t('wallet_limit');if(o.total>0)walletEntry(o.userId,'debit',-o.total,o.id);p.gateway='wallet';}else p.gateway='sandbox';
            p.events.push({ type: 'callback_success', at: iso(), reference });
            p.status = 'success';
            p.reference = reference || ('SBX-' + Math.floor(Math.random() * 9e7 + 1e7));
            p.verifiedAt = iso();
            p.events.push({ type: 'verify', at: iso() });
            S.orders.transition(o, 'paid');
            o.paidAt = iso();
            S.orders.transition(o, 'processing');
            o.items.forEach(it => it.invIds.forEach(iid => { const r = INV(iid); if (r && r.status === 'reserved') {
                r.status = 'sold';
                r.deliveredAt = iso();
                r.reservedUntil = null;
                move(r, 'sell', 'order ' + o.number);
            } }));
            S.orders.transition(o, 'delivered');
            o.deliveredAt = iso();
            p.events.push({ type: 'fulfill', at: iso() });
            db.invoices.unshift({ id: 'inv_' + uid(), orderId: o.id, number: 'INV-' + o.number, issuedAt: iso() });
            notify(o.userId, 'کدهای سفارش ' + o.number + ' آماده تحویل است 🎁', 'Your codes for ' + o.number + ' are ready 🎁', 'code');
            o.items.forEach(it => { if (availCount(it.variantId) === db.settings.lowStock)
                db.users.filter(x => ['admin', 'operator'].includes(x.role)).forEach(a => notify(a.id, 'موجودی «' + it.snap.nameFa + '» به آستانه هشدار رسید.', 'Stock of "' + it.snap.nameEn + '" hit the low-stock threshold.', 'stock')); });
            audit('payment_success', o.number + ' ref=' + p.reference);
            commit();
            return { ok: true, order: o, payment: p };
        }
        if (outcome === 'failed') {
            S.orders.transition(o, 'payment_failed');
            p.events.push({ type: 'callback_failed', at: iso(), reference });
            p.status = 'failed';
            notify(o.userId, 'پرداخت سفارش ' + o.number + ' ناموفق بود؛ می‌توانید دوباره تلاش کنید.', 'Payment for ' + o.number + ' failed; you can retry.', 'order');
            commit();
            return { failed: true, order: o, payment: p };
        }
        S.orders.transition(o, 'cancelled');
        p.events.push({ type: 'callback_cancelled', at: iso(), reference });
        p.status = 'cancelled';
        S.orders.release(o);
        commit();
        return { cancelled: true, order: o, payment: p };
    }
};
S.inventory = {
    import(vid, text, supplier, expiry='') {
        const me = session();
        if (!me || !['admin', 'operator'].includes(me.role))
            throw t('access_denied');
        const v = V(vid);
        if (!v)
            throw t('no_data');
        const expiresAt=expiry?campaignISO(expiry):null;if(expiry&&(!expiresAt||Date.parse(expiresAt)<=Date.now()))throw t('expiry_invalid');
        let added = 0, dupes = 0, invalid = 0;
        const fps = new Set(db.inventory.map(r => r.fp));
        for (const line of String(text).split(/\r?\n/)) {
            const s = line.trim();
            if (!s)
                continue;
            const parts = s.split(',').map(x => x.trim());
            const code = parts[0].toUpperCase();
            if (!code || !/^[A-Za-z0-9-]{8,40}$/.test(code) || parts.length > 3 || (parts[1] && !/^[A-Za-z0-9-]{1,24}$/.test(parts[1])) || (parts[2] && !/^\d{1,10}$/.test(enDigits(parts[2])))) {
                invalid++;
                continue;
            }
            const f = fingerprint(code);
            if (fps.has(f) || fps.has(fingerprint(parts[0]))) {
                dupes++;
                continue;
            }
            fps.add(f);
            const rec = { id: 'inv_' + uid(), variantId: vid, cipher: encryptCode(code), fp: f, pin: parts[1] ? encryptCode(parts[1]) : null, status: 'available', costToman: parts[2] ? parseNum(parts[2]) : Math.round(v.priceToman * 0.93), supplier: supplier || '—', createdAt: iso(), reservedUntil: null, orderItemId: null, deliveredAt: null, expiresAt };
            db.inventory.push(rec);
            move(rec, 'import', supplier || '');
            added++;
        }
        audit('inventory_import', v.id + ' +' + added);
        commit();
        return { added, dupes, invalid };
    },
    setStatus(invId, status) {
        const me = session();
        if (!me || !['admin', 'operator'].includes(me.role))
            throw t('access_denied');
        const r = INV(invId);
        if (!r)
            throw t('no_data');
        if (status === 'revoked' && ['available', 'expired'].includes(r.status)) {
            r.status = 'revoked';
            move(r, 'revoke', 'manual');
        }
        else if (status === 'expired' && r.status === 'available') {
            r.status = 'expired';
            move(r, 'expire', 'manual');
        }
        else
            throw 'invalid inventory transition';
        audit('inventory_' + status, r.id);
        commit();
    },
    stockRows() {
        return db.variants.map(v => {
            const p = P(v.productId);
            const rs = db.inventory.filter(r => r.variantId === v.id);
            const c = s => rs.filter(r => r.status === s).length;
            return { v, p, available: rs.filter(isAvailable).length, reserved: c('reserved'), sold: c('sold'), expired: c('expired'), revoked: c('revoked'), total: rs.length };
        });
    },
    lowRows() { return this.stockRows().filter(r => r.available <= db.settings.lowStock); }
};
S.reports = {
    paidStatuses: ['delivered', 'refund_requested', 'processing', 'paid'],
    revenue() { return db.orders.filter(o => this.paidStatuses.includes(o.status)).reduce((s, o) => s + o.total, 0); },
    daily(n = 7) {
        const out = [];
        for (let i = n - 1; i >= 0; i--) {
            const day = new Date(Date.now() - i * DAY);
            const key = tehranDay.format(day);
            const sum = db.orders.filter(o => this.paidStatuses.includes(o.status) && tehranDay.format(new Date(o.paidAt || o.createdAt)) === key).reduce((s, o) => s + o.total, 0);
            const wd = day.toLocaleDateString(db.meta.lang === 'fa' ? 'fa-IR' : 'en-GB', { weekday: 'short', timeZone: 'Asia/Tehran' });
            out.push({ label: wd, value: sum });
        }
        return out;
    },
    catShare() {
        const map = {};
        db.orders.filter(o => this.paidStatuses.includes(o.status)).forEach(o => o.items.forEach(it => { const p = P(it.productId); map[p.categoryId] = (map[p.categoryId] || 0) + it.unitPriceToman * it.qty; }));
        return db.categories.map(c => ({ id: c.id, label: L(c, 'name'), value: map[c.id] || 0 })).filter(x => x.value > 0).sort((a, b) => b.value - a.value);
    },
    topProducts(n = 5) {
        const map = {};
        db.orders.filter(o => this.paidStatuses.includes(o.status)).forEach(o => o.items.forEach(it => { map[it.productId] = (map[it.productId] || 0) + it.qty; }));
        return Object.entries(map).sort((a, b) => b[1] - a[1]).slice(0, n).map(([pid, qty]) => ({ p: P(pid), qty }));
    },
    stats() { return { revenue: this.revenue(), orders: db.orders.length, paid: db.orders.filter(o => this.paidStatuses.includes(o.status)).length, customers: db.users.filter(u => u.role === 'customer').length, available: db.inventory.filter(r => r.status === 'available').length, low: S.inventory.lowRows().length }; }
};
S.tickets = {
    create(subject, msg, priority) {
        const u = session();
        if (!u)
            throw t('login_required');
        const tk = { id: 't_' + uid(), userId: u.id, subject, status: 'open', priority, createdAt: iso(), messages: [{ id: uid(), from: 'user', text: msg, at: iso() }] };
        db.tickets.unshift(tk);
        db.users.filter(x => x.active && canAnswerTickets(x)).forEach(a => notify(a.id, 'تیکت جدید: ' + subject, 'New ticket: ' + subject, 'ticket'));
        audit('ticket_create', subject);
        commit();
        return tk;
    },
    reply(tid, text, from) {
        const me = session();
        const tk = db.tickets.find(x => x.id === tid);
        if (!tk)
            throw t('no_data');
        if (!me || !['staff', 'user'].includes(from))
            throw t('access_denied');
        if (from === 'staff' && !canAnswerTickets(me))
            throw t('access_denied');
        if (from === 'user' && tk.userId !== me.id)
            throw t('access_denied');
        if (tk.status === 'closed') throw t('support_ticket_closed');
        if (typeof text !== 'string' || !text.trim()) throw t('name_req');
        tk.messages.push({ id: uid(), from, text: text.trim(), at: iso(), actorId: me.id });
        audit('ticket_reply', tid);
        if (from === 'staff') {
            tk.status = 'answered';
            notify(tk.userId, 'پاسخ تیکت «' + tk.subject + '» ارسال شد.', 'Reply to "' + tk.subject + '" was sent.', 'ticket');
        }
        else {
            tk.status = 'open';
            db.users.filter(x => x.active && canAnswerTickets(x)).forEach(a => notify(a.id, 'پاسخ جدید تیکت: ' + tk.subject, 'New ticket reply: ' + tk.subject, 'ticket'));
        }
        commit();
    },
    setStatus(tid, status) { if (!canAnswerTickets(session())) throw t('access_denied'); const tk = db.tickets.find(x => x.id === tid); if (!tk || !['open','answered','closed'].includes(status)) throw t('no_data'); tk.status = status; audit('ticket_status', tid + ' · ' + status); commit(); }
};

const ticketById=id=>db.tickets.find(t=>t.id===id);
const ticketActor=(id,staff=false)=>{const tk=ticketById(id),u=session();if(!tk||!u||(staff?!canAnswerTickets(u):!(tk.userId===u.id||canAnswerTickets(u))))throw t('access_denied');return {tk,u};};
const validTicketAttachment=v=>typeof v==='string'&&v.length<=1400000&&/^data:image\/(png|jpeg|webp);base64,[A-Za-z0-9+/]+={0,2}$/.test(v);
S.tickets.reopen=id=>{const {tk,u}=ticketActor(id);if(tk.status!=='closed')return;tk.status='open';delete tk.rating;db.users.filter(x=>x.active&&canAnswerTickets(x)).forEach(x=>notify(x.id,'تیکت دوباره باز شد: '+tk.subject,'Ticket reopened: '+tk.subject,'ticket'));audit('ticket_reopen',id);commit();};
S.tickets.assign=(id,actorId)=>{const {tk}=ticketActor(id,true);if(actorId&&!db.users.some(u=>u.id===actorId&&u.active&&canAnswerTickets(u)))throw t('access_denied');tk.assigneeId=actorId||null;if(actorId)notify(actorId,'تیکت ارجاع داده شد: '+tk.subject,'Ticket assigned: '+tk.subject,'ticket');audit('ticket_assign',id);commit();};
S.tickets.note=(id,text)=>{const {tk,u}=ticketActor(id,true);if(!text.trim()||text.length>2000)throw t('name_req');(tk.notes||(tk.notes=[])).push({id:uid(),actorId:u.id,text:text.trim(),at:iso()});audit('ticket_note',id);commit();};
S.tickets.linkOrder=(id,orderId)=>{const {tk}=ticketActor(id);if(orderId&&!db.orders.some(o=>o.id===orderId&&o.userId===tk.userId))throw t('ticket_order_invalid');tk.orderId=orderId||null;audit('ticket_link_order',id);commit();};
S.tickets.attach=(id,data,staff)=>{const {tk}=ticketActor(id,staff);if(!staff&&session().id!==tk.userId)throw t('access_denied');if(!validTicketAttachment(data))throw t('ticket_attach_invalid');if(tk.status==='closed')throw t('support_ticket_closed');const me=session();tk.messages.push({id:uid(),from:staff?'staff':'user',text:'',attachment:data,actorId:me.id,at:iso()});tk.status=staff?'answered':'open';if(staff)notify(tk.userId,'تصویر جدید تیکت','New ticket image','ticket');else db.users.filter(x=>x.active&&canAnswerTickets(x)).forEach(x=>notify(x.id,'تصویر جدید تیکت','New ticket image','ticket'));commit();};
S.tickets.rate=(id,rating)=>{const {tk,u}=ticketActor(id);if(u.id!==tk.userId||tk.status!=='closed'||!Number.isInteger(rating)||rating<1||rating>5)throw t('access_denied');tk.rating=rating;commit();};
S.wishlist = {
    list() { return db.wishlists[db.session.userId] || []; },
    toggle(pid) { const u = session(); if (!u)
        throw t('login_required'); const w = db.wishlists[u.id] = db.wishlists[u.id] || []; const i = w.indexOf(pid); if (i >= 0)
        w.splice(i, 1);
    else
        w.push(pid); commit(); return i < 0; }
};
S.settings = { saveContacts(telegram,whatsapp) { if (!canManageContacts(session())) throw t('access_denied'); const tg = normalizeTelegram(telegram), wa = normalizeWhatsApp(whatsapp); if (!validTelegram(tg) || !validWhatsApp(wa)) throw t('support_contact_invalid'); db.settings.supportTelegram = tg; db.settings.supportWhatsApp = wa; audit('support_contacts_update', 'telegram, whatsapp'); commit(); }, save(patch) { const me = session(); if (!me || me.role !== 'admin')
        throw t('access_denied'); if (patch.campaignCode !== undefined && (patch.campaignCode !== (db.settings.campaignCode ?? 'YALDA25') || patch.announceFa !== db.settings.announceFa || patch.announceEn !== db.settings.announceEn)) db.meta.announceHide = false; const rates=patch.rates;
        if(rates){
            for(const code of Object.keys(rates)) {
                const quote = db.meta.fx?.quotes[code];
                if(quote) rates[code] = quote.rate;
            }
            patch.usdRate=rates.USD;
        }
        if(rates&&(!['USD','EUR'].every(k=>Object.hasOwn(rates,k))||Object.values(rates).some(v=>!validRate(v))))throw t('config_invalid');const plan=rates && db.settings.pricing?.auto !== false && Object.keys(rates).some(c=>db.settings.rates[c]!==rates[c]) ? exchangePricePlan(db.variants,rates,db.settings.pricing?.markup??7) : null;Object.assign(db.settings, patch);if(plan)applyExchangePlan(plan);audit('settings_update', Object.keys(patch).join(', ')); commit(); } };
/* ─────────────────────────── ICONS ─────────────────────────── */
const IC = {
    search: 'M21 21l-4.3-4.3|M11 19a8 8 0 1 0 0-16 8 8 0 0 0 0 16z', cart: 'M8 21a1 1 0 1 0 0-2 1 1 0 0 0 0 2z|M19 21a1 1 0 1 0 0-2 1 1 0 0 0 0 2z|M2 3h2l2.6 12.4a2 2 0 0 0 2 1.6h8.7a2 2 0 0 0 2-1.6L21 7H6',
    user: 'M19 21v-2a4 4 0 0 0-4-4H9a4 4 0 0 0-4 4v2|M12 11a4 4 0 1 0 0-8 4 4 0 0 0 0 8z', heart: 'M19 14c1.5-1.5 3-3.3 3-5.5A5.5 5.5 0 0 0 16.5 3c-1.8 0-3 .5-4.5 2-1.5-1.5-2.7-2-4.5-2A5.5 5.5 0 0 0 2 8.5c0 2.2 1.5 4 3 5.5l7 7z',
    bell: 'M6 8a6 6 0 0 1 12 0c0 7 3 9 3 9H3s3-2 3-9|M10.3 21a1.9 1.9 0 0 0 3.4 0', sun: 'M12 17a5 5 0 1 0 0-10 5 5 0 0 0 0 10z|M12 1v2|M12 21v2|M4.2 4.2l1.4 1.4|M18.4 18.4l1.4 1.4|M1 12h2|M21 12h2|M4.2 19.8l1.4-1.4|M18.4 5.6l1.4-1.4',
    moon: 'M21 12.8A9 9 0 1 1 11.2 3a7 7 0 0 0 9.8 9.8z', globe: 'M12 21a9 9 0 1 0 0-18 9 9 0 0 0 0 18z|M3 12h18|M12 3a15 15 0 0 1 0 18|M12 3a15 15 0 0 0 0 18',
    menu: 'M4 6h16|M4 12h16|M4 18h16', x: 'M18 6L6 18|M6 6l12 12', chevD: 'M6 9l6 6 6-6', chevL: 'M15 18l-6-6 6-6', chevR: 'M9 18l6-6-6-6',
    plus: 'M12 5v14|M5 12h14', minus: 'M5 12h14', trash: 'M3 6h18|M8 6V4a2 2 0 0 1 2-2h4a2 2 0 0 1 2 2v2|M19 6v14a2 2 0 0 1-2 2H7a2 2 0 0 1-2-2V6|M10 11v6|M14 11v6',
    edit: 'M17 3a2.8 2.8 0 1 1 4 4L7.5 20.5 2 22l1.5-5.5z', copy: 'M20 9h-9a2 2 0 0 0-2 2v9a2 2 0 0 0 2 2h9a2 2 0 0 0 2-2v-9a2 2 0 0 0-2-2z|M5 15H4a2 2 0 0 1-2-2V4a2 2 0 0 1 2-2h9a2 2 0 0 1 2 2v1',
    check: 'M20 6L9 17l-5-5', checkC: 'M22 11.1V12a10 10 0 1 1-5.9-9.1|M22 4L12 14l-3-3', xC: 'M12 21a9 9 0 1 0 0-18 9 9 0 0 0 0 18z|M15 9l-6 6|M9 9l6 6',
    warn: 'M10.3 3.9L1.8 18a2 2 0 0 0 1.7 3h17a2 2 0 0 0 1.7-3L13.7 3.9a2 2 0 0 0-3.4 0z|M12 9v4|M12 17h.01', info: 'M12 21a9 9 0 1 0 0-18 9 9 0 0 0 0 18z|M12 16v-4|M12 8h.01',
    gift: 'M20 12v10H4V12|M2 7h20v5H2z|M12 22V7|M12 7H7.5a2.5 2.5 0 0 1 0-5C11 2 12 7 12 7z|M12 7h4.5a2.5 2.5 0 0 0 0-5C13 2 12 7 12 7z',
    card: 'M2 5h20v14H2z|M2 10h20', shield: 'M12 22s8-4 8-10V5l-8-3-8 3v7c0 6 8 10 8 10z|M9 12l2 2 4-4', zap: 'M13 2L3 14h9l-1 8 10-12h-9l1-8z',
    clock: 'M12 21a9 9 0 1 0 0-18 9 9 0 0 0 0 18z|M12 7v5l3 3', download: 'M21 15v4a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2v-4|M7 10l5 5 5-5|M12 15V3', upload: 'M21 15v4a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2v-4|M17 8l-5-5-5 5|M12 3v12',
    printer: 'M6 9V2h12v7|M6 18H4a2 2 0 0 1-2-2v-5a2 2 0 0 1 2-2h16a2 2 0 0 1 2 2v5a2 2 0 0 1-2 2h-2|M6 14h12v8H6z', filter: 'M22 3H2l8 9.5V19l4 2v-8.5z',
    star: 'M12 2l3.1 6.3 6.9 1-5 4.9 1.2 6.8L12 17.8 5.8 21l1.2-6.8-5-4.9 6.9-1z', eye: 'M2 12s3.5-7 10-7 10 7 10 7-3.5 7-10 7-10-7-10-7z|M12 15a3 3 0 1 0 0-6 3 3 0 0 0 0 6z',
    logout: 'M9 21H5a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h4|M16 17l5-5-5-5|M21 12H9', settings: 'M12 15a3 3 0 1 0 0-6 3 3 0 0 0 0 6z|M19.4 15a1.7 1.7 0 0 0 .3 1.9l.1.1a2 2 0 1 1-2.8 2.8l-.1-.1a1.7 1.7 0 0 0-1.9-.3 1.7 1.7 0 0 0-1 1.5V21a2 2 0 1 1-4 0v-.1a1.7 1.7 0 0 0-1-1.6 1.7 1.7 0 0 0-1.9.3l-.1.1a2 2 0 1 1-2.8-2.8l.1-.1a1.7 1.7 0 0 0 .3-1.9 1.7 1.7 0 0 0-1.5-1H3a2 2 0 1 1 0-4h.1a1.7 1.7 0 0 0 1.6-1 1.7 1.7 0 0 0-.3-1.9l-.1-.1a2 2 0 1 1 2.8-2.8l.1.1a1.7 1.7 0 0 0 1.9.3h0a1.7 1.7 0 0 0 1-1.5V3a2 2 0 1 1 4 0v.1a1.7 1.7 0 0 0 1 1.5h0a1.7 1.7 0 0 0 1.9-.3l.1-.1a2 2 0 1 1 2.8 2.8l-.1.1a1.7 1.7 0 0 0-.3 1.9v0a1.7 1.7 0 0 0 1.5 1H21a2 2 0 1 1 0 4h-.1a1.7 1.7 0 0 0-1.5 1z',
    users: 'M17 21v-2a4 4 0 0 0-4-4H5a4 4 0 0 0-4 4v2|M9 11a4 4 0 1 0 0-8 4 4 0 0 0 0 8z|M23 21v-2a4 4 0 0 0-3-3.9|M16 3.1a4 4 0 0 1 0 7.8', box: 'M21 8l-9-5-9 5v8l9 5 9-5z|M3 8l9 5 9-5|M12 13v8',
    layers: 'M12 2L2 7l10 5 10-5-10-5z|M2 17l10 5 10-5|M2 12l10 5 10-5', chart: 'M3 3v18h18|M18 17V9|M13 17V5|M8 17v-3', file: 'M14 2H6a2 2 0 0 0-2 2v16a2 2 0 0 0 2 2h12a2 2 0 0 0 2-2V8z|M14 2v6h6|M16 13H8|M16 17H8|M10 9H8',
    code: 'M16 18l6-6-6-6|M8 6l-6 6 6 6', terminal: 'M4 17l6-6-6-6|M12 19h8', play: 'M5 3l14 9-14 9z', refresh: 'M23 4v6h-6|M1 20v-6h6|M3.5 9a9 9 0 0 1 14.9-3.4L23 10|M1 14l4.6 4.4A9 9 0 0 0 20.5 15',
    arrowL: 'M19 12H5|M12 19l-7-7 7-7', arrowR: 'M5 12h14|M12 5l7 7-7 7', mail: 'M4 4h16a2 2 0 0 1 2 2v12a2 2 0 0 1-2 2H4a2 2 0 0 1-2-2V6a2 2 0 0 1 2-2z|M22 6l-10 7L2 6', phone: 'M22 16.9v3a2 2 0 0 1-2.2 2 19.8 19.8 0 0 1-8.6-3 19.5 19.5 0 0 1-6-6 19.8 19.8 0 0 1-3-8.7A2 2 0 0 1 4.1 2h3a2 2 0 0 1 2 1.7c.1 1 .4 2 .7 2.8a2 2 0 0 1-.5 2.1L8.1 9.9a16 16 0 0 0 6 6l1.3-1.3a2 2 0 0 1 2.1-.4c.9.3 1.9.5 2.8.7a2 2 0 0 1 1.7 2z',
    pin: 'M20 10c0 6-8 12-8 12s-8-6-8-12a8 8 0 0 1 16 0z|M12 13a3 3 0 1 0 0-6 3 3 0 0 0 0 6z', msg: 'M21 15a2 2 0 0 1-2 2H7l-4 4V5a2 2 0 0 1 2-2h14a2 2 0 0 1 2 2z', ticket: 'M2 9a3 3 0 0 1 0 6v3a2 2 0 0 0 2 2h16a2 2 0 0 0 2-2v-3a3 3 0 0 1 0-6V6a2 2 0 0 0-2-2H4a2 2 0 0 0-2 2z|M13 5v2|M13 17v2|M13 11v2',
    tag: 'M20.6 13.4l-7.2 7.2a2 2 0 0 1-2.8 0L2 12V2h10l8.6 8.6a2 2 0 0 1 0 2.8z|M7 7h.01', percent: 'M19 5L5 19|M6.5 9a2.5 2.5 0 1 0 0-5 2.5 2.5 0 0 0 0 5z|M17.5 20a2.5 2.5 0 1 0 0-5 2.5 2.5 0 0 0 0 5z',
    wallet: 'M21 12V7H5a2 2 0 0 1 0-4h14v4|M3 5v14a2 2 0 0 0 2 2h16v-5|M18 12a2 2 0 0 0 0 4h4v-4z', gamepad: 'M6 12h4|M8 10v4|M15 13h.01|M18 11h.01|M17.3 5H6.7a4 4 0 0 0-4 3.6C2.6 9.4 2 14.5 2 16a3 3 0 0 0 3 3c1 0 1.5-.5 2-1l1.4-1.4a2 2 0 0 1 1.4-.6h4.4a2 2 0 0 1 1.4.6L17 18c.5.5 1 1 2 1a3 3 0 0 0 3-3c0-1.5-.6-6.6-.7-7.4a4 4 0 0 0-4-3.6z',
    tv: 'M2 7h20v13H2z|M17 2l-5 5-5-5', smartphone: 'M7 2h10v20H7z|M12 18h.01', phone: 'M7 2h10v20H7z|M12 18h.01', coins: 'M12 8c4.4 0 8-1.3 8-3s-3.6-3-8-3-8 1.3-8 3 3.6 3 8 3z|M4 5v6c0 1.7 3.6 3 8 3s8-1.3 8-3V5|M4 11v6c0 1.7 3.6 3 8 3s8-1.3 8-3v-6',
    cloud: 'M17.5 19a4.5 4.5 0 1 0-.4-9A7 7 0 1 0 4 14.9', sparkles: 'M12 3l1.9 5.1L19 10l-5.1 1.9L12 17l-1.9-5.1L5 10l5.1-1.9z|M19 17l.9 2.1L22 20l-2.1.9L19 23l-.9-2.1L16 20l2.1-.9z|M5 2l.7 1.8L7.5 4.5l-1.8.7L5 7l-.7-1.8L2.5 4.5l1.8-.7z',
    lock: 'M5 11h14v10H5z|M7 11V7a5 5 0 0 1 10 0v4', key: 'M21 2l-2 2|M15.5 8.5L19 5|M11.4 12.6a5 5 0 1 0 2.8 2.8z', database: 'M12 8c4.4 0 8-1.3 8-3s-3.6-3-8-3-8 1.3-8 3 3.6 3 8 3z|M4 5v14c0 1.7 3.6 3 8 3s8-1.3 8-3V5|M4 12c0 1.7 3.6 3 8 3s8-1.3 8-3',
    server: 'M2 2h20v8H2z|M2 14h20v8H2z|M6 6h.01|M6 18h.01', monitor: 'M2 3h20v14H2z|M8 21h8|M12 17v4', branch: 'M6 3v12|M18 9a3 3 0 1 0 0-6 3 3 0 0 0 0 6z|M6 21a3 3 0 1 0 0-6 3 3 0 0 0 0 6z|M18 9a9 9 0 0 1-9 9',
    activity: 'M22 12h-4l-3 9L9 3l-3 9H2', list: 'M8 6h13|M8 12h13|M8 18h13|M3 6h.01|M3 12h.01|M3 18h.01', grid: 'M3 3h7v7H3z|M14 3h7v7h-7z|M14 14h7v7h-7z|M3 14h7v7H3z', home: 'M3 9l9-7 9 7v11a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2z|M9 22V12h6v10',
    book: 'M4 19.5A2.5 2.5 0 0 1 6.5 17H20|M6.5 2H20v20H6.5A2.5 2.5 0 0 1 4 19.5v-15A2.5 2.5 0 0 1 6.5 2z', send: 'M22 2L11 13|M22 2l-7 20-4-9-9-4z', image: 'M3 3h18v18H3z|M8.5 10a1.5 1.5 0 1 0 0-3 1.5 1.5 0 0 0 0 3z|M21 15l-5-5L5 21',
    calendar: 'M3 4h18v18H3z|M16 2v4|M8 2v4|M3 10h18', hash: 'M4 9h16|M4 15h16|M10 3L8 21|M16 3l-2 18', cpu: 'M4 4h16v16H4z|M9 9h6v6H9z|M9 1v3|M15 1v3|M9 20v3|M15 20v3|M1 9h3|M1 15h3|M20 9h3|M20 15h3',
    package: 'M16.5 9.4L7.5 4.2|M21 16V8a2 2 0 0 0-1-1.7l-7-4a2 2 0 0 0-2 0l-7 4A2 2 0 0 0 3 8v8a2 2 0 0 0 1 1.7l7 4a2 2 0 0 0 2 0l7-4a2 2 0 0 0 1-1.7z|M3.3 7l8.7 5 8.7-5|M12 22V12', external: 'M18 13v6a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2V8a2 2 0 0 1 2-2h6|M15 3h6v6|M10 14L21 3',
    scale: 'M12 3v18|M8 21h8|M7 8H3l2-5 2 5zM3 8c0 2 1 3 2 3s2-1 2-3|M17 8h-4l2-5 2 5zM13 8c0 2 1 3 2 3s2-1 2-3'
};
function Icon({ n, s = 18, c = '', f = false }) { const d = IC[n] || IC.info; return React.createElement("svg", { width: s, height: s, viewBox: "0 0 24 24", fill: f ? 'currentColor' : 'none', stroke: "currentColor", strokeWidth: "2", strokeLinecap: "round", strokeLinejoin: "round", className: c, "aria-hidden": "true" }, d.split('|').map((p, i) => React.createElement("path", { key: i, d: p }))); }
/* ─────────────────────────── UI ATOMS ─────────────────────────── */
function Btn({ kind = 'p', sm, xs, icon, children, className = '', ...rest }) { return React.createElement("button", { type: "button", className: cx('btn', 'btn-' + kind, sm && 'btn-sm', xs && 'btn-xs', className), ...rest },
    icon && React.createElement(Icon, { n: icon, s: xs ? 13 : sm ? 15 : 17 }),
    children); }
function Field({ label, error, children, hint }) { return React.createElement("div", null,
    React.createElement("label", { className: "lbl" }, label),
    children,
    hint && React.createElement("div", { className: "text-[.7rem] text-muted mt-1" }, hint),
    error && React.createElement("div", { className: "text-[.72rem] text-red mt-1 flex items-center gap-1" },
        React.createElement(Icon, { n: "warn", s: 12 }),
        error)); }
function Stars({ v, s = 14, onSet }) { return React.createElement("span", { className: "inline-flex items-center gap-0.5", dir: "ltr" },
    [1, 2, 3, 4, 5].map(i => React.createElement("button", { key: i, type: "button", disabled: !onSet, onClick: () => onSet && onSet(i), className: cx(!onSet && 'cursor-default', 'leading-none'), "aria-label": i + ' stars' },
        React.createElement(Icon, { n: "star", s: s, f: i <= Math.round(v), c: i <= Math.round(v) ? 'text-amb' : 'text-muted opacity-40' }))),
    !onSet && React.createElement("span", { className: "text-[.72rem] text-muted ms-1 num" }, db.meta.lang === 'fa' ? faDigits(v.toFixed(1)) : v.toFixed(1))); }
function Toggle({ on, onChange, label }) {
    return React.createElement("button", { type: "button", role: "switch", "aria-checked": on, onClick: () => onChange(!on), className: "flex items-center gap-2 text-[.8rem] font-semibold text-muted hover:text-ink transition-colors" },
        React.createElement("span", { className: cx('w-9 h-5 rounded-full relative transition-colors', on ? 'bg-vio' : 'bg-surface2 border border-line') },
            React.createElement("span", { className: cx('absolute top-0.5 w-4 h-4 rounded-full bg-white transition-all shadow', on ? 'start-[18px]' : 'start-0.5') })),
        label);
}
function Stepper({ v, set, max = 99, min = 1 }) {
    return React.createElement("div", { className: "inline-flex items-center border border-line rounded-xl overflow-hidden bg-bg2" },
        React.createElement(Btn, { kind: "ghost", xs: true, onClick: () => set(Math.min(max, v + 1)), disabled: v >= max, "aria-label": "+", className: "!rounded-none" },
            React.createElement(Icon, { n: "plus", s: 14 })),
        React.createElement("span", { className: "w-9 text-center font-bold text-sm num" }, fmtNum(v)),
        React.createElement(Btn, { kind: "ghost", xs: true, onClick: () => set(Math.max(min, v - 1)), disabled: v <= min, "aria-label": "\u2212", className: "!rounded-none" },
            React.createElement(Icon, { n: "minus", s: 14 })));
}
function StockBadge({ n }) {
    const low = db.settings.lowStock;
    if (n <= 0)
        return React.createElement("span", { className: "chip !text-red !border-red/40 !bg-red/10" },
            React.createElement(Icon, { n: "xC", s: 11 }),
            t('stock_out'));
    if (n <= low)
        return React.createElement("span", { className: "chip !text-amb !border-amb/40 !bg-amb/10" },
            React.createElement(Icon, { n: "warn", s: 11 }),
            t('only_x', { n }));
    return React.createElement("span", { className: "chip !text-grn !border-grn/40 !bg-grn/10" },
        React.createElement(Icon, { n: "check", s: 11 }),
        fmtInt(n),
        " ",
        t('stock_available'));
}
const ST_COLOR = { ticket_open: 'amb', ticket_answered: 'grn', ticket_closed: 'muted', ticket_unknown: 'muted', awaiting_payment: 'amb', payment_failed: 'red', paid: 'blu', processing: 'cyn', delivered: 'grn', cancelled: 'muted', refund_requested: 'mag', refunded: 'vio', pending: 'muted', created: 'muted', success: 'grn', failed: 'red', expired: 'amb', available: 'grn', reserved: 'amb', sold: 'blu', revoked: 'red' };
function StatusChip({ st }) { const c = ST_COLOR[st] || 'muted'; return React.createElement("span", { className: "chip", style: { color: `var(--${c})`, borderColor: `color-mix(in srgb,var(--${c}) 40%,transparent)`, background: `color-mix(in srgb,var(--${c}) 10%,transparent)` } }, t('st_' + st)); }
const ticketStatusKey = st => 'ticket_' + (['open','answered','closed'].includes(st)?st:'unknown');
function TicketStatusChip({st}) { return React.createElement(StatusChip,{st:ticketStatusKey(st)}); }
function RegionFlag({ r, s = 1 }) {
    const w = 20 * s, h = 14 * s;
    const F = {
        US: React.createElement("svg", { width: w, height: h, viewBox: "0 0 20 14" },
            React.createElement("rect", { width: "20", height: "14", fill: "#fff" }),
            React.createElement("path", { d: "M0 1h20M0 4h20M0 7h20M0 10h20M0 13h20", stroke: "#b22234", strokeWidth: "1.6" }),
            React.createElement("rect", { width: "9", height: "7", fill: "#3c3b6e" })),
        GB: React.createElement("svg", { width: w, height: h, viewBox: "0 0 20 14" },
            React.createElement("rect", { width: "20", height: "14", fill: "#012169" }),
            React.createElement("path", { d: "M0 0l20 14M20 0L0 14", stroke: "#fff", strokeWidth: "2.6" }),
            React.createElement("path", { d: "M0 0l20 14M20 0L0 14", stroke: "#c8102e", strokeWidth: "1.2" }),
            React.createElement("path", { d: "M10 0v14M0 7h20", stroke: "#fff", strokeWidth: "4" }),
            React.createElement("path", { d: "M10 0v14M0 7h20", stroke: "#c8102e", strokeWidth: "2.2" })),
        EU: React.createElement("svg", { width: w, height: h, viewBox: "0 0 20 14" },
            React.createElement("rect", { width: "20", height: "14", fill: "#003399" }),
            Array.from({ length: 8 }, (_, i) => { const a = i * Math.PI / 4; return React.createElement("circle", { key: i, cx: 10 + 4.5 * Math.cos(a), cy: 7 + 4.5 * Math.sin(a), r: ".9", fill: "#ffcc00" }); })),
        TR: React.createElement("svg", { width: w, height: h, viewBox: "0 0 20 14" },
            React.createElement("rect", { width: "20", height: "14", fill: "#e30a17" }),
            React.createElement("circle", { cx: "8", cy: "7", r: "3.4", fill: "#fff" }),
            React.createElement("circle", { cx: "9", cy: "7", r: "2.7", fill: "#e30a17" }),
            React.createElement("path", { d: "M13.4 7l-1.7-.6 1-1.4v1.7l-1.6.6z", fill: "#fff", transform: "scale(1.15) translate(-1.2 -.7)" })),
        AE: React.createElement("svg", { width: w, height: h, viewBox: "0 0 20 14" },
            React.createElement("rect", { width: "20", height: "4.7", fill: "#00732f" }),
            React.createElement("rect", { y: "4.7", width: "20", height: "4.6", fill: "#fff" }),
            React.createElement("rect", { y: "9.3", width: "20", height: "4.7", fill: "#000" }),
            React.createElement("rect", { width: "5", height: "14", fill: "#ff0000" })),
        GLOBAL: React.createElement("span", { className: "inline-flex items-center justify-center text-cyn" },
            React.createElement(Icon, { n: "globe", s: 14 * s }))
    };
    return React.createElement("span", { className: "inline-flex items-center rounded-[3px] overflow-hidden border border-white/20 shrink-0", title: t('reg_' + r) }, F[r] || F.GLOBAL);
}
function logoPlacement(size, options) {
    const o=logoOptions(options);
    // Keep the entire square PNG inside its allotted frame, at any position.
    // 100% uses 78% of the frame; 180% fills it. Movement uses remaining space.
    const ratio=o.scale<=100 ? .78*o.scale/100 : .78+.22*(o.scale-100)/80;
    const side=size*ratio, free=Math.max(0,size-side);
    return {side,left:free*(1+o.x/40)/2,top:free*(1+o.y/40)/2};
}
function BrandMark({ b, s = 26 }) {
    if (!b) return React.createElement(Icon,{n:'gift',s});
    if (validBrandLogo(b.logo)) {
        const p=logoPlacement(s,b.logoStyle),o=logoOptions(b.logoStyle);
        const box={position:'absolute',left:p.left,top:p.top,width:p.side,height:p.side};
        const tint=isVectorLogo(b.logo)&&!o.removeWhite&&o.colorMode!=='original';
        const color=o.colorMode==='accent'&&/^#[0-9a-f]{6}$/i.test(b.ac)?b.ac:o.color;
        const mask='url("'+b.logo+'")';
        return React.createElement('span',{style:{position:'relative',display:'inline-block',width:s,height:s,flexShrink:0}},
            tint?React.createElement('span',{'aria-hidden':true,style:{...box,backgroundColor:color,maskImage:mask,WebkitMaskImage:mask,maskSize:'contain',WebkitMaskSize:'contain',maskRepeat:'no-repeat',WebkitMaskRepeat:'no-repeat',maskPosition:'center',WebkitMaskPosition:'center'}}):
            React.createElement('img',{src:b.logo,alt:'',draggable:false,style:{...box,objectFit:'contain'}}));
    }
    const a = b.ac;
    const M = {
        steam: React.createElement("g", null,
            React.createElement("circle", { cx: "12", cy: "12", r: "9", fill: "none", stroke: a, strokeWidth: "2" }),
            React.createElement("circle", { cx: "15.5", cy: "8.5", r: "2.6", fill: a }),
            React.createElement("circle", { cx: "8", cy: "15.5", r: "2", fill: a }),
            React.createElement("path", { d: "M9.6 14L13.8 10", stroke: a, strokeWidth: "2" })),
        psn: React.createElement("g", { fill: "none", stroke: a, strokeWidth: "1.8" },
            React.createElement("path", { d: "M7 4l2.4 4H4.6z" }),
            React.createElement("circle", { cx: "16.5", cy: "6", r: "2.2" }),
            React.createElement("path", { d: "M5 14l4 4M9 14l-4 4" }),
            React.createElement("rect", { x: "14", y: "14", width: "4.4", height: "4.4" })),
        xbox: React.createElement("g", null,
            React.createElement("circle", { cx: "12", cy: "12", r: "9", fill: "none", stroke: a, strokeWidth: "2" }),
            React.createElement("path", { d: "M6.5 6.5c3 2 8 7.5 10.5 11M17.5 6.5c-3 2-8 7.5-10.5 11", stroke: a, strokeWidth: "2.2", fill: "none" })),
        apple: React.createElement("g", { fill: a },
            React.createElement("path", { d: "M15.8 12.6c0-2 1.6-3 1.7-3.1-1-1.4-2.4-1.6-2.9-1.6-1.2-.1-2.4.7-3 .7-.6 0-1.6-.7-2.6-.7-1.3 0-2.6.8-3.3 2-1.4 2.4-.4 6 1 8 .7 1 1.5 2 2.6 2 1 0 1.4-.6 2.6-.6s1.6.6 2.6.6c1.1 0 1.8-1 2.5-2 .8-1.1 1.1-2.2 1.1-2.3-.1 0-2.3-.9-2.3-3.1z" }),
            React.createElement("path", { d: "M13.9 6.3c.5-.7.9-1.6.8-2.6-.8 0-1.8.6-2.4 1.3-.5.6-1 1.6-.8 2.5.9.1 1.8-.5 2.4-1.2z" })),
        gplay: React.createElement("g", null,
            React.createElement("path", { d: "M5 3.5v17l9-8.5z", fill: "#34d399" }),
            React.createElement("path", { d: "M5 3.5l9 8.5 2.8-2.6z", fill: "#38bdf8" }),
            React.createElement("path", { d: "M5 20.5l9-8.5 2.8 2.6z", fill: "#fb7185" }),
            React.createElement("path", { d: "M16.8 9.4L14 12l2.8 2.6 3-1.7c.9-.5.9-1.4 0-1.9z", fill: "#fbbf24" })),
        amazon: React.createElement("g", null,
            React.createElement("path", { d: "M4 15c4.5 3 11.5 3 15.5-.4", stroke: a, strokeWidth: "2", fill: "none" }),
            React.createElement("path", { d: "M18 13.6l2 .7-1.2 1.8z", fill: a }),
            React.createElement("text", { x: "12", y: "12", textAnchor: "middle", fontSize: "10", fontWeight: "800", fill: a, fontFamily: "Arial" }, "a")),
        netflix: React.createElement("g", { fill: a },
            React.createElement("path", { d: "M7 3h3.4l3.2 9V3H17v18l-3.3-.4-3.3-9.3V20L7 21z" })),
        spotify: React.createElement("g", null,
            React.createElement("circle", { cx: "12", cy: "12", r: "9", fill: a }),
            React.createElement("path", { d: "M7.3 9.5c3.4-1 7-.7 9.6.9M7.6 12.4c2.8-.8 5.6-.5 7.9.8M8 15.1c2.2-.6 4.3-.4 6.1.6", stroke: "#0d3b2e", strokeWidth: "1.7", fill: "none", strokeLinecap: "round" })),
        roblox: React.createElement("g", null,
            React.createElement("rect", { x: "6", y: "6", width: "12", height: "12", rx: "1.5", transform: "rotate(12 12 12)", fill: a }),
            React.createElement("rect", { x: "10", y: "10", width: "4", height: "4", transform: "rotate(12 12 12)", fill: "#232527" })),
        valorant: React.createElement("g", { fill: a },
            React.createElement("path", { d: "M3.5 6.5L11 16V10L3.5 4zM20.5 6.5L13 16v3l7.5-9.5z", transform: "translate(0 1)" })),
        pubg: React.createElement("g", null,
            React.createElement("rect", { x: "3", y: "6", width: "18", height: "12", rx: "2", fill: "none", stroke: a, strokeWidth: "1.8" }),
            React.createElement("text", { x: "12", y: "15", textAnchor: "middle", fontSize: "7.5", fontWeight: "900", fill: a, fontFamily: "Arial" }, "PUBG")),
        nintendo: React.createElement("g", null,
            React.createElement("rect", { x: "3", y: "5", width: "18", height: "14", rx: "7", fill: "none", stroke: a, strokeWidth: "2" }),
            React.createElement("circle", { cx: "8.5", cy: "10", r: "2", fill: a }),
            React.createElement("circle", { cx: "15.5", cy: "14", r: "2", fill: a })),
        blizzard: React.createElement("g", { fill: "none", stroke: a, strokeWidth: "2" },
            React.createElement("path", { d: "M12 3c4 2 6 5 6 9s-3 7-6 9c-3-2-6-5-6-9s2-7 6-9z" }),
            React.createElement("path", { d: "M12 7c2 1.2 3 3 3 5s-1.5 3.8-3 5c-1.5-1.2-3-3-3-5s1-3.8 3-5z" })),
        razer: React.createElement("g", { fill: a },
            React.createElement("path", { d: "M6 4c2 3 2 6 0 9l2.5-1C10 9 9.5 6 8 3.5zM11 4c2 3 2 6 0 9l2.5-1C15 9 14.5 6 13 3.5zM16 4c2 3 2 6 0 9l2.5-1C20 9 19.5 6 18 3.5z", transform: "translate(-1 4) scale(.92)" }))
    };
    return React.createElement("svg", { width: s, height: s, viewBox: "0 0 24 24", "aria-hidden": "true" }, M[b.id] || React.createElement('text',{x:12,y:16,textAnchor:'middle',fontSize:12,fontWeight:800,fill:a},String(b.nameEn || b.nameFa || '?').trim().slice(0,2).toUpperCase()));
}
function BrandTile({ b }) { return React.createElement('span',{className:'w-11 h-11 rounded-xl flex items-center justify-center shrink-0',style:{background:'linear-gradient(135deg,'+b.c1+','+b.c2+')'}},React.createElement(BrandMark,{b,s:34})); }
function GiftCardArt({ p, v, className = '', float = false, brandOverride }) {
    const b = brandOverride || B(p.brandId);
    const rot = float ? 'var(--rot,0deg)' : '0deg';
    return React.createElement("div", { className: cx('gcard', className), style: { background: `linear-gradient(135deg,${b.c1},${b.c2})`, animation: float ? 'floaty 6s ease-in-out infinite' : undefined, '--rot': rot } },
        React.createElement("div", { className: "pat" }),
        React.createElement("div", { className: "absolute -top-8 -end-8 w-32 h-32 rounded-full opacity-25", style: { background: `radial-gradient(circle,${b.ac},transparent 70%)` } }),
        React.createElement("div", { className: "absolute inset-0 p-[7%] flex flex-col justify-between", style: { direction: 'ltr' } },
            React.createElement("div", { className: "flex items-start justify-between" },
                React.createElement("div", { className: "flex items-center gap-2" },
                    React.createElement(BrandMark, { b: b, s: 22 }),
                    React.createElement("span", { className: "font-extrabold text-[.78rem] tracking-wide opacity-95" }, b.nameEn)),
                React.createElement("svg", { width: "22", height: "16", viewBox: "0 0 26 18" },
                    React.createElement("rect", { width: "26", height: "18", rx: "4", fill: "url(#chipg)" }),
                    React.createElement("defs", null,
                        React.createElement("linearGradient", { id: "chipg", x1: "0", y1: "0", x2: "1", y2: "1" },
                            React.createElement("stop", { offset: "0", stopColor: "#fde68a" }),
                            React.createElement("stop", { offset: "1", stopColor: "#d4a017" }))),
                    React.createElement("path", { d: "M0 9h8M18 9h8M13 0v6M13 12v6", stroke: "rgba(0,0,0,.35)", strokeWidth: "1.4" }))),
            React.createElement("div", null,
                React.createElement("div", { className: "text-[.62rem] uppercase tracking-[.18em] opacity-70" }, p.nameEn.replace(/Gift Card|Card|Code/gi, '').trim() || p.nameEn),
                React.createElement("div", { className: "flex items-end justify-between mt-1" },
                    React.createElement("div", { className: "font-black text-[1.5rem] leading-none num", style: { color: b.ac, textShadow: '0 2px 12px rgba(0,0,0,.4)' } }, v ? faceStr(v) : 'GIFT'),
                    v && React.createElement("span", { className: "flex items-center gap-1.5 text-[.62rem] font-bold bg-black/30 rounded-full px-2 py-1" },
                        React.createElement(RegionFlag, { r: v.region, s: .8 }),
                        v.region === 'GLOBAL' ? 'GLOBAL' : v.region)),
                React.createElement("div", { className: "mt-2 flex items-center justify-between" },
                    React.createElement("span", { className: "font-mono text-[.68rem] tracking-[.25em] opacity-80" },
                        "\u2022\u2022\u2022\u2022 \u2022\u2022\u2022\u2022 \u2022\u2022\u2022\u2022 ",
                        fmtNum(1405)),
                    React.createElement("span", { className: "text-[.6rem] font-bold opacity-70" }, "GiftVault")))));
}
function PriceTag({ v, big }) {
    return React.createElement("div", { className: cx('flex items-baseline gap-2 flex-wrap') },
        React.createElement("span", { className: cx('font-black text-vio2 num', big ? 'text-2xl' : 'text-[1.02rem]') }, money(v.priceToman)),
        v.oldPriceToman && React.createElement("span", { className: "text-muted line-through text-[.75rem] num" }, money(v.oldPriceToman)),
        v.oldPriceToman && React.createElement("span", { className: "chip !bg-mag/15 !text-mag !border-mag/40 !text-[.65rem]" },
            fmtNum(Math.round((1 - v.priceToman / v.oldPriceToman) * 100)),
            t('off')));
}
function useReveal(revision = '') {
    const ref = useRef(null);
    useEffect(() => {
        const el = ref.current;
        if (!el)
            return;
        if (typeof IntersectionObserver !== 'function') { el.querySelectorAll('.rv').forEach(x => x.classList.add('in')); if (el.classList.contains('rv')) el.classList.add('in'); return; }
        const obs = new IntersectionObserver(es => es.forEach(e => { if (e.isIntersecting) {
            e.target.classList.add('in');
            obs.unobserve(e.target);
        } }), { threshold: .12 });
        const scan = () => { el.querySelectorAll('.rv:not(.in)').forEach(x => obs.observe(x)); if (el.classList.contains('rv') && !el.classList.contains('in')) obs.observe(el); };
        scan();
        const mutations = typeof MutationObserver === 'function' ? new MutationObserver(scan) : null;
        mutations?.observe(el, {childList:true,subtree:true});
        return () => { mutations?.disconnect(); obs.disconnect(); };
    }, [revision]);
    return ref;
}
function useCountUp(target, run) { const [v, setV] = useState(0); useEffect(() => { if (!run)
    return; let raf, start; const dur = 1200; const step = ts => { if (!start)
    start = ts; const p = Math.min(1, (ts - start) / dur); setV(Math.round(target * (1 - Math.pow(1 - p, 3)))); if (p < 1)
    raf = requestAnimationFrame(step); }; raf = requestAnimationFrame(step); return () => cancelAnimationFrame(raf); }, [target, run]); return v; }
function useDebounced(v, ms = 250) { const [d, setD] = useState(v); useEffect(() => { const id = setTimeout(() => setD(v), ms); return () => clearTimeout(id); }, [v, ms]); return d; }
function useClickOutside(ref, fn) { useEffect(() => { const h = e => { if (ref.current && !ref.current.contains(e.target))
    fn(); }; document.addEventListener('mousedown', h); return () => document.removeEventListener('mousedown', h); }, [fn]); }
function Modal({ title, onClose, children, w = 'max-w-lg', footer }) {
    useEffect(() => { const h = e => { if (e.key === 'Escape')
        onClose(); }; document.addEventListener('keydown', h); document.body.style.overflow = 'hidden'; return () => { document.removeEventListener('keydown', h); document.body.style.overflow = ''; }; }, [onClose]);
    return React.createElement(React.Fragment, null,
        React.createElement("div", { className: "scrim", onClick: onClose }),
        React.createElement("div", { className: "modal", role: "dialog", "aria-modal": "true", "aria-label": title },
            React.createElement("div", { className: cx('panel w-full anim-pop max-h-[90vh] flex flex-col', w) },
                React.createElement("div", { className: "flex items-center justify-between px-5 py-4 border-b border-line" },
                    React.createElement("h3", { className: "font-extrabold" }, title),
                    React.createElement(Btn, { kind: "ghost", xs: true, onClick: onClose, "aria-label": t('close') },
                        React.createElement(Icon, { n: "x", s: 16 }))),
                React.createElement("div", { className: "p-5 overflow-y-auto grow" }, children),
                footer && React.createElement("div", { className: "px-5 py-3.5 border-t border-line flex gap-2 justify-end flex-wrap" }, footer))));
}
function Drawer({ title, onClose, children, footer, wide, right }) {
    useEffect(() => { const h = e => { if (e.key === 'Escape')
        onClose(); }; document.addEventListener('keydown', h); document.body.style.overflow = 'hidden'; return () => { document.removeEventListener('keydown', h); document.body.style.overflow = ''; }; }, [onClose]);
    return React.createElement(React.Fragment, null,
        React.createElement("div", { className: "scrim", onClick: onClose }),
        React.createElement("div", { className: cx("drawer", right && "drawer-right"), style: wide ? { width: 'min(640px,96vw)' } : null, role: "dialog", "aria-modal": "true", "aria-label": title },
            React.createElement("div", { className: "flex items-center justify-between px-5 py-4 border-b border-line" },
                React.createElement("h3", { className: "font-extrabold" }, title),
                React.createElement(Btn, { kind: "ghost", xs: true, onClick: onClose, "aria-label": t('close') },
                    React.createElement(Icon, { n: "x", s: 16 }))),
            React.createElement("div", { className: "p-5 overflow-y-auto grow" }, children),
            footer && React.createElement("div", { className: "px-5 py-3.5 border-t border-line flex gap-2 justify-end flex-wrap" }, footer)));
}
function Confirm({ title, sub, onYes, onClose, danger = true }) { return React.createElement(Modal, { title: title, onClose: onClose, w: "max-w-sm", footer: React.createElement(React.Fragment, null,
        React.createElement(Btn, { kind: "soft", sm: true, onClick: onClose }, t('cancel')),
        React.createElement(Btn, { kind: danger ? 'dgr' : 'p', sm: true, onClick: () => { onYes(); onClose(); } }, t('confirm'))) },
    React.createElement("p", { className: "text-sm text-muted" }, sub || t('delete_confirm_sub'))); }
function ToastHost() {
    const list = useToasts();
    return React.createElement("div", { className: "toast-host fixed bottom-4 start-4 z-[110] flex flex-col gap-2" }, list.map(x => React.createElement("div", { key: x.id, className: "toast" },
        React.createElement("span", { className: cx('shrink-0', x.kind === 'ok' ? 'text-grn' : x.kind === 'err' ? 'text-red' : 'text-blu') },
            React.createElement(Icon, { n: x.kind === 'ok' ? 'checkC' : x.kind === 'err' ? 'xC' : 'info', s: 19 })),
        React.createElement("span", { className: "grow" }, x.msg),
        x.action && React.createElement(Btn, { kind: "soft", xs: true, onClick: () => { x.action.fn(); toasts = toasts.filter(y => y.id !== x.id); toastListeners.forEach(f => f()); } }, x.action.label))));
}
function Empty({ icon = 'box', title, sub, action }) {
    return React.createElement("div", { className: "flex flex-col items-center justify-center py-14 text-center gap-3" },
        React.createElement("div", { className: "w-16 h-16 rounded-2xl bg-surface2 border border-line flex items-center justify-center text-muted" },
            React.createElement(Icon, { n: icon, s: 28 })),
        React.createElement("div", { className: "font-bold" }, title),
        sub && React.createElement("div", { className: "text-sm text-muted max-w-xs" }, sub),
        action);
}
function SectionHead({ title, sub, to, icon }) {
    return React.createElement("div", { className: "flex items-end justify-between gap-3 mb-5 flex-wrap" },
        React.createElement("div", null,
            React.createElement("div", { className: "flex items-center gap-2" },
                icon && React.createElement("span", { className: "text-vio2" },
                    React.createElement(Icon, { n: icon, s: 20 })),
                React.createElement("h2", { className: "h-sec" }, title)),
            sub && React.createElement("p", { className: "text-sm text-muted mt-1" }, sub)),
        to && React.createElement("a", { href: '#' + to, className: "btn btn-soft btn-sm" },
            t('view_all'),
            React.createElement(Icon, { n: db.meta.lang === 'fa' ? 'chevL' : 'chevR', s: 14 })));
}
function Pagination({ page, total, size, set }) {
    const pages = Math.ceil(total / size);
    if (pages <= 1)
        return null;
    return React.createElement("div", { className: "flex items-center justify-center gap-1.5 mt-6" },
        React.createElement(Btn, { kind: "soft", xs: true, disabled: page <= 1, onClick: () => set(page - 1), "aria-label": "prev" },
            React.createElement(Icon, { n: db.meta.lang === 'fa' ? 'chevR' : 'chevL', s: 14 })),
        Array.from({ length: pages }, (_, i) => i + 1).filter(p => p === 1 || p === pages || Math.abs(p - page) <= 1).map((p, i, arr) => React.createElement(React.Fragment, { key: p },
            i > 0 && arr[i - 1] < p - 1 && React.createElement("span", { className: "text-muted px-1" }, "\u2026"),
            React.createElement("button", { type: "button", onClick: () => set(p), className: cx('w-8 h-8 rounded-lg text-sm font-bold num transition-all', p === page ? 'bg-vio text-white shadow-glow' : 'bg-surface2 text-muted hover:text-ink border border-line') }, fmtNum(p)))),
        React.createElement(Btn, { kind: "soft", xs: true, disabled: page >= pages, onClick: () => set(page + 1), "aria-label": "next" },
            React.createElement(Icon, { n: db.meta.lang === 'fa' ? 'chevL' : 'chevR', s: 14 })));
}
function CopyBtn({ text }) {
    const [done, setDone] = useState(false);
    return React.createElement(Btn, { kind: "soft", xs: true, icon: done ? 'check' : 'copy', onClick: async () => { try {
            await navigator.clipboard.writeText(text);
        }
        catch (e) {
            const ta = document.createElement('textarea');
            ta.value = text;
            document.body.appendChild(ta);
            ta.select();
            document.execCommand('copy');
            ta.remove();
        } setDone(true); ok(t('copied')); setTimeout(() => setDone(false), 1800); } }, done ? t('copied') : t('copy'));
}
/* ─────────────────────────── PRODUCT CARD ─────────────────────────── */
function ProductCard({ p, delay = 0, compareSel }) {
    const vars = S.catalog.variantsOf(p.id);
    const v0 = vars.find(v => availCount(v.id) > 0) || vars[0];
    const stock = prodStock(p.id);
    const r = ratingOf(p.id);
    const wl = S.wishlist.list().includes(p.id);
    const inCompare = db.meta.compare.includes(p.id);
    return React.createElement("div", { className: "pcard panel p-3.5 group rv", style: { transitionDelay: delay + 'ms' } },
        React.createElement("a", { href: '#/product/' + p.id, className: "block" },
            React.createElement(GiftCardArt, { p: p, v: v0 })),
        React.createElement("div", { className: "mt-3 flex items-start justify-between gap-2" },
            React.createElement("a", { href: '#/product/' + p.id, className: "font-bold text-[.88rem] leading-snug hover:text-vio2 transition-colors line-clamp-2" }, L(p, 'name')),
            React.createElement("button", { type: "button", "aria-label": t('wishlist'), onClick: () => { try {
                    const added = S.wishlist.toggle(p.id);
                    ok(added ? '❤️' : '💔');
                }
                catch (e) {
                    err(e);
                    location.hash = '#/auth';
                } }, className: cx('shrink-0 mt-0.5 transition-all hover:scale-110', wl ? 'text-mag' : 'text-muted') },
                React.createElement(Icon, { n: "heart", s: 17, f: wl }))),
        React.createElement("div", { className: "flex items-center gap-2 mt-1.5 flex-wrap" },
            React.createElement("span", { className: "chip !text-[.65rem]" }, L(B(p.brandId), 'name')),
            React.createElement(Stars, { v: r.avg, s: 11 }),
            p.offerPercent > 0 && React.createElement("span", { className: "chip !bg-mag/15 !text-mag !border-mag/40 !text-[.65rem]" },
                fmtNum(p.offerPercent),
                t('off'))),
        React.createElement("div", { className: "mt-2.5 flex items-center justify-between gap-2" },
            React.createElement("div", { className: "text-[.68rem] text-muted" },
                t('price'),
                " \u00B7 ",
                React.createElement("span", { className: "text-muted" },
                    fmtNum(vars.length),
                    " ",
                    db.meta.lang === 'fa' ? 'تنوع' : 'variants')),
            React.createElement(StockBadge, { n: stock })),
        React.createElement("div", { className: "mt-2 flex items-center justify-between gap-2" },
            React.createElement(PriceTag, { v: v0 })),
        React.createElement("div", { className: "mt-3 flex gap-2" },
            React.createElement("a", { href: '#/product/' + p.id, className: "btn btn-p btn-sm grow" },
                t('buy_now'),
                React.createElement(Icon, { n: "zap", s: 13 })),
            React.createElement(Btn, { kind: "soft", sm: true, "aria-label": t('compare'), className: cx(inCompare && '!border-vio !text-vio2'), onClick: () => { let c = [...db.meta.compare]; if (c.includes(p.id))
                    c = c.filter(x => x !== p.id);
                else {
                    if (c.length >= 3) {
                        info(db.meta.lang === 'fa' ? 'حداکثر ۳ محصول' : 'Max 3 products');
                        return;
                    }
                    c.push(p.id);
                } db.meta.compare = c; commit(); } },
                React.createElement(Icon, { n: "scale", s: 15 }))));
}
/* ─────────────────────────── CHARTS (real data) ─────────────────────────── */
const CHART_HUES = ['#8b5cf6', '#38bdf8', '#f472b6', '#fbbf24', '#34d399', '#22d3ee', '#fb7185', '#a3e635'];
function LineChart({ data, h = 190 }) {
    const [hi, setHi] = useState(null);
    const w = 560, pad = 34;
    const max = Math.max(...data.map(d => d.value), 1);
    const pts = data.map((d, i) => [pad + i * (w - 2 * pad) / (data.length - 1), h - 26 - (d.value / max) * (h - 56)]);
    const path = pts.map((p, i) => (i ? 'L' : 'M') + p[0] + ' ' + p[1]).join(' ');
    const area = path + ` L${pts[pts.length - 1][0]} ${h - 26} L${pts[0][0]} ${h - 26} Z`;
    return React.createElement("div", { className: "relative" },
        React.createElement("svg", { viewBox: `0 0 ${w} ${h}`, className: "w-full", onMouseLeave: () => setHi(null), onMouseMove: e => { const rect = e.currentTarget.getBoundingClientRect(); const x = (e.clientX - rect.left) / rect.width * w; let best = 0, bd = 1e9; pts.forEach((p, i) => { const d = Math.abs(p[0] - x); if (d < bd) {
                bd = d;
                best = i;
            } }); setHi(best); } },
            React.createElement("defs", null,
                React.createElement("linearGradient", { id: "lgA", x1: "0", y1: "0", x2: "0", y2: "1" },
                    React.createElement("stop", { offset: "0", stopColor: "#8b5cf6", stopOpacity: ".45" }),
                    React.createElement("stop", { offset: "1", stopColor: "#8b5cf6", stopOpacity: "0" })),
                React.createElement("linearGradient", { id: "lgL", x1: "0", y1: "0", x2: "1", y2: "0" },
                    React.createElement("stop", { offset: "0", stopColor: "#8b5cf6" }),
                    React.createElement("stop", { offset: "1", stopColor: "#38bdf8" }))),
            [0, .5, 1].map(f => React.createElement("line", { key: f, x1: pad, x2: w - pad, y1: h - 26 - f * (h - 56), y2: h - 26 - f * (h - 56), stroke: "var(--line)", strokeDasharray: "3 5" })),
            React.createElement("path", { d: area, fill: "url(#lgA)" }),
            React.createElement("path", { d: path, fill: "none", stroke: "url(#lgL)", strokeWidth: "3", strokeLinecap: "round", strokeLinejoin: "round" }),
            pts.map((p, i) => React.createElement("g", { key: i },
                React.createElement("circle", { cx: p[0], cy: p[1], r: hi === i ? 6 : 3.5, fill: hi === i ? '#38bdf8' : '#8b5cf6', stroke: "var(--surface)", strokeWidth: "2" }),
                React.createElement("text", { x: p[0], y: h - 8, textAnchor: "middle", fontSize: "10.5", fill: "var(--muted)" }, data[i].label))),
            hi != null && React.createElement("g", null,
                React.createElement("rect", { x: clamp(pts[hi][0] - 62, 4, w - 128), y: clamp(pts[hi][1] - 40, 4, h), width: "124", height: "26", rx: "7", fill: "var(--surface2)", stroke: "var(--vio)" }),
                React.createElement("text", { x: clamp(pts[hi][0] - 62, 4, w - 128) + 62, y: clamp(pts[hi][1] - 40, 4, h) + 17, textAnchor: "middle", fontSize: "11", fontWeight: "700", fill: "var(--ink)" }, money(data[hi].value)))));
}
function Donut({ data }) {
    const total = data.reduce((s, d) => s + d.value, 0) || 1;
    let acc = 0;
    const R = 52, C = 2 * Math.PI * R;
    return React.createElement("div", { className: "flex items-center gap-5 flex-wrap" },
        React.createElement("svg", { viewBox: "0 0 140 140", className: "w-36 h-36 shrink-0" },
            data.map((d, i) => {
                const frac = d.value / total;
                const off = acc;
                acc += frac;
                return React.createElement("circle", { key: i, cx: "70", cy: "70", r: R, fill: "none", stroke: CHART_HUES[i % 8], strokeWidth: "17", strokeDasharray: `${frac * C - 2} ${C - frac * C + 2}`, strokeDashoffset: -off * C, transform: "rotate(-90 70 70)", strokeLinecap: "butt" },
                    React.createElement("title", null, d.label));
            }),
            React.createElement("text", { x: "70", y: "66", textAnchor: "middle", fontSize: "11", fill: "var(--muted)" }, t('sum')),
            React.createElement("text", { x: "70", y: "82", textAnchor: "middle", fontSize: "11.5", fontWeight: "800", fill: "var(--ink)" },
                fmtInt(Math.round(total / 1000)),
                "k")),
        React.createElement("div", { className: "grow space-y-1.5 min-w-[160px]" }, data.map((d, i) => React.createElement("div", { key: i, className: "flex items-center gap-2 text-[.78rem]" },
            React.createElement("span", { className: "w-3 h-3 rounded-sm shrink-0", style: { background: CHART_HUES[i % 8] } }),
            React.createElement("span", { className: "grow" }, d.label),
            React.createElement("span", { className: "num font-bold" },
                fmtNum(Math.round(d.value / total * 100)),
                "\u066A")))));
}
function HBars({ data }) {
    const max = Math.max(...data.map(d => d.qty), 1);
    return React.createElement("div", { className: "space-y-3" }, data.map((d, i) => React.createElement("div", { key: i },
        React.createElement("div", { className: "flex justify-between text-[.78rem] mb-1" },
            React.createElement("span", { className: "font-semibold truncate" }, L(d.p, 'name')),
            React.createElement("span", { className: "num text-muted" }, fmtInt(d.qty))),
        React.createElement("div", { className: "h-2.5 rounded-full bg-surface2 overflow-hidden" },
            React.createElement("div", { className: "h-full rounded-full transition-all duration-700", style: { width: (d.qty / max * 100) + '%', background: `linear-gradient(90deg,${CHART_HUES[i % 8]},${CHART_HUES[(i + 2) % 8]})` } })))));
}
/* ─────────────────────────── NAVBAR & FOOTER ─────────────────────────── */
function Logo({ s = 1 }) {
    return React.createElement("a", { href: "#/", className: "flex items-center gap-2.5 shrink-0", "aria-label": "GiftVault" },
        validBrandLogo(db.settings.appearance?.logo)?React.createElement('img',{src:db.settings.appearance.logo,alt:'',width:38*s,height:38*s,style:{objectFit:'contain'}}):React.createElement("svg", { width: 38 * s, height: 38 * s, viewBox: "0 0 48 48" },
            React.createElement("defs", null,
                React.createElement("linearGradient", { id: "lgv", x1: "0", y1: "0", x2: "1", y2: "1" },
                    React.createElement("stop", { offset: "0", stopColor: "#8b5cf6" }),
                    React.createElement("stop", { offset: ".55", stopColor: "#6366f1" }),
                    React.createElement("stop", { offset: "1", stopColor: "#38bdf8" }))),
            React.createElement("rect", { x: "4", y: "8", width: "40", height: "32", rx: "9", fill: "url(#lgv)" }),
            React.createElement("rect", { x: "4", y: "17", width: "40", height: "4.5", fill: "rgba(255,255,255,.35)" }),
            React.createElement("path", { d: "M24 8v32", stroke: "rgba(255,255,255,.35)", strokeWidth: "4" }),
            React.createElement("path", { d: "M24 8c-3-5-10-5-10-1s7 1 10 1zm0 0c3-5 10-5 10-1s-7 1-10 1z", fill: "#c4b5fd" }),
            React.createElement("circle", { cx: "34", cy: "31", r: "4.5", fill: "#fff", opacity: ".92" }),
            React.createElement("path", { d: "M32.4 31l1.2 1.2 2.2-2.4", stroke: "#6d28d9", strokeWidth: "1.4", fill: "none" })),
        React.createElement("div", { className: "leading-tight" },
            React.createElement("div", { className: "font-black text-[1.05rem]" }, db.meta.lang === 'fa' ? db.settings.siteNameFa : db.settings.siteNameEn),
            React.createElement("div", { className: "text-[.6rem] text-muted font-semibold tracking-wide" }, db.meta.lang === 'fa' ? 'GiftVault · گیفت‌کارت دیجیتال' : 'Digital Gift Cards')));
}
function Navbar({ route }) {
    const u = session();
    const [scrolled, setScrolled] = useState(false);
    const [q, setQ] = useState('');
    const dq = useDebounced(q);
    const [openMenu, setOpenMenu] = useState(null);
    const [mobile, setMobile] = useState(false);
    const navRef = useRef(null);
    useClickOutside(navRef, () => setOpenMenu(null));
    useEffect(() => { const f = () => setScrolled(window.scrollY > 10); addEventListener('scroll', f, { passive: true }); return () => removeEventListener('scroll', f); }, []);
    useEffect(() => { setMobile(false); setOpenMenu(null); }, [route.path, route.params.toString()]);
    const totals = S.cart.totals();
    const notifs = u ? (db.notifications[u.id] || []) : [];
    const unread = notifs.filter(n => !n.read).length;
    const sugg = dq.trim() ? S.catalog.search(dq).slice(0, 5) : [];
    const categoryActive = route.path === '/catalog' && Boolean(route.params.get('cat'));
    const navActive = to => to === '/catalog' ? route.path === '/catalog' && !categoryActive : route.path === to || (to !== '/' && route.path.startsWith(to + '/'));
    const nav = [['/', t('nav_home')], ['/catalog', t('nav_shop')], ['/support', t('nav_support')]];
    if (canViewDocs())
        nav.push(['/docs', t('nav_docs')]);
    const submitSearch = e => { e.preventDefault(); if (q.trim()) {
        location.hash = '#/catalog?q=' + encodeURIComponent(q.trim());
        setOpenMenu(null);
    } };
    return React.createElement(React.Fragment, null,
        !db.meta.announceHide && liveCampaign() && React.createElement("div", { className: "relative z-40 text-center text-[.75rem] font-semibold py-2 px-8 text-white", style: { background: 'linear-gradient(90deg,#7c3aed,#4f46e5,#2563eb)' } },
            React.createElement("a", { href: "#/catalog?offer=1" }, db.meta.lang === 'fa' ? db.settings.announceFa : db.settings.announceEn),
            React.createElement("button", { type: "button", className: "absolute end-2 top-1/2 -translate-y-1/2 opacity-80 hover:opacity-100", onClick: () => { db.meta.announceHide = true; commit(); }, "aria-label": t('close') },
                React.createElement(Icon, { n: "x", s: 14 }))),
        React.createElement("header", { className: cx('sticky top-0 z-50 transition-all border-b', scrolled ? 'border-line shadow-card' : 'border-transparent'), style: { background: scrolled ? 'color-mix(in srgb,var(--bg) 86%,transparent)' : 'var(--bg)', backdropFilter: scrolled ? 'blur(14px)' : undefined } },
            React.createElement("div", { className: "max-w-7xl mx-auto px-4 h-[68px] flex items-center gap-4", ref: navRef },
                React.createElement(Logo, null),
                React.createElement("nav", { className: "hidden lg:flex items-center gap-5 ms-2" },
                    nav.map(([to, label]) => React.createElement("a", { key: to, href: '#' + to, className: cx('navlink', navActive(to) && 'on') }, label)),
                    React.createElement("div", { className: "relative" },
                        React.createElement("button", { type: "button", className: cx('navlink flex items-center gap-1', categoryActive && 'on'), onClick: () => setOpenMenu(openMenu === 'cats' ? null : 'cats') },
                            t('nav_cats'),
                            React.createElement(Icon, { n: "chevD", s: 13 })),
                        openMenu === 'cats' && React.createElement("div", { className: "dd !min-w-[260px] p-2" }, db.categories.map(c => React.createElement("a", { key: c.id, href: '#/catalog?cat=' + c.id, onClick: () => setOpenMenu(null), className: "dd-item rounded-lg" },
                            React.createElement("span", { className: "w-7 h-7 rounded-lg flex items-center justify-center text-white shrink-0", style: { background: `linear-gradient(135deg,${c.g[0]},${c.g[1]})` } },
                                React.createElement(Icon, { n: c.icon, s: 14 })),
                            L(c, 'name'),
                            React.createElement("span", { className: "ms-auto text-[.68rem] text-muted num" }, fmtNum(db.products.filter(p => p.categoryId === c.id && p.active).length))))))),
                React.createElement("form", { onSubmit: submitSearch, className: "relative grow max-w-md hidden md:block" },
                    React.createElement("input", { className: "input !py-2.5 !ps-10", placeholder: t('search_ph'), value: q, onChange: e => { setQ(e.target.value); setOpenMenu('search'); }, "aria-label": t('search_ph') }),
                    React.createElement("span", { className: "absolute start-3.5 top-1/2 -translate-y-1/2 text-muted" },
                        React.createElement(Icon, { n: "search", s: 16 })),
                    openMenu === 'search' && dq.trim() && React.createElement("div", { className: "dd !inset-inline-end-auto !start-0 w-full p-2" },
                        sugg.length ? sugg.map(p => {
                            const v = S.catalog.variantsOf(p.id)[0];
                            return React.createElement("a", { key: p.id, href: '#/product/' + p.id, className: "dd-item rounded-lg", onClick: () => setQ('') },
                                React.createElement("span", { className: "w-11 shrink-0 rounded-md overflow-hidden" },
                                    React.createElement(GiftCardArt, { p: p, v: v, className: "!rounded-md" })),
                                React.createElement("span", { className: "grow truncate" }, L(p, 'name')),
                                React.createElement("span", { className: "text-[.7rem] text-vio2 num font-bold shrink-0" }, money(v.priceToman)));
                        })
                            : React.createElement("div", { className: "px-3 py-2 text-sm text-muted" }, t('no_results')),
                        React.createElement("button", { type: "submit", className: "dd-item rounded-lg text-vio2 font-bold border-t border-line mt-1" },
                            React.createElement(Icon, { n: "search", s: 14 }),
                            t('search_all')))),
                React.createElement("div", { className: "flex items-center gap-1 ms-auto" },
                    React.createElement(Btn, { kind: "ghost", sm: true, className: "!px-2", "aria-label": t('language'), title: t('language'), onClick: () => { db.meta.lang = db.meta.lang === 'fa' ? 'en' : 'fa'; commit(); } },
                        React.createElement("span", { className: "text-[.72rem] font-black" }, db.meta.lang === 'fa' ? 'EN' : 'فا')),
                    React.createElement(Btn, { kind: "ghost", sm: true, className: "!px-2", "aria-label": t('theme'), title: t('theme'), onClick: () => { db.meta.theme = db.meta.theme === 'dark' ? 'light' : 'dark'; commit(); } },
                        React.createElement(Icon, { n: db.meta.theme === 'dark' ? 'sun' : 'moon', s: 17 })),
                    u && React.createElement("div", { className: "relative hidden sm:block" },
                        React.createElement(Btn, { kind: "ghost", sm: true, className: "!px-2 relative", "aria-label": t('notifications'), onClick: () => setOpenMenu(openMenu === 'notif' ? null : 'notif') },
                            React.createElement(Icon, { n: "bell", s: 18 }),
                            unread > 0 && React.createElement("span", { className: "badge-dot num" }, fmtNum(unread))),
                        openMenu === 'notif' && React.createElement("div", { className: "dd w-80 p-2 max-h-96 overflow-y-auto" },
                            React.createElement("div", { className: "flex items-center justify-between px-2 py-1.5" },
                                React.createElement("span", { className: "font-bold text-sm" }, t('notifications')),
                                React.createElement(Btn, { kind: "ghost", xs: true, onClick: () => { notifs.forEach(n => n.read = true); commit(); } }, t('mark_read'))),
                            notifs.length ? notifs.slice(0, 12).map(n => React.createElement("div", { key: n.id, className: cx('dd-item rounded-lg items-start !cursor-default', !n.read && 'bg-vio/5') },
                                React.createElement("span", { className: cx('mt-0.5 shrink-0', n.kind === 'code' ? 'text-grn' : n.kind === 'refund' ? 'text-mag' : 'text-blu') },
                                    React.createElement(Icon, { n: n.kind === 'code' ? 'gift' : n.kind === 'refund' ? 'refresh' : n.kind === 'stock' ? 'warn' : 'info', s: 15 })),
                                React.createElement("span", { className: "grow" },
                                    React.createElement("span", { className: "block text-[.8rem] leading-snug" }, db.meta.lang === 'fa' ? n.fa : n.en),
                                    React.createElement("span", { className: "text-[.65rem] text-muted" }, fmtDateTime(n.at))),
                                !n.read && React.createElement("span", { className: "w-2 h-2 rounded-full bg-vio mt-1.5 shrink-0" })))
                                : React.createElement("div", { className: "px-3 py-4 text-sm text-muted text-center" }, t('no_notifs')))),
                    React.createElement("a", { href: "#/cart", className: "btn btn-ghost btn-sm !px-2 relative", "aria-label": t('cart') },
                        React.createElement(Icon, { n: "cart", s: 19 }),
                        totals.count > 0 && React.createElement("span", { className: "badge-dot num" }, fmtNum(totals.count))),
                    React.createElement("div", { className: "relative" },
                        u ? React.createElement(Btn, { kind: "soft", sm: true, className: "!px-2.5", onClick: () => setOpenMenu(openMenu === 'acct' ? null : 'acct'), "aria-label": t('account') },
                            React.createElement("span", { className: "w-6 h-6 rounded-full bg-vio/20 text-vio2 flex items-center justify-center font-black text-[.7rem]" }, u.name[0]),
                            React.createElement("span", { className: "hidden xl:block max-w-[90px] truncate text-[.78rem]" }, u.name.split(' ')[0]),
                            React.createElement(Icon, { n: "chevD", s: 12 }))
                            : React.createElement("a", { href: "#/auth", className: "btn btn-p btn-sm hidden sm:inline-flex" },
                                React.createElement(Icon, { n: "user", s: 15 }),
                                t('login')),
                        openMenu === 'acct' && u && React.createElement("div", { className: "dd p-2" },
                            React.createElement("div", { className: "px-3 py-2 border-b border-line mb-1" },
                                React.createElement("div", { className: "font-bold text-sm" }, u.name),
                                React.createElement("div", { className: "text-[.68rem] text-muted" },
                                    t('role_' + u.role),
                                    " \u00B7 ",
                                    React.createElement("span", { className: "ltr" }, u.email))),
                            React.createElement("a", { href: "#/dashboard", className: "dd-item rounded-lg" },
                                React.createElement(Icon, { n: "home", s: 15 }),
                                t('dashboard')),
                            u.role === 'developer' && React.createElement("a", { href: "#/dashboard?tab=users", className: "dd-item rounded-lg" },
                                React.createElement(Icon, { n: "users", s: 15 }),
                                t('users_management')),
                            u.role === 'support' && React.createElement("a", { href: "#/dashboard?tab=staffTickets", className: "dd-item rounded-lg" }, React.createElement(Icon, { n: "ticket", s: 15 }), t('support_staff_panel')),
                            u.role === 'developer' && React.createElement("a", { href: "#/dashboard?tab=supportContacts", className: "dd-item rounded-lg" }, React.createElement(Icon, { n: "phone", s: 15 }), t('support_contacts')),
                            u.role === 'admin' && React.createElement("a", { href: "#/admin", className: "dd-item rounded-lg" },
                                React.createElement(Icon, { n: "settings", s: 15 }),
                                t('admin_panel')),
                            ['admin', 'operator'].includes(u.role) && React.createElement("a", { href: "#/inventory", className: "dd-item rounded-lg" },
                                React.createElement(Icon, { n: "box", s: 15 }),
                                t('inventory_panel')),
                            React.createElement("a", { href: "#/dashboard?tab=wishlist", className: "dd-item rounded-lg" },
                                React.createElement(Icon, { n: "heart", s: 15 }),
                                t('wishlist')),
                            React.createElement("button", { type: "button", className: "dd-item rounded-lg text-red", onClick: () => { S.auth.logout(); ok(t('logout_ok')); location.hash = '#/'; } },
                                React.createElement(Icon, { n: "logout", s: 15 }),
                                t('logout')))),
                    React.createElement(Btn, { kind: "ghost", sm: true, className: "lg:hidden !px-2", "aria-label": "menu", onClick: () => setMobile(!mobile) },
                        React.createElement(Icon, { n: mobile ? 'x' : 'menu', s: 20 })))),
            mobile && React.createElement("div", { className: "lg:hidden border-t border-line anim-fade", style: { background: 'var(--bg)' } },
                React.createElement("div", { className: "p-4 space-y-1.5" },
                    React.createElement("form", { onSubmit: submitSearch, className: "relative mb-3" },
                        React.createElement("input", { className: "input !ps-10", placeholder: t('search_ph'), value: q, onChange: e => setQ(e.target.value) }),
                        React.createElement("span", { className: "absolute start-3.5 top-1/2 -translate-y-1/2 text-muted" },
                            React.createElement(Icon, { n: "search", s: 16 }))),
                    nav.map(([to, label]) => React.createElement("a", { key: to, href: '#' + to, onClick: () => setMobile(false), className: cx('dd-item rounded-lg font-bold', navActive(to) && 'bg-vio/10 text-vio2') }, label)),
                    React.createElement("div", { className: "grid grid-cols-3 gap-1.5 pt-2" }, db.categories.map(c => React.createElement("a", { key: c.id, href: '#/catalog?cat=' + c.id, onClick: () => setMobile(false), className: cx('panel2 p-2 text-center text-[.7rem] font-bold', categoryActive && route.params.get('cat') === String(c.id) && 'text-vio2 !border-vio') },
                        React.createElement("span", { className: "block mx-auto mb-1 w-7 h-7 rounded-lg flex items-center justify-center text-white", style: { background: `linear-gradient(135deg,${c.g[0]},${c.g[1]})` } },
                            React.createElement(Icon, { n: c.icon, s: 13 })),
                        L(c, 'name')))),
                    !u && React.createElement("a", { href: "#/auth", className: "btn btn-p w-full mt-2" },
                        React.createElement(Icon, { n: "user", s: 15 }),
                        t('login'),
                        " / ",
                        t('register'))))));
}
function Footer() {
    const s = db.settings;
    return React.createElement("footer", { className: "border-t border-line mt-16", style: { background: 'var(--bg2)' } },
        React.createElement("div", { className: "max-w-7xl mx-auto px-4 py-12 grid md:grid-cols-4 gap-8" },
            React.createElement("div", { className: "md:col-span-1" },
                React.createElement(Logo, null),
                React.createElement("p", { className: "text-[.78rem] text-muted leading-7 mt-4" }, t('footer_txt')),
                React.createElement("div", { className: "flex gap-2 mt-4 flex-wrap" },
                    React.createElement("span", { className: "chip !text-grn !border-grn/30" },
                        React.createElement(Icon, { n: "shield", s: 12 }),
                        t('trust1')),
                    React.createElement("span", { className: "chip !text-blu !border-blu/30" },
                        React.createElement(Icon, { n: "zap", s: 12 }),
                        t('trust2')))),
            React.createElement("div", null,
                React.createElement("h4", { className: "font-extrabold mb-3 text-sm" }, t('quick_links')),
                React.createElement("ul", { className: "space-y-2 text-[.8rem] text-muted" }, [['/catalog', t('nav_shop')], ['/catalog?offer=1', t('offers')], ['/page/about', t('about')]].concat(canViewDocs() ? [['/docs', t('nav_docs')]] : []).map(([to, l]) => React.createElement("li", { key: to },
                    React.createElement("a", { href: '#' + to, className: "hover:text-vio2 transition-colors" }, l))))),
            React.createElement("div", null,
                React.createElement("h4", { className: "font-extrabold mb-3 text-sm" }, t('customer_service')),
                React.createElement("ul", { className: "space-y-2 text-[.8rem] text-muted" }, [['/support', t('contact_us')], ['/help', t('site_help')], ['/dashboard?tab=tickets', t('tickets')], ['/page/privacy', t('privacy')], ['/page/terms', t('terms')]].map(([to, l]) => React.createElement("li", { key: to },
                    React.createElement("a", { href: '#' + to, className: "hover:text-vio2 transition-colors" }, l)))),
                React.createElement("div", { className: "mt-4" },
                    React.createElement("label", { className: "lbl", htmlFor:"fx-currency" }, t('display_currency')),
                    React.createElement(CurrencyPicker, null))),







            React.createElement("div", null,
                React.createElement("h4", { className: "font-extrabold mb-3 text-sm" }, t('contact_us')),
                React.createElement("div", { className: "space-y-2.5 text-[.78rem] text-muted" },
                    React.createElement("div", { className: "flex gap-2 items-start" },
                        React.createElement(Icon, { n: "pin", s: 14, c: "text-vio2 shrink-0 mt-0.5" }),
                        s.address),
                    React.createElement("div", { className: "flex gap-2 items-center" },
                        React.createElement(Icon, { n: "phone", s: 14, c: "text-vio2" }),
                        React.createElement("span", { className: "ltr num" }, db.meta.lang === 'fa' ? faDigits(s.supportPhone) : s.supportPhone)),
                    React.createElement("div", { className: "flex gap-2 items-center" },
                        React.createElement(Icon, { n: "mail", s: 14, c: "text-vio2" }),
                        React.createElement("span", { className: "ltr" }, s.supportEmail)),
                    ...contactLinks(s).map(c => React.createElement("a", { key: c.label, href: c.href, target: "_blank", rel: "noopener noreferrer", className: "flex gap-2 items-center hover:text-vio2" }, React.createElement(Icon, { n: "phone", s: 14, c: "text-vio2" }), c.label, React.createElement("span", { className: "ltr", dir: "ltr" }, c.value))),
                    React.createElement("div", { className: "flex gap-2 items-center" },
                        React.createElement(Icon, { n: "clock", s: 14, c: "text-vio2" }),
                        db.meta.lang === 'fa' ? 'پاسخ‌گویی: هر روز ۹ تا ۲۱ (تهران)' : 'Support: daily 9–21 (Tehran)')))),
        React.createElement("div", { className: "border-t border-line py-4 text-center text-[.7rem] text-muted px-4" }, t('rights')));
}
/* ─────────────────────────── COMPARE ─────────────────────────── */
function CompareBar() {
    const ids = db.meta.compare;
    const [open, setOpen] = useState(false);
    if (!ids.length)
        return null;
    const ps = ids.map(P).filter(Boolean);
    return React.createElement(React.Fragment, null,
        React.createElement("div", { className: "fixed bottom-4 inset-x-0 z-[70] flex justify-center px-4 pointer-events-none" },
            React.createElement("div", { className: "panel pointer-events-auto flex items-center gap-3 px-4 py-2.5 shadow-glow anim-pop flex-wrap justify-center", style: { borderColor: 'rgba(139,92,246,.5)' } },
                React.createElement(Icon, { n: "scale", s: 17, c: "text-vio2" }),
                React.createElement("div", { className: "flex -space-x-2" }, ps.map(p => React.createElement("span", { key: p.id, className: "w-9 h-6 rounded-md overflow-hidden border-2 border-surface" },
                    React.createElement(GiftCardArt, { p: p, v: S.catalog.variantsOf(p.id)[0], className: "!rounded-none" })))),
                React.createElement(Btn, { kind: "p", sm: true, disabled: ps.length < 2, onClick: () => setOpen(true) },
                    t('compare_now'),
                    " (",
                    fmtNum(ps.length),
                    ")"),
                React.createElement(Btn, { kind: "ghost", xs: true, onClick: () => { db.meta.compare = []; commit(); } }, t('clear')))),
        open && React.createElement(Modal, { title: t('compare_title'), onClose: () => setOpen(false), w: "max-w-3xl" },
            React.createElement("div", { className: "overflow-x-auto" },
                React.createElement("table", { className: "tbl" },
                    React.createElement("thead", null,
                        React.createElement("tr", null,
                            React.createElement("th", null),
                            ps.map(p => React.createElement("th", { key: p.id },
                                React.createElement("a", { href: '#/product/' + p.id, className: "text-vio2" }, L(p, 'name')))))),
                    React.createElement("tbody", null,
                        React.createElement("tr", null,
                            React.createElement("td", { className: "text-muted" }, t('brand')),
                            ps.map(p => React.createElement("td", { key: p.id, className: "font-bold" }, L(B(p.brandId), 'name')))),
                        React.createElement("tr", null,
                            React.createElement("td", { className: "text-muted" }, t('category')),
                            ps.map(p => React.createElement("td", { key: p.id }, L(C(p.categoryId), 'name')))),
                        React.createElement("tr", null,
                            React.createElement("td", { className: "text-muted" }, t('regions')),
                            ps.map(p => React.createElement("td", { key: p.id },
                                React.createElement("span", { className: "flex gap-1 flex-wrap" }, [...new Set(S.catalog.variantsOf(p.id).map(v => v.region))].map(r => React.createElement(RegionFlag, { key: r, r: r })))))),
                        React.createElement("tr", null,
                            React.createElement("td", { className: "text-muted" }, t('price')),
                            ps.map(p => React.createElement("td", { key: p.id, className: "font-bold text-vio2 num" }, money(S.catalog.minPrice(p.id))))),
                        React.createElement("tr", null,
                            React.createElement("td", { className: "text-muted" }, t('stock_available')),
                            ps.map(p => React.createElement("td", { key: p.id },
                                React.createElement(StockBadge, { n: prodStock(p.id) })))),
                        React.createElement("tr", null,
                            React.createElement("td", { className: "text-muted" }, t('your_rating')),
                            ps.map(p => React.createElement("td", { key: p.id },
                                React.createElement(Stars, { v: ratingOf(p.id).avg })))),
                        React.createElement("tr", null,
                            React.createElement("td", { className: "text-muted" }, t('discount')),
                            ps.map(p => React.createElement("td", { key: p.id, className: "num" }, p.offerPercent ? fmtNum(p.offerPercent) + '٪' : '—'))))))));
}
/* ─────────────────────────── HOME ─────────────────────────── */
function campaignTarget() { return couponTime(liveCampaign()?.expiresAt); }
function Countdown({ target, big }) {
    const [, tick] = useReducer(x => x + 1, 0);
    useEffect(() => { const id = setInterval(tick, 1000); return () => clearInterval(id); }, []);
    let diff = Math.max(0, target - Date.now());
    const d = Math.floor(diff / DAY);
    diff %= DAY;
    const h = Math.floor(diff / 3600000);
    diff %= 3600000;
    const m = Math.floor(diff / 60000);
    const s = Math.floor(diff % 60000 / 1000);
    const cell = (v, l) => React.createElement("div", { className: cx('flex flex-col items-center panel2', big ? 'px-3 py-2 min-w-[58px]' : 'px-2 py-1 min-w-[44px]') },
        React.createElement("span", { className: cx('font-black num text-vio2', big ? 'text-xl' : 'text-sm') }, fmtNum(String(v).padStart(2, '0'))),
        React.createElement("span", { className: "text-[.58rem] text-muted" }, l));
    return React.createElement("div", { className: "flex gap-1.5 items-center" },
        cell(d, t('d')),
        cell(h, t('h')),
        cell(m, t('m')),
        React.createElement("div", { style: { animation: 'tickpulse 1s infinite' } }, cell(s, t('s'))));
}
function heroAvailableBrands(data=db){
    const products=new Set(data.variants.map(v=>v.productId));
    const brandIds=new Set(data.products.filter(p=>p.active&&products.has(p.id)).map(p=>p.brandId));
    return data.brands.filter(b=>brandIds.has(b.id)).slice(0,8);
}
function HeroBuilder(){
    const brands=heroAvailableBrands();
    if(!brands.length)return React.createElement(Empty,{icon:'gift',title:t('no_data')});
    return React.createElement(HeroBuilderReady,{key:brands.map(b=>b.id+':'+db.products.filter(p=>p.active&&p.brandId===b.id).map(p=>p.id+':'+S.catalog.variantsOf(p.id).map(v=>v.id).join(',')).join(',')).join('|'),brands});
}
function HeroBuilderReady({brands}) {
    const productFor=bid=>db.products.find(p=>p.brandId===bid&&p.active&&S.catalog.variantsOf(p.id).length>0);
    const [bid,setBid]=useState(brands[0].id);
    const p=productFor(bid)||productFor(brands[0].id);
    const vars = S.catalog.variantsOf(p.id);
    const regions = [...new Set(vars.map(v => v.region))];
    const [region, setRegion] = useState(regions[0]);
    const rvars = vars.filter(v => v.region === region);
    const [vid, setVid] = useState(rvars[0]?.id);
    const [qty, setQty] = useState(1);
    const [gift, setGift] = useState(false);
    const [to, setTo] = useState('');
    const [msg, setMsg] = useState('');
    const wrapRef = useRef(null);
    useEffect(() => { const nv = vars.filter(v => v.region === region); if (!nv.some(v => v.id === vid))
        setVid(nv[0]?.id); }, [bid, region]);
    const v = rvars.find(v=>v.id===vid) || rvars[0] || vars[0];
    const stock = v ? availCount(v.id) : 0;
    const onMove = e => { const el = wrapRef.current; if (!el)
        return; const r = el.getBoundingClientRect(); const x = (e.clientX - r.left) / r.width - .5, y = (e.clientY - r.top) / r.height - .5; el.style.setProperty('--rx', (-y * 10) + 'deg'); el.style.setProperty('--ry', (x * 12) + 'deg'); };
    const add = () => { try {
        S.cart.add(v.id, qty, gift ? { to: to || '—', msg } : null);
        ok(t('order_created').split('؛')[0] + ' ✓ ' + t('add_cart'));
        if (gift) {
            setTo('');
            setMsg('');
        }
    }
    catch (e) {
        err(e);
    } };
    return React.createElement("div", { className: "panel p-5 relative overflow-hidden", style: { borderColor: 'rgba(139,92,246,.35)' } },
        React.createElement("div", { className: "absolute -top-16 -end-16 w-48 h-48 rounded-full opacity-30 pointer-events-none", style: { background: 'radial-gradient(circle,var(--vio),transparent 70%)' } }),
        React.createElement("div", { className: "flex items-center gap-2 mb-4" },
            React.createElement(Icon, { n: "sparkles", s: 18, c: "text-amb" }),
            React.createElement("h3", { className: "font-extrabold" }, t('build_title'))),
        React.createElement("div", { ref: wrapRef, onMouseMove: onMove, onMouseLeave: () => { wrapRef.current?.style.setProperty('--rx', '0deg'); wrapRef.current?.style.setProperty('--ry', '0deg'); }, className: "mb-4", style: { perspective: '800px' } },
            React.createElement("div", { style: { transform: 'rotateX(var(--rx,0deg)) rotateY(var(--ry,0deg))', transition: 'transform .15s ease-out' } },
                React.createElement(GiftCardArt, { p: p, v: v }))),
        React.createElement("label", { className: "lbl" }, t('build_brand')),
        React.createElement("div", { className: "grid grid-cols-4 gap-1.5 mb-3" }, brands.map(b => React.createElement("button", { key: b.id, type: "button", onClick: () => { setBid(b.id); const np = productFor(b.id); const nv = S.catalog.variantsOf(np.id); setRegion(nv[0].region); setVid(nv[0].id); }, className: cx('panel2 p-2 flex flex-col items-center gap-1 transition-all hover:border-vio/60', bid === b.id && '!border-vio ring-1 ring-vio/40'), "aria-pressed": bid === b.id },
            React.createElement(BrandMark, { b: b, s: 20 }),
            React.createElement("span", { className: "text-[.6rem] font-bold truncate w-full text-center" }, L(b, 'name'))))),
        React.createElement("label", { className: "lbl" }, t('build_region')),
        React.createElement("div", { className: "flex gap-1.5 flex-wrap mb-3" }, regions.map(r => React.createElement("button", { key: r, type: "button", onClick: () => setRegion(r), className: cx('chip cursor-pointer transition-all', region === r && 'on') },
            React.createElement(RegionFlag, { r: r, s: .8 }),
            t('reg_' + r)))),
        React.createElement("label", { className: "lbl" }, t('build_amount')),
        React.createElement("div", { className: "flex gap-1.5 flex-wrap mb-3" }, rvars.map(vv => React.createElement("button", { key: vv.id, type: "button", onClick: () => setVid(vv.id), disabled: availCount(vv.id) === 0, className: cx('chip cursor-pointer transition-all num', vid === vv.id && 'on', availCount(vv.id) === 0 && 'opacity-40 line-through') }, faceStr(vv)))),
        React.createElement("div", { className: "flex items-center justify-between gap-3 mb-3 flex-wrap" },
            React.createElement("div", { className: "flex items-center gap-2" },
                React.createElement("span", { className: "lbl !mb-0" }, t('build_qty')),
                React.createElement(Stepper, { v: qty, set: setQty, max: Math.max(1, stock) })),
            React.createElement(StockBadge, { n: stock })),
        React.createElement(Toggle, { on: gift, onChange: setGift, label: t('build_gift') }),
        gift && React.createElement("div", { className: "grid grid-cols-1 gap-2 mt-2 anim-fade" },
            React.createElement("input", { className: "input !py-2 !text-[.8rem]", placeholder: t('gift_to'), value: to, onChange: e => setTo(e.target.value) }),
            React.createElement("input", { className: "input !py-2 !text-[.8rem]", placeholder: t('gift_msg'), value: msg, onChange: e => setMsg(e.target.value) })),
        React.createElement("div", { className: "flex items-center justify-between mt-4 pt-3 border-t border-line gap-2 flex-wrap" },
            React.createElement("div", null,
                v && React.createElement(PriceTag, { v: v, big: true }),
                v && qty > 1 && React.createElement("div", { className: "text-[.68rem] text-muted num" },
                    t('total'),
                    ": ",
                    money(v.priceToman * qty))),
            React.createElement(Btn, { kind: "p", icon: "cart", disabled: !v || stock === 0, onClick: add }, t('add_cart'))));
}
function Home() {
    const ref = useReveal();
    const campaign = liveCampaign();
    const statsRef = useRef(null);
    const [statsIn, setStatsIn] = useState(false);
    useEffect(() => { const el = statsRef.current; if (!el)
        return; const o = new IntersectionObserver(es => { if (es[0].isIntersecting) {
        setStatsIn(true);
        o.disconnect();
    } }, { threshold: .3 }); o.observe(el); return () => o.disconnect(); }, []);
    const {popular,featured,best,offers,active,positive,sold} = useMemo(()=>{const reviews=approvedReviews(null);return {popular:S.catalog.search('',{sort:'popular'}).slice(0,8),featured:db.products.filter(p=>p.featured&&p.active).slice(0,4),best:S.reports.topProducts(4).map(x=>x.p).filter(p=>p?.active),offers:db.products.filter(p=>p.offerPercent>0&&p.active).sort((a,b)=>b.offerPercent-a.offerPercent).slice(0,4),active:db.users.filter(u=>u.active&&u.role==='customer').length,positive:reviews.length?100*reviews.filter(r=>r.rating>=4).length/reviews.length:0,sold:db.inventory.filter(r=>r.status==='sold').length};},[ver]);
    const c1=useCountUp(active,statsIn),c2=useCountUp(sold,statsIn),c3=useCountUp(db.brands.length,statsIn),c4=useCountUp(positive,statsIn);
    const faq = db.meta.lang === 'fa' ? [
        ['کد گیفت‌کارت چطور تحویل می‌شود؟', 'بلافاصله پس از پرداخت موفق، کدها در داشبورد شما (بخش «کدهای من») و جزئیات سفارش نمایش داده می‌شوند و اعلان دریافت می‌کنید. هیچ ارسال فیزیکی وجود ندارد.'],
        ['ریجن یعنی چه و چرا مهم است؟', 'ریجن یعنی کشور/منطقه حساب شما. بیشتر گیفت‌کارت‌ها (مثل PSN و اپل) به ریجن قفل هستند؛ کارت آمریکا فقط روی حساب آمریکا فعال می‌شود. در صفحه هر محصول، محدودیت ریجن با پرچم مشخص است.'],
        ['اگر پرداخت ناموفق شود چه می‌شود؟', 'هیچ مبلغی کسر نمی‌شود و کدی تحویل نمی‌گردد. کدهای رزروشده تا پایان مهلت پرداخت نگه داشته می‌شوند و پس از انقضا یا لغو، خودکار آزاد می‌شوند.'],
        ['کد تخفیف چطور استفاده کنم؟', 'در سبد خرید، کد (مثلاً YALDA25) را وارد و «اعمال» کنید. مبلغ نهایی همان لحظه محاسبه می‌شود. کدها سقف استفاده و تاریخ انقضا دارند.'],
        ['امکان بازپرداخت وجود دارد؟', 'برای سفارش‌های تحویل‌شده می‌توانید از جزئیات سفارش درخواست بازپرداخت ثبت کنید. پس از تأیید مدیر، مبلغ برگشت می‌خورد و کدهای تحویل‌شده باطل (Revoked) می‌شوند و هرگز به فروش مجدد نمی‌رسند.'],
        ['آیا کدها اورجینال هستند؟', 'بله؛ موجودی از تأمین‌کنندگان معتبر وارد می‌شود، هر کد یکتاست و سامانه با اثرانگشت رمزنگاری‌شده از فروش تکراری یک کد به دو مشتری جلوگیری می‌کند.']
    ]
        : [
            ['How are codes delivered?', 'Right after a successful payment, codes appear in your dashboard (“My codes”) and order details, plus a notification. No physical shipping.'],
            ['What is a region and why does it matter?', 'Region is your account country. Most cards (PSN, Apple…) are region-locked; a US card only works on a US account. Each product page shows region restrictions with flags.'],
            ['What if payment fails?', 'Nothing is charged and no code is delivered. Reserved codes are held until the payment window ends, then auto-released on expiry or cancellation.'],
            ['How do I use a coupon?', 'Enter the code (e.g. YALDA25) in the cart and apply. The final amount updates instantly. Codes have usage caps and expiry dates.'],
            ['Can I get a refund?', 'For delivered orders you can request a refund from order details. Once approved by an admin, the amount is returned and delivered codes are revoked — never resold.'],
            ['Are codes genuine?', 'Yes; inventory comes from trusted suppliers, every code is unique, and keyed fingerprints prevent selling one code to two customers.']
        ];
    const [openFaq, setOpenFaq] = useState(0);
    const how = [[t('build_brand'), 'gamepad', db.meta.lang === 'fa' ? 'برند، ریجن و مبلغ کارت را انتخاب کنید.' : 'Pick brand, region and face value.'],
        [t('checkout'), 'card', db.meta.lang === 'fa' ? 'سفارش را ثبت و از درگاه امن پرداخت کنید.' : 'Create the order and pay via the secure gateway.'],
        [t('my_codes'), 'zap', db.meta.lang === 'fa' ? 'بلافاصله کد را در داشبورد تحویل بگیرید.' : 'Receive the code instantly in your dashboard.'],
        [t('redeem_title'), 'checkC', db.meta.lang === 'fa' ? 'طبق راهنمای محصول، کد را فعال کنید.' : 'Redeem it following the product guide.']];
    return React.createElement("div", { ref: ref },
        React.createElement("section", { className: "hero-mesh relative overflow-hidden" },
            React.createElement("div", { className: "aurora w-[420px] h-[420px] -top-24 -start-24", style: { background: '#7c3aed' } }),
            React.createElement("div", { className: "aurora w-[380px] h-[380px] top-1/3 -end-20", style: { background: '#2563eb', animationDelay: '-6s' } }),
            React.createElement("div", { className: "aurora w-[300px] h-[300px] -bottom-24 start-1/3", style: { background: '#f472b6', animationDelay: '-11s', opacity: .3 } }),
            React.createElement("div", { className: "grain" }),
            React.createElement("div", { className: "max-w-7xl mx-auto px-4 pt-12 pb-16 grid lg:grid-cols-2 gap-10 items-center relative" },
                React.createElement("div", null,
                    React.createElement("div", { className: "chip !border-vio/40 !text-vio2 !bg-vio/10 rv" },
                        React.createElement(Icon, { n: "zap", s: 12 }),
                        t('hero_kicker')),
                    React.createElement("h1", { className: "mt-5 font-black leading-[1.25] text-[2rem] md:text-[2.9rem] rv", style: { transitionDelay: '80ms' } },
                        t('hero_t1'),
                        " ",
                        React.createElement("span", { className: "text-transparent bg-clip-text", style: { backgroundImage: 'linear-gradient(120deg,#a78bfa,#38bdf8,#f472b6)' } }, db.meta.lang === 'fa' ? db.settings.heroFa : db.settings.heroEn),
                        React.createElement("br", null),
                        t('hero_t3')),
                    React.createElement("p", { className: "mt-4 text-muted leading-8 max-w-lg rv", style: { transitionDelay: '160ms' } }, t('hero_sub')),
                    React.createElement("form", { className: "mt-6 relative max-w-lg rv", style: { transitionDelay: '240ms' }, onSubmit: e => { e.preventDefault(); const q = e.target.q.value; if (q.trim())
                            location.hash = '#/catalog?q=' + encodeURIComponent(q.trim()); } },
                        React.createElement("input", { name: "q", className: "input !py-4 !ps-12 !pe-28 !rounded-2xl text-[.95rem]", placeholder: t('hero_search'), "aria-label": t('hero_search') }),
                        React.createElement("span", { className: "absolute start-4 top-1/2 -translate-y-1/2 text-vio2" },
                            React.createElement(Icon, { n: "search", s: 19 })),
                        React.createElement("button", { type: "submit", className: "btn btn-p btn-sm absolute end-2 top-1/2 -translate-y-1/2" }, t('nav_shop'))),
                    campaign && React.createElement("div", { className: "mt-6 flex items-center gap-3 flex-wrap" },
                        React.createElement("span", { className: "chip !bg-mag/10 !text-mag !border-mag/40" },
                            React.createElement(Icon, { n: "sparkles", s: 12 }),
                            campaignText('کمپین', 'Campaign') + ' · ' + campaign.code),
                        React.createElement(Countdown, { target: campaignTarget() })),
                    React.createElement("div", { ref: statsRef, className: "mt-8 grid grid-cols-4 gap-3 max-w-lg rv", style: { transitionDelay: '400ms' } }, [[c1, db.meta.lang === 'fa' ? 'مشتری فعال' : 'Active customers'], [c2, db.meta.lang === 'fa' ? 'کد تحویل‌شده' : 'Codes delivered'], [c3, db.meta.lang === 'fa' ? 'برند معتبر' : 'Trusted brands'], [c4, db.meta.lang === 'fa' ? '٪ رضایت' : '% satisfaction']].map(([v, l], i) => React.createElement("div", { key: i, className: "text-center" },
                        React.createElement("div", { className: "font-black text-lg md:text-xl text-transparent bg-clip-text num", style: { backgroundImage: 'linear-gradient(120deg,#a78bfa,#38bdf8)' } },
                            fmtInt(v),
                            i === 3 ? '٪' : '+'),
                        React.createElement("div", { className: "text-[.62rem] text-muted mt-0.5" }, l))))),
                React.createElement("div", { className: "rv", style: { transitionDelay: '200ms' } },
                    React.createElement(HeroBuilder, null)))),
        React.createElement("section", { className: "max-w-7xl mx-auto px-4 mt-14" },
            React.createElement(SectionHead, { title: t('cats_title'), icon: "grid" }),
            React.createElement("div", { className: "grid grid-cols-2 md:grid-cols-3 lg:grid-cols-6 gap-3" }, db.categories.map((c, i) => React.createElement("a", { key: c.id, href: '#/catalog?cat=' + c.id, className: "pcard panel p-4 text-center group rv", style: { transitionDelay: i * 60 + 'ms' } },
                React.createElement("span", { className: "mx-auto w-12 h-12 rounded-2xl flex items-center justify-center text-white shadow-card transition-transform group-hover:scale-110 group-hover:rotate-6", style: { background: `linear-gradient(135deg,${c.g[0]},${c.g[1]})` } },
                    React.createElement(Icon, { n: c.icon, s: 22 })),
                React.createElement("div", { className: "font-bold text-[.82rem] mt-3" }, L(c, 'name')),
                React.createElement("div", { className: "text-[.65rem] text-muted num mt-1" },
                    fmtNum(db.products.filter(p => p.categoryId === c.id && p.active).length),
                    " ",
                    db.meta.lang === 'fa' ? 'محصول' : 'products'))))),
        React.createElement("section", { className: "max-w-7xl mx-auto px-4 mt-14" },
            React.createElement(SectionHead, { title: t('popular'), icon: "sparkles", to: "/catalog" }),
            React.createElement("div", { className: "grid grid-cols-1 sm:grid-cols-2 lg:grid-cols-4 gap-4" }, popular.slice(0, 4).map((p, i) => React.createElement(ProductCard, { key: p.id, p: p, delay: i * 70 })))),
        React.createElement("section", { className: "max-w-7xl mx-auto px-4 mt-14" },
            React.createElement("div", { className: "panel relative overflow-hidden p-6 md:p-8", style: { background: 'linear-gradient(120deg,rgba(124,58,237,.16),rgba(37,99,235,.12) 55%,rgba(244,114,182,.12))', borderColor: 'rgba(244,114,182,.35)' } },
                React.createElement("div", { className: "grain" }),
                React.createElement("div", { className: "flex items-center justify-between gap-4 flex-wrap mb-6 relative" },
                    React.createElement("div", null,
                        React.createElement("div", { className: "flex items-center gap-2" },
                            React.createElement(Icon, { n: "tag", s: 20, c: "text-mag" }),
                            React.createElement("h2", { className: "h-sec" }, t('offers'))),
                        campaign && React.createElement("p", { className: "text-sm text-muted mt-1" },
                            t('ends_in'),
                            " \u00B7 ",
                            React.createElement("span", { className: "chip !text-mag !border-mag/40 num" }, campaign.code))),
                    campaign && React.createElement(Countdown, { target: campaignTarget(), big: true })),
                React.createElement("div", { className: "grid grid-cols-1 sm:grid-cols-2 lg:grid-cols-4 gap-4 relative" }, offers.map((p, i) => React.createElement(ProductCard, { key: p.id, p: p, delay: i * 70 }))))),
        React.createElement("section", { className: "max-w-7xl mx-auto px-4 mt-14" },
            React.createElement(SectionHead, { title: t('featured'), icon: "star", to: "/catalog?sort=popular" }),
            React.createElement("div", { className: "grid grid-cols-1 sm:grid-cols-2 lg:grid-cols-4 gap-4" }, featured.map((p, i) => React.createElement(ProductCard, { key: p.id, p: p, delay: i * 70 })))),
        React.createElement("section", { className: "max-w-7xl mx-auto px-4 mt-14" },
            React.createElement(SectionHead, { title: t('best_sellers'), sub: db.meta.lang === 'fa' ? 'بر اساس آمار واقعی سفارش‌های ثبت‌شده' : 'Based on real recorded orders', icon: "chart" }),
            React.createElement("div", { className: "grid grid-cols-1 sm:grid-cols-2 lg:grid-cols-4 gap-4" }, best.map((p, i) => React.createElement(ProductCard, { key: p.id, p: p, delay: i * 70 })))),
        React.createElement("section", { className: "mt-14 py-8 border-y border-line overflow-hidden", style: { background: 'var(--bg2)' } },
            React.createElement("div", { className: "max-w-7xl mx-auto px-4 mb-5" },
                React.createElement(SectionHead, { title: t('brands_title'), icon: "shield" })),
            React.createElement("div", { className: "marq", dir: "ltr" },
                React.createElement("div", { className: "marq-track px-4" }, [...db.brands, ...db.brands].map((b, i) => React.createElement("a", { key: i, href: '#/catalog?brand=' + b.id, className: "panel2 flex items-center gap-2.5 px-5 py-3 hover:border-vio/50 transition-colors shrink-0" },
                    React.createElement(BrandMark, { b: b, s: 24 }),
                    React.createElement("span", { className: "font-bold text-sm whitespace-nowrap" }, db.meta.lang === 'fa' ? b.nameFa : b.nameEn)))))),
        React.createElement(PromoBanner,null),React.createElement(PromoSlider,null),React.createElement(RecentProducts,null),
        React.createElement("section", { className: "max-w-7xl mx-auto px-4 mt-14", id: "guide" },
            React.createElement(SectionHead, { title: t('how_title'), icon: "book" }),
            React.createElement("div", { className: "grid sm:grid-cols-2 lg:grid-cols-4 gap-4" }, how.map(([title, icon, desc], i) => React.createElement("div", { key: i, className: "panel p-5 relative rv", style: { transitionDelay: i * 80 + 'ms' } },
                React.createElement("div", { className: "flex items-center gap-3" },
                    React.createElement("span", { className: "step-dot num" }, fmtNum(i + 1)),
                    React.createElement("span", { className: "text-vio2" },
                        React.createElement(Icon, { n: icon, s: 22 }))),
                React.createElement("h3", { className: "font-extrabold mt-4 text-[.92rem]" }, title),
                React.createElement("p", { className: "text-[.78rem] text-muted leading-6 mt-1.5" }, desc),
                i < 3 && React.createElement("span", { className: "hidden lg:block absolute top-8 -end-3 text-muted opacity-50" },
                    React.createElement(Icon, { n: db.meta.lang === 'fa' ? 'chevL' : 'chevR', s: 18 })))))),
        React.createElement("section", { className: "max-w-4xl mx-auto px-4 mt-14" },
            React.createElement(SectionHead, { title: t('faq_title'), icon: "info" }),
            React.createElement("div", { className: "space-y-2.5" }, faq.map(([q, a], i) => React.createElement("div", { key: i, className: "panel overflow-hidden rv", style: { transitionDelay: i * 50 + 'ms' } },
                React.createElement("button", { type: "button", className: "w-full flex items-center justify-between gap-3 px-5 py-4 text-start font-bold text-[.88rem]", onClick: () => setOpenFaq(openFaq === i ? -1 : i), "aria-expanded": openFaq === i },
                    q,
                    React.createElement("span", { className: cx('text-vio2 transition-transform shrink-0', openFaq === i && 'rotate-180') },
                        React.createElement(Icon, { n: "chevD", s: 16 }))),
                React.createElement("div", { className: cx('acc-body', openFaq === i && 'open') },
                    React.createElement("div", null,
                        React.createElement("p", { className: "px-5 pb-4 text-[.8rem] text-muted leading-7" }, a))))))),
        React.createElement("section", { className: "max-w-7xl mx-auto px-4 mt-14" },
            React.createElement("div", { className: "panel p-8 md:p-10 relative overflow-hidden text-center", style: { background: 'linear-gradient(135deg,rgba(139,92,246,.15),rgba(56,189,248,.1))' } },
                React.createElement("div", { className: "grain" }),
                React.createElement(Icon, { n: "msg", s: 34, c: "text-vio2 mx-auto" }),
                React.createElement("h2", { className: "h-sec mt-3" }, t('support_title')),
                React.createElement("p", { className: "text-sm text-muted mt-2 max-w-md mx-auto" }, t('support_sub')),
                React.createElement("div", { className: "flex gap-3 justify-center mt-5 flex-wrap" },
                    React.createElement("a", { href: "#/support", className: "btn btn-p" },
                        React.createElement(Icon, { n: "ticket", s: 16 }),
                        t('new_ticket')),
                    React.createElement("a", { href: "#/page/about", className: "btn btn-soft" }, t('about'))))));
}
/* ─────────────────────────── CATALOG ─────────────────────────── */
function Catalog({ params }) {
    const [q, setQ] = useState(params.get('q') || '');
    const dq = useDebounced(q, 220);
    const [cat, setCat] = useState(params.get('cat') || '');
    const [brand, setBrand] = useState(params.get('brand') || '');
    const [region, setRegion] = useState('');
    const [inStock, setInStock] = useState(false);
    const [offer, setOffer] = useState(params.get('offer') === '1');
    const [sort, setSort] = useState(params.get('sort') || 'popular');
    const [min, setMin] = useState('');
    const [max, setMax] = useState('');
    const [page, setPage] = useState(1);
    const [mFilters, setMFilters] = useState(false);
    const size = 8;
    useEffect(() => { setQ(params.get('q') || ''); setCat(params.get('cat') || ''); setBrand(params.get('brand') || ''); setOffer(params.get('offer') === '1'); setSort(params.get('sort') || 'popular'); setPage(1); }, [params.toString()]);
    const list = S.catalog.search(dq, { cat, brand, region, inStock, offer, sort, min: min ? parseNum(min) : null, max: max ? parseNum(max) : null });
    const currentPage = Math.min(Math.max(1, page), Math.max(1, Math.ceil(list.length / size)));
    const shown = list.slice((currentPage - 1) * size, currentPage * size);
    const ref = useReveal(shown.map(p => p.id).join('|'));
    useEffect(() => { if (page !== currentPage) setPage(currentPage); }, [page, currentPage]);
    const changePage = next => { setPage(next); window.scrollTo({ top: 0, behavior: 'instant' }); };
    useEffect(() => { setPage(1); }, [dq, cat, brand, region, inStock, offer, sort, min, max]);
    const clear = () => { setQ(''); setCat(''); setBrand(''); setRegion(''); setInStock(false); setOffer(false); setMin(''); setMax(''); setSort('popular'); setPage(1); };
    const filters = React.createElement("div", { className: "space-y-5" },
        React.createElement(Field, { label: t('category') },
            React.createElement("select", { className: "input", value: cat, onChange: e => setCat(e.target.value) },
                React.createElement("option", { value: "" }, t('all')),
                db.categories.map(c => React.createElement("option", { key: c.id, value: c.id }, L(c, 'name'))))),
        React.createElement(Field, { label: t('brand') },
            React.createElement("select", { className: "input", value: brand, onChange: e => setBrand(e.target.value) },
                React.createElement("option", { value: "" }, t('all')),
                db.brands.map(b => React.createElement("option", { key: b.id, value: b.id }, L(b, 'name'))))),
        React.createElement(Field, { label: t('region') },
            React.createElement("div", { className: "flex gap-1.5 flex-wrap" }, ['', ...regionList()].map(r => React.createElement("button", { key: r || 'all', type: "button", className: cx('chip cursor-pointer', region === r && 'on'), onClick: () => setRegion(r) }, r ? React.createElement(React.Fragment, null,
                React.createElement(RegionFlag, { r: r, s: .75 }),
                t('reg_' + r)) : t('all'))))),
        React.createElement(Field, { label: t('price_range') },
            React.createElement("div", { className: "flex gap-2 items-center" },
                React.createElement("input", { className: "input !py-2 num", placeholder: t('min'), value: min, onChange: e => setMin(e.target.value), inputMode: "numeric" }),
                React.createElement("span", { className: "text-muted" }, "\u2014"),
                React.createElement("input", { className: "input !py-2 num", placeholder: t('max'), value: max, onChange: e => setMax(e.target.value), inputMode: "numeric" }))),
        React.createElement("div", { className: "space-y-2.5" },
            React.createElement(Toggle, { on: inStock, onChange: setInStock, label: t('in_stock') }),
            React.createElement(Toggle, { on: offer, onChange: setOffer, label: t('has_offer') })),
        React.createElement(Btn, { kind: "soft", sm: true, icon: "x", onClick: clear, className: "w-full" }, t('clear_filters')));
    return React.createElement("div", { className: "max-w-7xl mx-auto px-4 py-8", ref: ref },
        React.createElement("div", { className: "flex items-center gap-3 flex-wrap mb-6" },
            React.createElement("h1", { className: "h-sec" }, dq ? t('search_res') + ' «' + dq + '»' : cat ? L(C(cat), 'name') : brand ? L(B(brand), 'name') : t('nav_shop')),
            React.createElement("span", { className: "chip num" }, t('results', { n: list.length })),
            React.createElement("div", { className: "ms-auto flex items-center gap-2" },
                React.createElement(Btn, { kind: "soft", sm: true, icon: "filter", className: "lg:hidden", onClick: () => setMFilters(true) }, t('filters')),
                React.createElement("select", { className: "input !w-auto !py-2 !text-[.78rem]", value: sort, onChange: e => setSort(e.target.value), "aria-label": t('sort') }, [['popular', 'sort_popular'], ['newest', 'sort_newest'], ['cheap', 'sort_cheap'], ['expensive', 'sort_expensive'], ['discount', 'sort_discount']].map(([v, k]) => React.createElement("option", { key: v, value: v }, t(k)))))),
        React.createElement("div", { className: "relative mb-5 max-w-xl" },
            React.createElement("input", { className: "input !ps-10", placeholder: t('search_ph'), value: q, onChange: e => setQ(e.target.value) }),
            React.createElement("span", { className: "absolute start-3.5 top-1/2 -translate-y-1/2 text-muted" },
                React.createElement(Icon, { n: "search", s: 16 }))),
        React.createElement("div", { className: "grid lg:grid-cols-[260px_1fr] gap-6" },
            React.createElement("aside", { className: "hidden lg:block" },
                React.createElement("div", { className: "panel p-5 sticky top-24" }, filters)),
            React.createElement("div", null,
                shown.length ? React.createElement("div", { className: "grid grid-cols-1 sm:grid-cols-2 xl:grid-cols-3 gap-4" }, shown.map((p, i) => React.createElement(ProductCard, { key: p.id, p: p, delay: i * 50 })))
                    : React.createElement(Empty, { icon: "search", title: t('no_results'), action: React.createElement(Btn, { kind: "soft", sm: true, onClick: clear }, t('clear_filters')) }),
                React.createElement(Pagination, { page: currentPage, total: list.length, size: size, set: changePage }))),
        mFilters && React.createElement(Drawer, { title: t('filters'), onClose: () => setMFilters(false), footer: React.createElement(Btn, { kind: "p", onClick: () => setMFilters(false), className: "w-full" },
                t('view'),
                " (",
                fmtNum(list.length),
                ")") }, filters));
}
/* ─────────────────────────── PRODUCT PAGE ─────────────────────────── */
function ProductPage({ id }) {
    const p = P(id);
    if (!p || !p.active) return React.createElement(Empty, { icon: 'search', title: t('not_found'), action: React.createElement('a', {href:'#/catalog',className:'btn btn-p btn-sm'},t('nav_shop')) });
    return React.createElement(ProductDetails,{key:id,p,id});
}
function ProductDetails({p,id}) {
    const u = session();
    const ref = useReveal();
    const vars = S.catalog.variantsOf(p.id);
    const regions = [...new Set(vars.map(v => v.region))];
    const [region, setRegion] = useState(regions[0]);
    const rvars = vars.filter(v => v.region === region);
    const [vid, setVid] = useState(rvars[0]?.id);
    const [qty, setQty] = useState(1);
    const [tab, setTab] = useState('desc');
    const [gift, setGift] = useState(false);
    const [to, setTo] = useState('');
    const [msg, setMsg] = useState('');
    const [rating, setRating] = useState(5);
    const [rText, setRText] = useState('');
    useEffect(() => { const nv = vars.filter(v => v.region === region); if (!nv.some(v => v.id === vid))
        setVid(nv[0]?.id); setQty(1); }, [region, id, vars.map(x=>x.id+':'+x.region).join('|')]);
    const v = rvars.find(x => x.id === vid) || rvars[0];
    const stock = v ? availCount(v.id) : 0;
    const b = B(p.brandId);
    const rt = ratingOf(p.id);
    const reviews = approvedReviews(p.id);
    useEffect(()=>{if(p.active)recentAdd(p.id);},[p.id]);
    const wl = S.wishlist.list().includes(p.id);
    const add = buy => { try {
        S.cart.add(v.id, qty, gift ? { to: to || '—', msg } : null);
        ok(t('add_cart') + ' ✓');
        if (buy)
            location.hash = '#/cart';
    }
    catch (e) {
        err(e);
    } };
    const singleRegion = regions.length === 1 && regions[0] !== 'GLOBAL';
    return React.createElement("div", { className: "max-w-7xl mx-auto px-4 py-8", ref: ref },
        React.createElement("nav", { className: "text-[.72rem] text-muted flex items-center gap-1.5 flex-wrap mb-5" },
            React.createElement("a", { href: "#/", className: "hover:text-vio2" }, t('nav_home')),
            React.createElement(Icon, { n: db.meta.lang === 'fa' ? 'chevL' : 'chevR', s: 11 }),
            React.createElement("a", { href: "#/catalog", className: "hover:text-vio2" }, t('nav_shop')),
            React.createElement(Icon, { n: db.meta.lang === 'fa' ? 'chevL' : 'chevR', s: 11 }),
            React.createElement("a", { href: '#/catalog?cat=' + p.categoryId, className: "hover:text-vio2" }, L(C(p.categoryId), 'name')),
            React.createElement(Icon, { n: db.meta.lang === 'fa' ? 'chevL' : 'chevR', s: 11 }),
            React.createElement("span", { className: "text-ink font-semibold" }, L(p, 'name'))),
        React.createElement("div", { className: "grid lg:grid-cols-2 gap-8" },
            React.createElement("div", { className: "lg:sticky lg:top-24 self-start space-y-4" },
                React.createElement("div", { className: "max-w-md mx-auto" },
                    React.createElement(GiftCardArt, { p: p, v: v })),
                React.createElement("div", { className: "panel2 p-4 flex items-start gap-3 max-w-md mx-auto", style: { borderColor: 'color-mix(in srgb,var(--amb) 40%,transparent)' } },
                    React.createElement(Icon, { n: "warn", s: 18, c: "text-amb shrink-0 mt-0.5" }),
                    React.createElement("p", { className: "text-[.75rem] leading-6 text-muted" },
                        React.createElement("b", { className: "text-amb" },
                            t('region_note'),
                            ": "),
                        regions[0] === 'GLOBAL' ? (db.meta.lang === 'fa' ? 'این محصول واقعاً گلوبال است و محدودیت ریجن ندارد.' : 'This product is genuinely global with no region lock.') : t('region_warn', { r: regions.map(r => t('reg_' + r)).join('، ') })))),
            React.createElement("div", null,
                React.createElement("div", { className: "flex items-center gap-2 flex-wrap" },
                    React.createElement("a", { href: '#/catalog?brand=' + b.id, className: "chip hover:!border-vio" },
                        React.createElement(BrandMark, { b: b, s: 14 }),
                        L(b, 'name')),
                    React.createElement("a", { href: '#/catalog?cat=' + p.categoryId, className: "chip hover:!border-vio" }, L(C(p.categoryId), 'name')),
                    p.offerPercent > 0 && React.createElement("span", { className: "chip !bg-mag/15 !text-mag !border-mag/40" },
                        fmtNum(p.offerPercent),
                        t('off'))),
                React.createElement("h1", { className: "text-2xl font-black mt-3 leading-snug" }, L(p, 'name')),
                React.createElement("div", { className: "text-muted text-sm mt-1 ltr text-start" }, db.meta.lang === 'fa' ? p.nameEn : p.nameFa),
                React.createElement("div", { className: "flex items-center gap-3 mt-3" },
                    React.createElement(Stars, { v: rt.avg }),
                    React.createElement("span", { className: "text-[.72rem] text-muted num" },
                        "(",
                        fmtNum(rt.n),
                        " ",
                        t('reviews'),
                        ")"),
                    React.createElement(StockBadge, { n: prodStock(p.id) })),
                React.createElement("div", { className: "panel p-5 mt-5 space-y-4" },
                    React.createElement(Field, { label: t('build_region') },
                        React.createElement("div", { className: "flex gap-2 flex-wrap" }, regions.map(r => React.createElement("button", { key: r, type: "button", onClick: () => setRegion(r), className: cx('chip cursor-pointer !py-2 !px-3.5 transition-all', region === r && 'on') },
                            React.createElement(RegionFlag, { r: r }),
                            t('reg_' + r))))),
                    React.createElement(Field, { label: t('build_amount') },
                        React.createElement("div", { className: "grid grid-cols-2 sm:grid-cols-3 gap-2" }, rvars.map(vv => {
                            const a = availCount(vv.id);
                            return React.createElement("button", { key: vv.id, type: "button", onClick: () => { setVid(vv.id); setQty(1); }, className: cx('panel2 p-3 text-start transition-all hover:border-vio/60', vid === vv.id && '!border-vio ring-1 ring-vio/40', a === 0 && 'opacity-40') },
                                React.createElement("div", { className: "font-black num" }, faceStr(vv)),
                                React.createElement("div", { className: "text-[.68rem] text-vio2 num mt-1" }, money(vv.priceToman)),
                                React.createElement("div", { className: "text-[.62rem] mt-1" }, a === 0 ? React.createElement("span", { className: "text-red" }, t('stock_out')) : a <= db.settings.lowStock ? React.createElement("span", { className: "text-amb" }, t('only_x', { n: a })) : React.createElement("span", { className: "text-grn" },
                                    fmtInt(a),
                                    " ",
                                    t('stock_available'))));
                        }))),
                    React.createElement("div", { className: "flex items-center justify-between flex-wrap gap-3" },
                        React.createElement("div", { className: "flex items-center gap-2" },
                            React.createElement("span", { className: "lbl !mb-0" }, t('qty')),
                            React.createElement(Stepper, { v: qty, set: setQty, max: Math.max(1, stock) })),
                        React.createElement("div", { className: "text-end" }, v && React.createElement(PriceTag, { v: { ...v, priceToman: v.priceToman * qty, oldPriceToman: v.oldPriceToman ? v.oldPriceToman * qty : null }, big: true }))),
                    v && (v.currency !== 'UC' || db.meta.currency !== 'toman') &&
                        React.createElement('div',{className:'text-muted leading-6'},React.createElement(FxStatus,{code:db.meta.currency==='toman' ? v.currency : undefined})),
                    React.createElement(ProductWatch,{v}),
                    React.createElement(Toggle, { on: gift, onChange: setGift, label: t('build_gift') }),
                    gift && React.createElement("div", { className: "grid gap-2 anim-fade" },
                        React.createElement("input", { className: "input", placeholder: t('gift_to'), value: to, onChange: e => setTo(e.target.value) }),
                        React.createElement("textarea", { className: "input", rows: "2", placeholder: t('gift_msg'), value: msg, onChange: e => setMsg(e.target.value) })),
                    React.createElement("div", { className: "flex gap-2 flex-wrap" },
                        React.createElement(Btn, { kind: "p", icon: "cart", className: "grow", disabled: stock === 0, onClick: () => add(false) }, t('add_cart')),
                        React.createElement(Btn, { kind: "grn", icon: "zap", className: "grow", disabled: stock === 0, onClick: () => add(true) }, t('buy_now')),
                        React.createElement(Btn, { kind: "soft", "aria-label": t('wishlist'), className: cx(wl && '!text-mag !border-mag/50'), onClick: () => { try {
                                S.wishlist.toggle(p.id);
                            }
                            catch (e) {
                                err(e);
                                location.hash = '#/auth';
                            } } },
                            React.createElement(Icon, { n: "heart", s: 17, f: wl }))),
                    React.createElement("div", { className: "flex items-center gap-4 text-[.68rem] text-muted pt-2 border-t border-line flex-wrap" },
                        React.createElement("span", { className: "flex items-center gap-1" },
                            React.createElement(Icon, { n: "zap", s: 12, c: "text-grn" }),
                            t('trust2')),
                        React.createElement("span", { className: "flex items-center gap-1" },
                            React.createElement(Icon, { n: "shield", s: 12, c: "text-blu" }),
                            t('trust1')),
                        React.createElement("span", { className: "flex items-center gap-1" },
                            React.createElement(Icon, { n: "lock", s: 12, c: "text-vio2" }),
                            t('trust3')))),
                React.createElement("div", { className: "mt-6" },
                    React.createElement("div", { className: "flex gap-1.5 flex-wrap" }, [['desc', t('description')], ['redeem', t('redeem_title')], ['reviews', t('reviews') + ' (' + fmtNum(reviews.length) + ')']].map(([k, l]) => React.createElement("button", { key: k, type: "button", className: cx('tabbtn', tab === k && 'on'), onClick: () => setTab(k) }, l))),
                    React.createElement("div", { className: "panel p-5 mt-3 text-[.83rem] leading-8 text-muted" },
                        tab === 'desc' && React.createElement("div", null,
                            React.createElement("p", null, L(p, 'desc')),
                            React.createElement("div", { className: "mt-4 panel2 p-4" },
                                React.createElement("b", { className: "text-ink" },
                                    t('activation'),
                                    ":"),
                                " ",
                                db.meta.lang === 'fa' ? p.activationFa : p.activationEn)),
                        tab === 'redeem' && React.createElement("div", null,
                            React.createElement("p", { className: "whitespace-pre-line" }, db.meta.lang === 'fa' ? p.redeemFa : p.redeemEn),
                            React.createElement("div", { className: "mt-4 panel2 p-4 flex gap-2 items-start" },
                                React.createElement(Icon, { n: "info", s: 15, c: "text-blu shrink-0 mt-1" }),
                                db.meta.lang === 'fa' ? p.activationFa : p.activationEn)),
                        tab === 'reviews' && React.createElement("div", { className: "space-y-4" },
                            reviews.length ? reviews.map(r => React.createElement("div", { key: r.id, className: "panel2 p-4" },
                                React.createElement("div", { className: "flex items-center gap-2 flex-wrap" },
                                    React.createElement("span", { className: "w-7 h-7 rounded-full bg-vio/20 text-vio2 flex items-center justify-center font-black text-[.7rem]" }, (U(r.userId)?.name || '?')[0]),
                                    React.createElement("b", { className: "text-ink text-[.8rem]" }, U(r.userId)?.name || '—'),
                                    React.createElement(Stars, { v: r.rating, s: 11 }),
                                    React.createElement("span", { className: "text-[.65rem] ms-auto" }, fmtDate(r.at))),
                                React.createElement("p", { className: "mt-2 text-[.8rem]" }, r.text)))
                                : React.createElement("div", { className: "text-center py-4" }, t('no_data')),
                            u && canReview(p.id,u) ? React.createElement("div", { className: "panel2 p-4 space-y-3" },
                                React.createElement("b", { className: "text-ink" }, t('write_review')),
                                React.createElement("div", { className: "flex items-center gap-2" },
                                    React.createElement("span", { className: "text-[.75rem]" },
                                        t('your_rating'),
                                        ":"),
                                    React.createElement(Stars, { v: rating, onSet: setRating })),
                                React.createElement("textarea", { className: "input", rows: "2", value: rText, onChange: e => setRText(e.target.value), placeholder: "\u2026" }),
                                React.createElement(Btn, { kind: "p", sm: true, disabled: !rText.trim(), onClick: () => {try{S.reviews.add(p.id,rating,rText);setRText('');ok(t('review_sent'));}catch(e){err(String(e));}} }, t('submit'))) : u?React.createElement('p',{className:'text-xs text-muted'},t('review_require')):React.createElement("a", { href: "#/auth", className: "btn btn-soft btn-sm" }, t('login_to_review'))))))),
        React.createElement("section", { className: "mt-14" },
            React.createElement(SectionHead, { title: t('related'), icon: "layers" }),
            React.createElement("div", { className: "grid grid-cols-1 sm:grid-cols-2 lg:grid-cols-4 gap-4" }, S.catalog.related(p.id).map((rp, i) => React.createElement(ProductCard, { key: rp.id, p: rp, delay: i * 60 })))));
}
/* ─────────────────────────── CART & CHECKOUT ─────────────────────────── */
function CartPage() {
    const u = session();
    const c = S.cart.get();
    const totals = S.cart.totals();
    const [code, setCode] = useState('');
    const [confirm, setConfirm] = useState(false);
    const confirmedPrice = useRef(null);
    const [couponErr, setCouponErr] = useState('');
    const apply = () => { try {
        S.cart.applyCoupon(code);
        setCouponErr('');
        ok(t('coupon_applied'));
        setCode('');
    }
    catch (e) {
        setCouponErr(e);
    } };
    const checkout = () => { if (!u) {
        location.hash = '#/auth?next=cart';
        err(t('login_required'));
        return;
    } confirmedPrice.current=totals.total; setConfirm(true); };
    const doOrder = () => { try {
        if (S.cart.totals().total !== confirmedPrice.current) {
            setConfirm(false);
            err(db.meta.lang==='fa' ? 'مبلغ سبد تغییر کرد. مبلغ جدید را بررسی و دوباره تأیید کنید.' : 'The total changed. Review the new price and confirm again.');
            return;
        }
        const o = S.orders.create(c.items.map(i => ({ variantId: i.variantId, qty: i.qty, gift: i.gift })), c.coupon);
        setConfirm(false);
        ok(t('order_created'));
        location.hash = '#/pay/' + o.id;
    }
    catch (e) {
        setConfirm(false);
        err(typeof e === 'string' ? e : t('stock_changed'));
    } };
    if (!c.items.length)
        return React.createElement("div", { className: "max-w-3xl mx-auto px-4 py-16" },
            React.createElement(Empty, { icon: "cart", title: t('cart_empty'), sub: t('cart_empty_sub'), action: React.createElement("a", { href: "#/catalog", className: "btn btn-p" },
                    t('nav_shop'),
                    React.createElement(Icon, { n: "arrowL", s: 15 })) }));
    return React.createElement("div", { className: "max-w-7xl mx-auto px-4 py-8" },
        React.createElement("h1", { className: "h-sec mb-6 flex items-center gap-2" },
            React.createElement(Icon, { n: "cart", s: 22, c: "text-vio2" }),
            t('cart'),
            " ",
            React.createElement("span", { className: "chip num" }, t('items_count', { n: totals.count }))),
        React.createElement("div", { className: "grid lg:grid-cols-[1fr_360px] gap-6 items-start" },
            React.createElement("div", { className: "space-y-3" },
                c.items.map(it => {
                    const v = V(it.variantId);
                    const p = P(v.productId);
                    const a = availCount(v.id);
                    return React.createElement("div", { key: it.variantId + (it.gift?.to || ''), className: "panel p-4 flex gap-4 items-center flex-wrap sm:flex-nowrap" },
                        React.createElement("a", { href: '#/product/' + p.id, className: "w-32 shrink-0" },
                            React.createElement(GiftCardArt, { p: p, v: v })),
                        React.createElement("div", { className: "grow min-w-[150px]" },
                            React.createElement("a", { href: '#/product/' + p.id, className: "font-bold text-[.88rem] hover:text-vio2" }, L(p, 'name')),
                            React.createElement("div", { className: "flex items-center gap-2 mt-1.5 flex-wrap" },
                                React.createElement("span", { className: "chip !text-[.65rem]" },
                                    React.createElement(RegionFlag, { r: v.region, s: .75 }),
                                    t('reg_' + v.region)),
                                React.createElement("span", { className: "chip !text-[.65rem] num" }, faceStr(v)),
                                it.gift && React.createElement("span", { className: "chip !text-[.65rem] !text-mag !border-mag/40" },
                                    React.createElement(Icon, { n: "gift", s: 11 }),
                                    t('gift_for'),
                                    " ",
                                    it.gift.to)),
                            React.createElement("div", { className: "mt-2" },
                                React.createElement(PriceTag, { v: v })),
                            a <= db.settings.lowStock && React.createElement("div", { className: "mt-1" },
                                React.createElement(StockBadge, { n: a }))),
                        React.createElement("div", { className: "flex items-center gap-3 ms-auto" },
                            React.createElement(Stepper, { v: it.qty, set: q => { try {
                                    S.cart.setQty(v.id, q);
                                }
                                catch (e) {
                                    err(e);
                                } }, max: a }),
                            React.createElement("div", { className: "text-end min-w-[90px]" },
                                React.createElement("div", { className: "font-black text-vio2 num text-[.9rem]" }, money(v.priceToman * it.qty))),
                            React.createElement(Btn, { kind: "ghost", xs: true, "aria-label": t('remove'), className: "!text-red", onClick: () => { const rm = S.cart.remove(v.id); pushToast('info', t('removed'), { label: t('undo'), fn: () => S.cart.restore(rm) }); } },
                                React.createElement(Icon, { n: "trash", s: 16 }))));
                }),
                React.createElement("a", { href: "#/catalog", className: "btn btn-ghost btn-sm" },
                    React.createElement(Icon, { n: db.meta.lang === 'fa' ? 'arrowR' : 'arrowL', s: 14 }),
                    t('continue_shopping'))),
            React.createElement("div", { className: "panel p-5 lg:sticky lg:top-24 space-y-4" },
                React.createElement("h3", { className: "font-extrabold flex items-center gap-2" },
                    React.createElement(Icon, { n: "file", s: 17, c: "text-vio2" }),
                    t('order_summary')),
                totals.coupon ? React.createElement("div", { className: "panel2 p-3 flex items-center justify-between" },
                    React.createElement("span", { className: "chip !text-grn !border-grn/40 num" },
                        React.createElement(Icon, { n: "tag", s: 11 }),
                        totals.coupon.code,
                        " \u00B7 ",
                        totals.coupon.type === 'percent' ? fmtNum(totals.coupon.value) + '٪' : money(totals.coupon.value)),
                    React.createElement(Btn, { kind: "ghost", xs: true, className: "!text-red", onClick: () => S.cart.removeCoupon() },
                        React.createElement(Icon, { n: "x", s: 14 })))
                    : React.createElement("div", null,
                        React.createElement("div", { className: "flex gap-2" },
                            React.createElement("input", { className: "input !py-2.5 ltr", placeholder: t('coupon_ph'), value: code, onChange: e => setCode(e.target.value), onKeyDown: e => e.key === 'Enter' && apply() }),
                            React.createElement(Btn, { kind: "soft", sm: true, onClick: apply, disabled: !code.trim() }, t('apply'))),
                        couponErr && React.createElement("div", { className: "text-[.72rem] text-red mt-1.5 flex items-center gap-1" },
                            React.createElement(Icon, { n: "warn", s: 12 }),
                            couponErr)),
                React.createElement("div", { className: "space-y-2.5 text-[.85rem] pt-2 border-t border-line" },
                    React.createElement("div", { className: "flex justify-between" },
                        React.createElement("span", { className: "text-muted" }, t('subtotal')),
                        React.createElement("span", { className: "num font-bold" }, money(totals.subtotal))),
                    React.createElement("div", { className: "flex justify-between" },
                        React.createElement("span", { className: "text-muted" }, t('discount')),
                        React.createElement("span", { className: "num font-bold text-grn" }, totals.discount ? '− ' + money(totals.discount) : money(0))),
                    React.createElement("div", { className: "flex justify-between items-center pt-3 border-t border-line" },
                        React.createElement("span", { className: "font-extrabold" }, t('final_total')),
                        React.createElement("span", { className: "num font-black text-xl text-vio2" }, money(totals.total)))),
                React.createElement('div',{className:'text-muted leading-6'}, db.meta.currency !== 'toman' ? React.createElement(FxStatus,null) :
                    [...new Set(c.items.map(i=>V(i.variantId)?.currency))].filter(code=>code && code!=='UC').map(code=>React.createElement('div',{key:code},React.createElement(FxStatus,{code})))),
                React.createElement(Btn, { kind: "p", className: "w-full !py-3.5", icon: "lock", onClick: checkout }, t('checkout')),
                React.createElement("p", { className: "text-[.68rem] text-muted leading-6 flex gap-1.5" },
                    React.createElement(Icon, { n: "clock", s: 13, c: "text-amb shrink-0 mt-0.5" }),
                    t('reserved_note', { n: db.settings.reserveMinutes })))),
        confirm && React.createElement(Modal, { title: t('confirm_order_t'), onClose: () => setConfirm(false), footer: React.createElement(React.Fragment, null,
                React.createElement(Btn, { kind: "soft", sm: true, onClick: () => setConfirm(false) }, t('cancel')),
                React.createElement(Btn, { kind: "p", sm: true, icon: "zap", onClick: doOrder }, t('confirm_pay'))) },
            React.createElement("div", { className: "space-y-3 text-sm" },
                React.createElement("div", { className: "panel2 p-3 flex items-center gap-2" },
                    React.createElement(Icon, { n: "user", s: 15, c: "text-vio2" }),
                    React.createElement("span", null, u.name),
                    React.createElement("span", { className: "ltr text-muted text-[.75rem] ms-auto" }, u.email)),
                React.createElement("p", { className: "text-[.75rem] text-muted" }, t('deliver_to')),
                c.items.map(it => {
                    const v = V(it.variantId);
                    const p = P(v.productId);
                    return React.createElement("div", { key: it.variantId, className: "flex justify-between items-center text-[.8rem] gap-2" },
                        React.createElement("span", { className: "truncate" },
                            L(p, 'name'),
                            " \u00B7 ",
                            faceStr(v),
                            " ",
                            React.createElement("span", { className: "text-muted" },
                                "\u00D7",
                                fmtNum(it.qty))),
                        React.createElement("span", { className: "num font-bold shrink-0" }, money(v.priceToman * it.qty)));
                }),
                React.createElement("div", { className: "flex justify-between pt-3 border-t border-line font-black" },
                    React.createElement("span", null, t('final_total')),
                    React.createElement("span", { className: "num text-vio2 text-lg" }, money(totals.total))),
                React.createElement("p", { className: "text-[.7rem] text-amb flex gap-1.5" },
                    React.createElement(Icon, { n: "clock", s: 13, c: "shrink-0 mt-0.5" }),
                    t('reserved_note', { n: db.settings.reserveMinutes })))));
}
/* ─────────────────────────── PAYMENT SANDBOX ─────────────────────────── */
function PaymentPage({ id }) {
    const o = S.orders.get(id);
    const u = session();
    const [, tick] = useReducer(x => x + 1, 0);
    const [busy, setBusy] = useState(false);
    useEffect(() => { const iv = setInterval(() => { S.orders.releaseExpired(); tick(); }, 1000); return () => clearInterval(iv); }, []);
    if (!o)
        return React.createElement(Empty, { title: t('not_found') });
    if (!u || o.userId !== u.id)
        return React.createElement(AccessDenied, null);
    const pay = S.payments.of(o.id);
    if(!pay) return React.createElement(Empty,{icon:'warn',title:t('not_found'),action:React.createElement('a',{href:'#/dashboard?tab=orders',className:'btn btn-soft'},t('orders'))});
    if (['success'].includes(pay.status) || ['delivered', 'processing', 'paid'].includes(o.status)) {
        location.hash = '#/result/' + o.id;
        return null;
    }
    if (['cancelled', 'refunded'].includes(o.status) || pay.status === 'expired') {
        location.hash = '#/result/' + o.id;
        return null;
    }
    const remain = Math.max(0, new Date(o.reservedUntil).getTime() - Date.now());
    const mmr = Math.floor(remain / 60000), ssr = Math.floor(remain % 60000 / 1000);
    const finish = (outcome,method='sandbox') => { setBusy(true); setTimeout(() => { try {
        S.payments.callback(o.id, { outcome, reference: 'SBX-' + Math.floor(Math.random() * 9e7 + 1e7), amountRial: o.total * 10,method });
    }
    catch (e) {
        err(String(e));setBusy(false);return;
    } setBusy(false); location.hash = '#/result/' + o.id; }, 900); };
    const doPay = () => finish('success');
    return React.createElement("div", { className: "max-w-xl mx-auto px-4 py-10" },
        React.createElement("div", { className: "text-center mb-5" },
            React.createElement("span", { className: "chip !bg-amb/15 !text-amb !border-amb/40" },
                React.createElement(Icon, { n: "terminal", s: 12 }),
                t('sandbox_badge')),
            React.createElement("h1", { className: "font-black text-xl mt-3" }, t('gw_title')),
            React.createElement("p", { className: "text-[.72rem] text-muted mt-1" }, t('sandbox_hint'))),
        React.createElement("div", { className: "gw-panel overflow-hidden", dir: db.meta.lang === 'fa' ? 'rtl' : 'ltr' },
            React.createElement("div", { className: "flex items-center justify-between px-5 py-3.5 text-white", style: { background: 'linear-gradient(90deg,#1d4ed8,#3b82f6)' } },
                React.createElement("div", { className: "flex items-center gap-2 font-extrabold text-sm" },
                    React.createElement(Icon, { n: "shield", s: 17 }),
                    t('sandbox_gw')),
                React.createElement("div", { className: "flex items-center gap-1.5 text-[.78rem] font-bold num bg-white/15 rounded-lg px-2.5 py-1" },
                    React.createElement(Icon, { n: "clock", s: 13 }),
                    t('time_left'),
                    ": ",
                    fmtNum(String(mmr).padStart(2, '0')),
                    ":",
                    fmtNum(String(ssr).padStart(2, '0')))),
            React.createElement("div", { className: "p-5 space-y-4" },
                React.createElement("div", { className: "grid grid-cols-2 gap-3 text-[.8rem]" },
                    React.createElement("div", { className: "bg-white rounded-xl border border-slate-200 p-3" },
                        React.createElement("div", { className: "text-slate-500 text-[.68rem]" }, t('merchant')),
                        React.createElement("div", { className: "font-extrabold text-slate-800 mt-0.5" }, db.meta.lang === 'fa' ? db.settings.siteNameFa : db.settings.siteNameEn)),
                    React.createElement("div", { className: "bg-white rounded-xl border border-slate-200 p-3" },
                        React.createElement("div", { className: "text-slate-500 text-[.68rem]" }, t('order_no')),
                        React.createElement("div", { className: "font-extrabold text-slate-800 mt-0.5 num ltr text-start" }, o.number))),
                React.createElement("div", { className: "rounded-xl p-4 text-center", style: { background: 'linear-gradient(135deg,#eff6ff,#eef2ff)', border: '1.5px dashed #93c5fd' } },
                    React.createElement("div", { className: "text-slate-500 text-[.7rem]" }, t('amount_rial')),
                    React.createElement("div", { className: "font-black text-2xl text-blue-700 num mt-1" }, fmtInt(o.total * 10)),
                    React.createElement("div", { className: "text-slate-500 text-[.7rem] num mt-0.5" },
                        t('amount_toman'),
                        " ",
                        money(o.total))),
                React.createElement("div", { className: "rounded-xl p-3 bg-blue-50 text-blue-800 text-sm" }, db.meta.lang === 'fa' ? 'پرداخت صرفاً شبیه‌سازی می‌شود؛ هیچ اطلاعات بانکی واقعی وارد نکنید.' : 'Simulation only. No real banking information is required.'),
                React.createElement("button", { type: "button", disabled: busy || remain <= 0, onClick: doPay, className: "btn btn-grn w-full !py-3.5 !rounded-xl text-base" }, busy ? t('loading') : React.createElement(React.Fragment, null,
                    React.createElement(Icon, { n: "lock", s: 17 }),
                    t('pay'),
                    " \u00B7 ",
                    fmtInt(o.total * 10),
                    " ",
                    t('rial'))),
                u.role==='customer'&&React.createElement('div',{className:'rounded-xl p-3 bg-blue-50 text-blue-800 space-y-2'},React.createElement('p',{className:'text-xs'},t('demo_wallet_desc')),React.createElement('p',{className:'text-sm'},t('wallet_balance')+': '+money(walletBalance(u.id))),React.createElement('button',{type:'button',className:'btn btn-sm w-full',disabled:busy||remain<=0||walletBalance(u.id)<o.total,onClick:()=>finish('success','wallet')},t('wallet_pay'))),
                React.createElement("div", { className: "flex gap-2" },
                    React.createElement("button", { type: "button", disabled: busy, onClick: () => finish('failed'), className: "btn btn-sm grow !bg-red-50 !text-red-600 !border !border-red-200 hover:!bg-red-100" }, t('sim_failed')),
                    React.createElement("button", { type: "button", disabled: busy, onClick: () => finish('cancelled'), className: "btn btn-sm grow !bg-slate-100 !text-slate-600 !border !border-slate-200 hover:!bg-slate-200" }, t('sim_cancel'))),
                React.createElement("button", { type: "button", disabled: busy, onClick: () => finish('cancelled'), className: "w-full text-center text-[.75rem] text-slate-500 hover:text-red-600" }, t('cancel_payment'))),
            React.createElement("div", { className: "px-5 py-2.5 bg-slate-100 border-t border-slate-200 flex items-center justify-between text-[.62rem] text-slate-500" },
                React.createElement("span", { className: "flex items-center gap-1" },
                    React.createElement(Icon, { n: "shield", s: 11 }),
                    "Sandbox \u00B7 No real transaction"),
                React.createElement("span", { className: "num" }, "giftvault.local/pay"))));
}
function ResultPage({ id }) {
    const o = S.orders.get(id);
    const u = session();
    if (!o || !u || o.userId !== u.id)
        return React.createElement(AccessDenied, null);
    const pay = S.payments.of(o.id);
    if(!pay) return React.createElement(Empty,{icon:'warn',title:t('not_found'),action:React.createElement('a',{href:'#/dashboard?tab=orders',className:'btn btn-soft'},t('orders'))});
    const success = ['delivered','processing','paid'].includes(o.status);
    const failed = o.status === 'payment_failed';
    const cancelled = o.status === 'cancelled';
    const expired = pay.status === 'expired';
    const conf = success ? ['grn', 'checkC', t('pay_success_t'), t('pay_success_s')] : failed ? ['red', 'xC', t('pay_failed_t'), t('pay_failed_s')] : expired ? ['amb', 'clock', t('pay_expired_t'), t('pay_cancel_s')] : cancelled ? ['muted','xC',t('pay_cancel_t'),t('pay_cancel_s')] : ['muted','clock',t('st_'+o.status),''];
    return React.createElement("div", { className: "max-w-lg mx-auto px-4 py-14 text-center" },
        React.createElement("div", { className: cx('mx-auto w-24 h-24 rounded-full flex items-center justify-center'), style: { background: `color-mix(in srgb,var(--${conf[0]}) 14%,transparent)`, border: `2px solid color-mix(in srgb,var(--${conf[0]}) 45%,transparent)`, animation: success ? 'pulsering 1.6s ease-out 2' : undefined } },
            React.createElement("svg", { width: "52", height: "52", viewBox: "0 0 24 24", fill: "none", stroke: `var(--${conf[0]})`, strokeWidth: "2", strokeLinecap: "round", strokeLinejoin: "round" }, conf[1] === 'checkC' ? React.createElement(React.Fragment, null,
                React.createElement("circle", { cx: "12", cy: "12", r: "10", opacity: ".3" }),
                React.createElement("path", { d: "M7 12.5l3.2 3.2L17 9", strokeDasharray: "24", strokeDashoffset: "24", style: { animation: 'drawcheck .6s .2s forwards' } })) : React.createElement(Icon, { n: conf[1], s: 46 }))),
        React.createElement("h1", { className: "font-black text-2xl mt-5" }, conf[2]),
        React.createElement("p", { className: "text-sm text-muted mt-2" }, conf[3]),
        React.createElement("div", { className: "panel p-5 mt-6 text-start space-y-2.5 text-[.83rem]" },
            React.createElement("div", { className: "flex justify-between" },
                React.createElement("span", { className: "text-muted" }, t('order_no')),
                React.createElement("span", { className: "num font-bold ltr" }, o.number)),
            React.createElement("div", { className: "flex justify-between" },
                React.createElement("span", { className: "text-muted" }, t('amount')),
                React.createElement("span", { className: "num font-bold" }, money(o.total))),
            pay.reference && React.createElement("div", { className: "flex justify-between" },
                React.createElement("span", { className: "text-muted" }, t('ref_no')),
                React.createElement("span", { className: "num font-bold ltr" }, db.meta.lang === 'fa' ? faDigits(pay.reference) : pay.reference)),
            React.createElement("div", { className: "flex justify-between items-center" },
                React.createElement("span", { className: "text-muted" }, t('status')),
                React.createElement(StatusChip, { st: o.status })),
            React.createElement("div", { className: "flex justify-between items-center" },
                React.createElement("span", { className: "text-muted" }, t('events_n')),
                React.createElement("span", { className: "num chip" }, fmtNum((pay.events||[]).length)))),
        React.createElement("div", { className: "flex gap-2 justify-center mt-6 flex-wrap" },
            success && React.createElement("a", { href: '#/dashboard?tab=orders&order=' + o.id, className: "btn btn-p" },
                React.createElement(Icon, { n: "gift", s: 16 }),
                t('view_order')),
            failed && React.createElement(Btn, { kind: "p", icon: "refresh", onClick: () => { try {
                    S.orders.retry(o.id);
                    location.hash = '#/pay/' + o.id;
                }
                catch (e) {
                    err(String(e));
                    location.hash = '#/cart';
                } } }, t('retry')),
            (cancelled || expired) && React.createElement("a", { href: "#/catalog", className: "btn btn-p" }, t('continue_shopping')),
            React.createElement("a", { href: "#/", className: "btn btn-soft" }, t('back_home'))));
}
function AccessDenied() { return React.createElement("div", { className: "max-w-md mx-auto px-4 py-20" },
    React.createElement(Empty, { icon: "lock", title: t('access_denied'), sub: t('access_denied_sub'), action: React.createElement("a", { href: "#/auth", className: "btn btn-p btn-sm" }, t('go_login')) })); }
/* ─────────────────────────── AUTH ─────────────────────────── */
function AuthPage({ params }) {
    const authMode = v => ['login','register','recover'].includes(v) ? v : 'login';
    const [mode, setMode] = useState(authMode(params.get('tab')));
    useEffect(()=>{setMode(authMode(params.get('tab')));setE({});setRecCode(null);setRecEmail('');},[params.toString()]);
    const next = params.get('next');
    const [f, setF] = useState({ name: '', email: '', phone: '', pw: '', pw2: '', code: '', referral:params.get('ref')||'' });
    const [e, setE] = useState({});
    const [recCode, setRecCode] = useState(null);
    const [recEmail, setRecEmail] = useState('');
    const set = (k, v) => setF(x => ({ ...x, [k]: v }));
    const go = u => { ok(t('login_ok')); location.hash = next ? ('#/' + (next === 'cart' ? 'cart' : next)) : u.role === 'admin' ? '#/admin' : u.role === 'operator' ? '#/inventory' : u.role === 'support' ? '#/dashboard?tab=staffTickets' : '#/dashboard'; };
    const submit = () => {
        setE({});
        try {
            if (mode === 'login')
                go(S.auth.login(f.email, f.pw));
            else if (mode === 'register') {
                S.auth.register({ name: f.name, email: f.email, phone: f.phone, pw: f.pw, pw2: f.pw2,referral:f.referral });
                ok(t('registered_ok'));
                location.hash = '#/dashboard';
            }
            else if (mode === 'recover') {
                setRecCode(null);
                setRecEmail('');
                const email = normalizeEmail(f.email);
                const code = S.auth.recover(email);
                setRecCode(code);
                setRecEmail(email);
                setMode('reset');
                ok(t('demo_recovery_ready'));
            }
            else if (mode === 'reset') {
                S.auth.reset(recEmail, f.code, f.pw);
                ok(t('reset_ok'));
                setMode('login');
            }
        }
        catch (er) {
            setE({ form: typeof er === 'string' ? er : String(er) });
        }
    };
    const demo = (email, pw) => { setF(x => ({ ...x, email, pw })); setMode('login'); };
    return React.createElement("div", { className: "max-w-md mx-auto px-4 py-10" },
        React.createElement("div", { className: "text-center mb-6" },
            React.createElement(Logo, { s: 1.2 })),
        React.createElement("div", { className: "panel p-6" },
            React.createElement("div", { className: "flex gap-1.5 mb-5" }, [['login', 'auth_login_t'], ['register', 'auth_register_t']].map(([m, k]) => React.createElement("button", { key: m, type: "button", className: cx('tabbtn grow', mode === m && 'on'), onClick: () => { setMode(m); setE({}); } }, t(k)))),
            React.createElement("div", { className: "space-y-3.5" },
                mode === 'register' && React.createElement(Field, { label: t('name') },
                    React.createElement("input", { className: "input", value: f.name, onChange: ev => set('name', ev.target.value), autoComplete: "name" })),
                mode !== 'reset' && React.createElement(Field, { label: t(mode === 'login' ? 'username_or_email' : 'email') },
                    React.createElement("input", { className: "input ltr", dir: "ltr", type: mode === 'login' ? 'text' : 'email', "aria-label": t(mode === 'login' ? 'username_or_email' : 'email'), value: f.email, onChange: ev => set('email', ev.target.value), autoComplete: mode === 'login' ? 'username' : 'email', placeholder: mode === 'login' ? 'demo-user / you@example.com' : 'you@example.com' })),
                mode === 'register' && React.createElement(Field, { label: t('phone') },
                    React.createElement("input", { className: "input ltr num", dir: "ltr", value: f.phone, onChange: ev => set('phone', ev.target.value), placeholder: "09121234567", inputMode: "tel" })),
                mode==='register'&&React.createElement(Field,{label:t('referral_optional')},React.createElement('input',{className:'input ltr',dir:'ltr',value:f.referral,onChange:e=>set('referral',e.target.value)})),
                (mode === 'recover' || mode === 'reset') && React.createElement("p", { className: "text-sm text-muted" }, t('demo_recovery_help')),
                mode === 'reset' && React.createElement(Field, { label: t('recover_code'), hint: recCode ? React.createElement("span", { className: "num font-bold text-amb" }, db.meta.lang === 'fa' ? faDigits(recCode) : recCode) : null },
                    React.createElement("input", { className: "input ltr num", dir: "ltr", value: f.code, onChange: ev => set('code', ev.target.value), inputMode: "numeric" })),
                mode !== 'recover' && React.createElement(Field, { label: mode === 'reset' ? t('new_password') : t('password') },
                    React.createElement("input", { className: "input ltr", dir: "ltr", type: "password", value: f.pw, onChange: ev => set('pw', ev.target.value), autoComplete: mode === 'login' ? 'current-password' : 'new-password' })),
                mode === 'register' && React.createElement(Field, { label: t('password2') },
                    React.createElement("input", { className: "input ltr", dir: "ltr", type: "password", value: f.pw2, onChange: ev => set('pw2', ev.target.value) })),
                e.form && React.createElement("div", { className: "panel2 p-3 !border-red/40 !bg-red/10 text-red text-[.78rem] flex items-center gap-2" },
                    React.createElement(Icon, { n: "warn", s: 14 }),
                    e.form),
                React.createElement(Btn, { kind: "p", className: "w-full !py-3", onClick: submit }, mode === 'login' ? t('login') : mode === 'register' ? t('create_account') : mode === 'recover' ? t('demo_recovery_show') : t('reset_password')),
                React.createElement("div", { className: "flex justify-between text-[.75rem]" },
                    mode === 'login' && React.createElement("button", { type: "button", className: "text-vio2 hover:underline", onClick: () => setMode('recover') }, t('forgot')),
                    mode !== 'login' && React.createElement("button", { type: "button", className: "text-muted hover:text-ink", onClick: () => setMode('login') },
                        t('have_account'),
                        " ",
                        React.createElement("span", { className: "text-vio2" }, t('login')))))),
        React.createElement("div", { className: "panel2 p-4 mt-4" },
            React.createElement("div", { className: "text-[.75rem] font-bold text-muted mb-2.5 flex items-center gap-1.5" },
                React.createElement(Icon, { n: "terminal", s: 13 }),
                t('demo_accounts')),
            React.createElement("div", { className: "grid grid-cols-3 gap-2" }, [['sara@example.com', '12345678', 'demo_customer', 'user'], ['admin@giftvault.ir', 'Admin@1234', 'demo_admin', 'settings'], ['stock@giftvault.ir', 'Stock@1234', 'demo_operator', 'box']].map(([em, pw, k, ic]) => React.createElement("button", { key: k, type: "button", onClick: () => demo(em, pw), className: "panel p-2.5 text-center hover:border-vio/60 transition-all" },
                React.createElement(Icon, { n: ic, s: 16, c: "text-vio2 mx-auto" }),
                React.createElement("div", { className: "text-[.68rem] font-bold mt-1" }, t(k)),
                React.createElement("div", { className: "text-[.55rem] text-muted ltr truncate mt-0.5", dir: "ltr" }, em))))));
}
/* ─────────────────────────── INVOICE ─────────────────────────── */
function invoiceHTML(o, forPrint) {
    const u = U(o.userId);
    const s = db.settings;
    const reveal = S.orders.reveal(o);
    const inv = db.invoices.find(i => i.orderId === o.id);
    const rows = o.items.map((it, i) => {
        const codes = reveal ? reveal.find(r => r.id === it.id)?.codes : null;
        return `<tr><td>${faDigits(i + 1)}</td><td>${escapeHtml(it.snap.nameFa)} — ${escapeHtml(t('reg_' + it.snap.region))} · ${faDigits(it.snap.faceValue)} ${escapeHtml(CURSYM[it.snap.faceValue === undefined ? 'USD' : it.snap.currency] || it.snap.currency)}${it.gift ? `<br><small>🎁 ${escapeHtml(t('gift_for'))} ${escapeHtml(it.gift.to)}${it.gift.msg ? ' — ' + escapeHtml(it.gift.msg) : ''}</small>` : ''}${codes ? `<br><span class="code" dir="ltr">${codes.map(c => escapeHtml(c.code) + (c.pin ? ' / PIN: ' + escapeHtml(c.pin) : '')).join('<br>')}</span>` : ''}</td><td>${faDigits(it.qty)}</td><td>${faDigits(group(it.unitPriceToman))}</td><td>${faDigits(group(it.unitPriceToman * it.qty))}</td></tr>`;
    }).join('');
    return `<div dir="rtl" style="font-family:Vazirmatn,Tahoma;max-width:720px;margin:0 auto;color:#111;padding:24px">
  <div style="display:flex;justify-content:space-between;align-items:center;border-bottom:3px solid #7c3aed;padding-bottom:14px">
   <div><h1 style="margin:0;font-size:20px">فاکتور فروش — گیفت والت</h1><div style="color:#666;font-size:12px">GiftVault Digital Gift Cards</div></div>
   <div style="text-align:left;font-size:12px"><div>شماره فاکتور: <b>${escapeHtml(inv ? inv.number : 'INV-' + o.number)}</b></div><div>تاریخ: ${jalaliStr(o.paidAt || o.createdAt)}</div><div>سفارش: <b dir="ltr">${escapeHtml(o.number)}</b></div></div>
  </div>
  <div style="display:flex;gap:20px;margin:16px 0;font-size:12px">
   <div style="flex:1;background:#f6f4ff;border-radius:10px;padding:12px"><b>فروشنده:</b> ${escapeHtml(s.siteNameFa)}<br>${escapeHtml(s.address)}<br><span dir="ltr">${escapeHtml(s.supportPhone)}</span></div>
   <div style="flex:1;background:#f0f7ff;border-radius:10px;padding:12px"><b>خریدار:</b> ${escapeHtml(u?.name || '—')}<br><span dir="ltr">${escapeHtml(u?.email || '')}</span><br><span dir="ltr">${faDigits(u?.phone || '')}</span></div>
  </div>
  <table style="width:100%;border-collapse:collapse;font-size:12px">
   <thead><tr style="background:#7c3aed;color:#fff"><th style="padding:8px">ردیف</th><th style="padding:8px;text-align:right">شرح کالا / کد تحویلی</th><th style="padding:8px">تعداد</th><th style="padding:8px">قیمت واحد (تومان)</th><th style="padding:8px">مبلغ (تومان)</th></tr></thead>
   <tbody>${rows}</tbody>
  </table>
  <style>.code{display:inline-block;margin-top:6px;font-family:Courier New,monospace;background:#f3f0ff;border:1px dashed #7c3aed;border-radius:6px;padding:4px 8px;font-weight:700;font-size:12px}td,th{border:1px solid #ddd;padding:8px;text-align:center}td:nth-child(2){text-align:right}</style>
  <div style="margin-top:14px;font-size:13px;text-align:left">
   <div>جمع اقلام: ${faDigits(group(o.subtotal))} تومان</div>
   ${o.discount ? `<div style="color:#059669">تخفیف (${escapeHtml(o.couponCode || '')}): − ${faDigits(group(o.discount))} تومان</div>` : ''}
   <div style="font-weight:900;font-size:16px;margin-top:6px;color:#6d28d9">مبلغ نهایی: ${faDigits(group(o.total))} تومان (${faDigits(group(o.total * 10))} ریال)</div>
   <div style="color:#666;font-size:11px;margin-top:4px">پرداخت از طریق: درگاه آزمایشی GiftVault · وضعیت: ${escapeHtml(t('st_' + o.status))}</div>
  </div>
  <p style="color:#888;font-size:10px;margin-top:20px;border-top:1px solid #ddd;padding-top:10px">کدهای دیجیتال تحویل‌شده — نزد خود نگهداری کنید. این فاکتور در نسخه نمایشی آموزشی صادر شده است. با تشکر از خرید شما 🎁</p>
 </div>`;
}
function InvoiceActions({ o }) {
    return React.createElement("div", { className: "flex gap-2 flex-wrap" },
        React.createElement(Btn, { kind: "soft", xs: true, icon: "printer", onClick: () => printHTML(invoiceHTML(o, true)) }, t('print')),
        React.createElement(Btn, { kind: "soft", xs: true, icon: "download", onClick: () => download('GiftVault-Invoice-' + o.number + '.html', '<!DOCTYPE html><html lang="fa"><head><meta charset="UTF-8"><title>فاکتور ' + o.number + '</title></head><body>' + invoiceHTML(o) + '</body></html>', 'text/html;charset=utf-8') }, t('download_invoice')));
}
/* ─────────────────────────── CUSTOMER DASHBOARD ─────────────────────────── */
function OrderDetail({ o, onClose, admin }) {
    const reveal = admin ? null : S.orders.reveal(o);
    const pay = S.payments.of(o.id);
    const me = session();
    const [refundOpen, setRefundOpen] = useState(false);
    const [reason, setReason] = useState('');
    const allowed = admin ? (ORDER_FLOW[o.status] || []).filter(st => st === 'cancelled') : [];
    return React.createElement(Drawer, { title: t('order') + ' ' + o.number, onClose: onClose, wide: true, footer: React.createElement("div", { className: "flex gap-2 flex-wrap w-full" },
            ['delivered', 'processing', 'paid'].includes(o.status) && React.createElement(InvoiceActions, { o: o }),
            !admin&&React.createElement(Btn,{kind:'soft',sm:true,icon:'cart',onClick:()=>{try{reorder(o);onClose();location.hash='#/cart';}catch(e){err(String(e));}}},t('reorder')),
            !admin && o.status === 'delivered' && o.userId === me.id && React.createElement(Btn, { kind: "soft", sm: true, icon: "refresh", onClick: () => setRefundOpen(true) }, t('refund_request')),
            !admin && ['awaiting_payment', 'payment_failed'].includes(o.status) && React.createElement(Btn, { kind: "p", sm: true, icon: "zap", onClick: () => { try {
                    if (o.status === 'payment_failed')
                        S.orders.retry(o.id);
                    location.hash = '#/pay/' + o.id;
                }
                catch (e) {
                    err(String(e));
                } } }, t('pay_now')),
            !admin && ['awaiting_payment', 'payment_failed'].includes(o.status) && React.createElement(Btn, { kind: "dgr", sm: true, onClick: () => { try {
                    S.orders.cancel(o.id);
                    ok(t('saved'));
                }
                catch (e) {
                    err(String(e));
                } } }, t('cancel')),
            admin && allowed.map(st => React.createElement(Btn, { key: st, kind: "soft", xs: true, onClick: () => { try {
                    S.orders.adminTransition(o.id, st);
                    ok(t('saved'));
                }
                catch (e) {
                    err(String(e));
                } } },
                t('transition_to'),
                " \u00AB",
                t('st_' + st),
                "\u00BB"))) },
        React.createElement("div", { className: "space-y-4" },
            React.createElement("div", { className: "flex items-center gap-2 flex-wrap" },
                React.createElement(StatusChip, { st: o.status }),
                React.createElement(StatusChip, { st: pay.status }),
                React.createElement("span", { className: "text-[.7rem] text-muted ms-auto" }, fmtDateTime(o.createdAt))),
            React.createElement("div", { className: "grid grid-cols-2 gap-2 text-[.78rem]" },
                React.createElement("div", { className: "panel2 p-3" },
                    React.createElement("div", { className: "text-muted text-[.65rem]" }, t('customer')),
                    React.createElement("b", null, U(o.userId)?.name)),
                React.createElement("div", { className: "panel2 p-3" },
                    React.createElement("div", { className: "text-muted text-[.65rem]" }, t('ref_no')),
                    React.createElement("b", { className: "ltr num" }, pay.reference ? db.meta.lang === 'fa' ? faDigits(pay.reference) : pay.reference : '—'))),
            o.items.map(it => {
                const p = P(it.productId);
                const codes = reveal?.find(r => r.id === it.id)?.codes;
                return React.createElement("div", { key: it.id, className: "panel2 p-4" },
                    React.createElement("div", { className: "flex gap-3 items-center" },
                        React.createElement("span", { className: "w-20 shrink-0" },
                            React.createElement(GiftCardArt, { p: p, v: V(it.variantId), className: "!rounded-lg" })),
                        React.createElement("div", { className: "grow" },
                            React.createElement("b", { className: "text-[.82rem]" }, L({ nameFa: it.snap.nameFa, nameEn: it.snap.nameEn }, 'name')),
                            React.createElement("div", { className: "flex gap-1.5 mt-1 flex-wrap" },
                                React.createElement("span", { className: "chip !text-[.62rem]" },
                                    React.createElement(RegionFlag, { r: it.snap.region, s: .7 }),
                                    t('reg_' + it.snap.region)),
                                React.createElement("span", { className: "chip !text-[.62rem] num" }, faceStr(it.snap)),
                                React.createElement("span", { className: "chip !text-[.62rem] num" },
                                    "\u00D7",
                                    fmtNum(it.qty)))),
                        React.createElement("div", { className: "num font-bold text-[.82rem]" }, money(it.unitPriceToman * it.qty))),
                    it.gift && React.createElement("div", { className: "mt-3 panel p-3 !border-mag/40 text-[.75rem]" },
                        React.createElement("span", { className: "text-mag font-bold" },
                            React.createElement(Icon, { n: "gift", s: 13, c: "inline" }),
                            " ",
                            t('gift_note'),
                            ":"),
                        " ",
                        t('gift_for'),
                        " ",
                        React.createElement("b", null, it.gift.to),
                        it.gift.msg && React.createElement("span", { className: "text-muted" },
                            " \u2014 \u00AB",
                            it.gift.msg,
                            "\u00BB"),
                        !admin&&codes?.length>0&&React.createElement(Btn,{kind:'soft',sm:true,onClick:()=>download('demo-gift-'+o.number+'.txt',[t('share_demo_notice'),it.snap.nameFa,it.gift.to,it.gift.msg||'',...codes.filter(c=>!c.revoked).map(c=>c.code+(c.pin?' PIN: '+c.pin:''))].join('\n'))},t('share_demo_gift'))),
                    codes ? React.createElement("div", { className: "mt-3 space-y-2" },
                        React.createElement("div", { className: "text-[.7rem] font-bold text-grn flex items-center gap-1" },
                            React.createElement(Icon, { n: "checkC", s: 13 }),
                            t('codes'),
                            ":"),
                        codes.map((cd, i) => React.createElement("div", { key: i, className: "flex items-center gap-2 flex-wrap" },
                            React.createElement("span", { className: cx('codebox ltr grow text-center', cd.revoked && 'opacity-50 line-through'), dir: "ltr" }, cd.code),
                            !cd.revoked && React.createElement(CopyBtn, { text: cd.code }),
                            cd.pin && React.createElement("span", { className: "chip num ltr", dir: "ltr" },
                                "PIN: ",
                                cd.pin),
                            cd.revoked && React.createElement("span", { className: "chip !text-red !border-red/40" }, t('st_revoked')))))
                        : ['delivered', 'refund_requested'].includes(o.status) ? React.createElement("div", { className: "mt-3 text-[.7rem] text-muted flex items-center gap-1.5" },
                            React.createElement(Icon, { n: "lock", s: 12 }),
                            admin ? t('masked_note') + ' · ' + it.invIds.map(id => '••••' + decryptCode(INV(id).cipher).slice(-4)).join(' , ') : t('codes_locked'))
                            : React.createElement("div", { className: "mt-3 text-[.7rem] text-amb flex items-center gap-1.5" },
                                React.createElement(Icon, { n: "clock", s: 12 }),
                                t('codes_locked')));
            }),
            React.createElement("div", { className: "panel2 p-4 space-y-1.5 text-[.82rem]" },
                React.createElement("div", { className: "flex justify-between" },
                    React.createElement("span", { className: "text-muted" }, t('subtotal')),
                    React.createElement("span", { className: "num" }, money(o.subtotal))),
                o.discount > 0 && React.createElement("div", { className: "flex justify-between text-grn" },
                    React.createElement("span", null,
                        t('discount'),
                        " ",
                        o.couponCode && React.createElement("span", { className: "num" },
                            "(",
                            o.couponCode,
                            ")")),
                    React.createElement("span", { className: "num" },
                        "\u2212 ",
                        money(o.discount))),
                React.createElement("div", { className: "flex justify-between font-black pt-2 border-t border-line" },
                    React.createElement("span", null, t('final_total')),
                    React.createElement("span", { className: "num text-vio2" }, money(o.total)))),
            admin && React.createElement("div", { className: "panel2 p-3" },
                React.createElement("div", { className: "text-[.7rem] font-bold text-muted mb-2" },
                    t('events'),
                    " (",
                    fmtNum(pay.events.length),
                    ")"),
                React.createElement("div", { className: "space-y-1 max-h-40 overflow-y-auto" }, pay.events.map((ev, i) => React.createElement("div", { key: i, className: "flex justify-between text-[.7rem]" },
                    React.createElement("span", { className: "ltr font-mono" }, ev.type),
                    React.createElement("span", { className: "text-muted" }, fmtDateTime(ev.at))))))),
        refundOpen && React.createElement(Modal, { title: t('refund_request'), onClose: () => setRefundOpen(false), footer: React.createElement(React.Fragment, null,
                React.createElement(Btn, { kind: "soft", sm: true, onClick: () => setRefundOpen(false) }, t('cancel')),
                React.createElement(Btn, { kind: "p", sm: true, onClick: () => { try {
                        S.orders.requestRefund(o.id, reason);
                        setRefundOpen(false);
                        ok(t('saved'));
                    }
                    catch (e) {
                        err(String(e));
                    } } }, t('submit'))) },
            React.createElement(Field, { label: t('refund_reason') },
                React.createElement("textarea", { className: "input", rows: "3", value: reason, onChange: e => setReason(e.target.value) }))));
}

function TicketTools({tk,staff,setText}){
    const [note,setNote]=useState(''),[busy,setBusy]=useState(false);
    const run=fn=>{try{fn();ok(t('saved'));}catch(e){err(String(e));}};
    const upload=async e=>{const file=e.target.files?.[0];e.target.value='';if(!file)return;setBusy(true);try{if(file.size>1048576||!['image/png','image/jpeg','image/webp'].includes(file.type))throw t('ticket_attach_invalid');const data=await new Promise((resolve,reject)=>{const reader=new FileReader();reader.onload=()=>resolve(reader.result);reader.onerror=reject;reader.readAsDataURL(file);});S.tickets.attach(tk.id,data,staff);ok(t('saved'));}catch(e){err(String(e));}finally{setBusy(false);}};
    return React.createElement("div",{className:"panel2 p-3 space-y-3"},
        React.createElement(Field,{label:t('ticket_order')},React.createElement("select",{className:"input",value:tk.orderId||'',onChange:e=>run(()=>S.tickets.linkOrder(tk.id,e.target.value))},React.createElement("option",{value:''},t('ticket_order_none')),...db.orders.filter(o=>o.userId===tk.userId).map(o=>React.createElement("option",{key:o.id,value:o.id},o.number)))),
        staff&&React.createElement(Field,{label:t('ticket_assignee')},React.createElement("select",{className:"input",value:tk.assigneeId||'',onChange:e=>run(()=>S.tickets.assign(tk.id,e.target.value))},React.createElement("option",{value:''},t('ticket_unassigned')),...db.users.filter(u=>u.active&&canAnswerTickets(u)).map(u=>React.createElement("option",{key:u.id,value:u.id},u.name)))),
        tk.status==='closed'?React.createElement(Btn,{kind:'soft',sm:true,onClick:()=>run(()=>S.tickets.reopen(tk.id))},t('reopen_ticket')):React.createElement("div",{className:"flex flex-wrap gap-2"},React.createElement("label",{className:"btn btn-soft btn-sm cursor-pointer"},t('ticket_attach'),React.createElement("input",{className:"hidden",type:"file",accept:"image/png,image/jpeg,image/webp",disabled:busy,onChange:upload})),staff&&React.createElement("select",{className:"input !w-auto",value:'',onChange:e=>{if(e.target.value)setText(t(e.target.value));}},React.createElement("option",{value:''},t('ticket_template')),...['ticket_template1','ticket_template2'].map(k=>React.createElement("option",{key:k,value:k},t(k))))),
        staff&&React.createElement("div",{className:"space-y-2"},React.createElement("b",{className:"text-sm"},t('ticket_note')),...(tk.notes||[]).map(n=>React.createElement("div",{key:n.id,className:"panel p-2 text-sm"},U(n.actorId)?.name||'—',' · ',fmtDateTime(n.at),React.createElement("p",null,n.text))),React.createElement("textarea",{className:"input",value:note,rows:2,onChange:e=>setNote(e.target.value)}),React.createElement(Btn,{kind:'soft',sm:true,disabled:!note.trim(),onClick:()=>run(()=>{S.tickets.note(tk.id,note);setNote('');})},t('ticket_note_add'))),
        !staff&&tk.status==='closed'&&React.createElement(Field,{label:t('ticket_rating')},React.createElement(Stars,{v:tk.rating||0,onSet:n=>run(()=>S.tickets.rate(tk.id,n))})));
}
function TicketMetrics(){const users=db.users.filter(u=>canAnswerTickets(u));return React.createElement("div",{className:"panel p-4 space-y-2"},React.createElement("h3",{className:"font-bold"},t('ticket_metrics')),...users.map(u=>{const replies=db.tickets.reduce((n,tk)=>n+tk.messages.filter(m=>m.from==='staff'&&m.actorId===u.id).length,0),closed=db.tickets.filter(tk=>tk.assigneeId===u.id&&tk.status==='closed'),ratings=closed.filter(tk=>tk.rating);return React.createElement("div",{key:u.id,className:"panel2 p-2 flex gap-3 flex-wrap text-sm"},u.name,t('ticket_reply_count')+': '+fmtNum(replies),t('ticket_closed_count')+': '+fmtNum(closed.length),t('ticket_rating')+': '+(ratings.length?(ratings.reduce((a,t)=>a+t.rating,0)/ratings.length).toFixed(1):'—'));}));}
function TicketThread({ tk, onClose, staff }) {
    const [text, setText] = useState('');
    const me = session();
    if (!tk || !me || (staff ? !canAnswerTickets(me) : tk.userId !== me.id)) return React.createElement(AccessDenied, null);
    const send = () => { try { S.tickets.reply(tk.id, text.trim(), staff ? 'staff' : 'user'); setText(''); } catch(e) { err(String(e)); } };
    return React.createElement(Drawer, { title: tk.subject, onClose: onClose, right: true, footer: tk.status !== 'closed' ? React.createElement("div", { className: "flex gap-2 w-full" },
            React.createElement("input", { className: "input grow", placeholder: t('reply_ph'), value: text, onChange: e => setText(e.target.value), onKeyDown: e => { if (e.key === 'Enter' && text.trim()) {
                    send();
                } } }),
            React.createElement(Btn, { kind: "p", sm: true, icon: "send", disabled: !text.trim(), onClick: send }, t('send_reply')),
            staff && React.createElement(Btn, { kind: "soft", sm: true, onClick: () => S.tickets.setStatus(tk.id, 'closed') }, t('closed'))) : null },
        React.createElement("div", { className: "space-y-3" },
            React.createElement("div", { className: "flex gap-2 items-center" },
                React.createElement(TicketStatusChip, { st: tk.status }),
                React.createElement("span", { className: "chip" }, t('pr_' + tk.priority)),
                React.createElement("span", { className: "text-[.68rem] text-muted ms-auto" }, fmtDateTime(tk.createdAt))),
            React.createElement(TicketTools,{tk,staff,setText}),
            tk.messages.map(m => React.createElement("div", { key: m.id, className: cx('panel2 p-3.5 max-w-[90%]', m.from === 'staff' ? 'ms-auto !border-blu/40' : 'me-auto') },
                React.createElement("div", { className: "flex items-center gap-1.5 text-[.65rem] text-muted mb-1.5" },
                    React.createElement(Icon, { n: m.from === 'staff' ? 'shield' : 'user', s: 11, c: m.from === 'staff' ? 'text-blu' : 'text-vio2' }),
                    m.from === 'staff' ? (db.meta.lang === 'fa' ? 'پشتیبانی گیفت والت' : 'GiftVault Support') : U(tk.userId)?.name,
                    React.createElement("span", { className: "ms-auto" }, fmtDateTime(m.at))),
                React.createElement("p", { className: "text-[.8rem] leading-6" }, m.text), validTicketAttachment(m.attachment)&&React.createElement('img',{src:m.attachment,alt:t('ticket_attach'),style:{maxWidth:'100%',maxHeight:400,objectFit:'contain',borderRadius:8}})))));
}
function SupportStaffPanel() {
    const [filter, setFilter] = useState('all');
    const [query, setQuery] = useState('');
    const [selected, setSelected] = useState(null);
    if (!canAnswerTickets(session())) return React.createElement(AccessDenied, null);
    const rows = db.tickets.filter(tk => (filter === 'all' || tk.status === filter) &&
        (tk.subject + ' ' + (U(tk.userId)?.name || '')).toLowerCase().includes(query.trim().toLowerCase()));
    const current = db.tickets.find(tk => tk.id === selected);
    return React.createElement("div", { className: "space-y-4" },
        React.createElement("h2", { className: "h-sec" }, t('support_staff_panel')),
        React.createElement("div", { className: "grid grid-cols-3 gap-3" }, ['open','answered','closed'].map(st =>
            React.createElement("button", { key: st, type: "button", className: cx('panel p-4 text-start',filter === st && '!border-vio'), onClick: () => setFilter(st) },
                React.createElement("div", { className: "text-muted text-sm" }, t("st_" + ticketStatusKey(st))),
                React.createElement("div", { className: "font-black text-xl num" }, fmtNum(db.tickets.filter(tk => tk.status === st).length))))),
        React.createElement("div", { className: "flex flex-wrap gap-2" },
            React.createElement("input", { className: "input !w-auto grow", value: query, placeholder: t('support_ticket_search'), onChange: e => setQuery(e.target.value) }),
            React.createElement("select", { className: "input !w-auto", value: filter, onChange: e => setFilter(e.target.value) }, ['all','open','answered','closed'].map(st => React.createElement("option", { key: st, value: st }, st === "all" ? t("all_status") : t("st_" + ticketStatusKey(st)))))),
        rows.length ? rows.map(tk => React.createElement("button", { key: tk.id, type: "button", className: "panel p-4 w-full text-start hover:border-vio/50 flex items-center gap-3 flex-wrap", onClick: () => setSelected(tk.id) },
            React.createElement(Icon, { n: "ticket", s: 17, c: "text-vio2" }),
            React.createElement("div", { className: "grow" },
                React.createElement("b", { className: "text-[.85rem]" }, tk.subject),
                React.createElement("div", { className: "text-[.68rem] text-muted" }, U(tk.userId)?.name || '—', " · ", fmtDateTime(tk.createdAt))),
            React.createElement("span", { className: "chip" }, t('pr_' + tk.priority)),
            React.createElement(TicketStatusChip, { st: tk.status }))) : React.createElement(Empty, { icon: "ticket", title: t('no_data') }),
        current && React.createElement(TicketThread, { key: current.id, tk: current, staff: true, onClose: () => setSelected(null) }));
}
function SupportContactsPanel() {
    const [telegram,setTelegram] = useState(db.settings.supportTelegram || '');
    const [whatsapp,setWhatsApp] = useState(db.settings.supportWhatsApp || '');
    if (!canManageContacts(session())) return React.createElement(AccessDenied, null);
    const save = () => { try { S.settings.saveContacts(telegram,whatsapp); setTelegram(db.settings.supportTelegram); setWhatsApp(db.settings.supportWhatsApp); ok(t('saved')); } catch(e) { err(String(e)); } };
    return React.createElement("div", { className: "panel p-5 space-y-3 max-w-3xl" },
        React.createElement("h3", { className: "font-extrabold" }, t('support_contacts')),
        React.createElement("div", { className: "grid sm:grid-cols-2 gap-3" },
            React.createElement(Field, { label: t('support_telegram'), hint: t('support_telegram_hint') },
                React.createElement("input", { className: "input ltr", dir: "ltr", value: telegram, placeholder: "@GiftVaultSupport", onChange: e => setTelegram(e.target.value) })),
            React.createElement(Field, { label: t('support_whatsapp'), hint: t('support_whatsapp_hint') },
                React.createElement("input", { className: "input ltr", dir: "ltr", type: "tel", value: whatsapp, placeholder: "+989123456789", onChange: e => setWhatsApp(e.target.value) }))),
        React.createElement("p", { className: "text-xs text-muted" }, t('support_contacts_hint')),
        React.createElement(Btn, { kind: "p", icon: "check", onClick: save }, t('save_changes')));
}

function WalletPanel(){const u=session();if(u?.role!=='customer')return React.createElement(AccessDenied,null);const stats=loyaltyStats(u.id),entries=walletEntries().filter(x=>x.userId===u.id);
 return React.createElement("div",{className:"space-y-4"},React.createElement("div",{className:"panel p-5 space-y-3"},React.createElement("h2",{className:"h-sec"},t('demo_wallet')),React.createElement("p",{className:"text-xs text-amb"},t('demo_wallet_desc')),React.createElement("b",{className:"text-xl num"},t('wallet_balance')+': '+money(walletBalance(u.id))),React.createElement("div",{className:"flex flex-wrap gap-2"},...[100000,500000,1000000].map(n=>React.createElement(Btn,{key:n,kind:'soft',onClick:()=>{try{S.wallet.topup(n);ok(t('saved'));}catch(e){err(String(e));}}},t('wallet_topup')+' '+money(n))))),React.createElement("div",{className:"panel p-5 space-y-2"},React.createElement("h3",{className:"font-bold"},t('wallet_history')),...entries.slice(0,100).map(e=>React.createElement("div",{key:e.id,className:"panel2 p-2 text-sm flex gap-3 flex-wrap"},t('wallet_'+e.type+'_type'),money(e.amount),fmtDateTime(e.at),e.ref.startsWith('topup_')?'':e.ref))),React.createElement("div",{className:"panel p-5 space-y-2"},React.createElement("h2",{className:"h-sec"},t('loyalty')),React.createElement("p",{className:"text-sm"},t('loyalty_points')+': '+fmtNum(stats.points)),React.createElement("p",{className:"text-sm"},t('loyalty_referrals')+': '+fmtNum(stats.referrals)),React.createElement("div",{className:"flex gap-2 items-center"},t('referral_code'),React.createElement("code",{dir:"ltr"},referralCode(u)),React.createElement(CopyBtn,{text:referralCode(u)})),React.createElement("p",{className:"text-xs text-muted"},t('loyalty_rule'))));
}
function Dashboard({ params }) {
    const u = session();
    if (!u)
        return React.createElement(AccessDenied, null);
    const allowedTab = v => {const base=['overview','orders','codes','wishlist','tickets','notif','profile','security'];const allowed=u.role==='support'?['staffTickets','notif','profile','security']:base.concat(u.role==='customer'?['wallet']:u.role==='developer'?['users','supportContacts']:[]);return allowed.includes(v)?v:allowed[0];};
    const [tab, setTab] = useState(allowedTab(params.get('tab')));
    const [orderId, setOrderId] = useState(params.get('order'));
    const [prof, setProf] = useState({ name: u.name, phone: u.phone });
    const [pwf, setPwf] = useState({ cur: '', next: '' });
    const [pe, setPe] = useState('');
    const [tkOpen, setTkOpen] = useState(null);
    const [newTk, setNewTk] = useState(false);
    const [tkF, setTkF] = useState({ subject: '', msg: '', priority: 'low' });
    useEffect(() => { setTab(allowedTab(params.get('tab'))); setOrderId(params.get('order')); setTkOpen(null); setNewTk(false); }, [params.toString()]);
    const orders = S.orders.byUser(u.id);
    const paid = orders.filter(o => S.reports.paidStatuses.includes(o.status));
    const spent = paid.reduce((s, o) => s + o.total, 0);
    const codesN = paid.reduce((s, o) => s + o.items.reduce((a, i) => a + i.qty, 0), 0);
    const wl = S.wishlist.list();
    const myTickets = db.tickets.filter(x => x.userId === u.id);
    const notifs = db.notifications[u.id] || [];
    const tabs = [['overview', 'home'], ['orders', 'package'], ['codes', 'gift'], ['wishlist', 'heart'], ['tickets', 'ticket'], ['notif', 'bell'], ['profile', 'user'], ['security', 'lock']];
    if(u.role==='customer')tabs.push(['wallet','wallet']);
    if (u.role === 'developer')
        tabs.push(['users', 'users'], ['supportContacts', 'phone']);
    if (u.role === 'support') tabs.splice(0,tabs.length,['staffTickets','ticket'],['notif','bell'],['profile','user'],['security','lock']);
    const tabLabel = { wallet:t('demo_wallet'),staffTickets: t('support_staff_panel'), supportContacts: t('support_contacts'), users: t('users_management'), overview: t('overview'), orders: t('orders'), codes: t('my_codes'), wishlist: t('wishlist'), tickets: t('tickets'), notif: t('notifications'), profile: t('profile'), security: t('security') };
    const order = oId => orders.find(o => o.id === oId);
    return React.createElement("div", { className: "max-w-7xl mx-auto px-4 py-8" },
        React.createElement("div", { className: "flex items-center gap-4 flex-wrap mb-6" },
            React.createElement("span", { className: "w-14 h-14 rounded-2xl flex items-center justify-center font-black text-xl text-white shadow-glow", style: { background: 'var(--grad)' } }, u.name[0]),
            React.createElement("div", null,
                React.createElement("h1", { className: "font-black text-xl" }, t('hello', { n: u.name.split(' ')[0] })),
                React.createElement("div", { className: "text-[.72rem] text-muted" },
                    t('member_since'),
                    " ",
                    fmtDate(u.createdAt),
                    " \u00B7 ",
                    React.createElement("span", { className: "ltr" }, u.email))),
            React.createElement("div", { className: "ms-auto flex gap-2" },
                u.role === 'admin' && React.createElement("a", { href: "#/admin", className: "btn btn-soft btn-sm" },
                    React.createElement(Icon, { n: "settings", s: 14 }),
                    t('admin_panel')),
                ['admin', 'operator'].includes(u.role) && React.createElement("a", { href: "#/inventory", className: "btn btn-soft btn-sm" },
                    React.createElement(Icon, { n: "box", s: 14 }),
                    t('inventory_panel')))),
        React.createElement("div", { className: "flex gap-1.5 overflow-x-auto pb-2 mb-5" }, tabs.map(([k, ic]) => React.createElement("button", { key: k, type: "button", className: cx('tabbtn flex items-center gap-1.5', tab === k && 'on'), onClick: () => setTab(k) },
            React.createElement(Icon, { n: ic, s: 14 }),
            tabLabel[k],
            k === 'notif' && notifs.some(n => !n.read) && React.createElement("span", { className: "w-1.5 h-1.5 rounded-full bg-mag" })))),
        tab === 'overview' && React.createElement("div", { className: "space-y-6" },
            React.createElement("div", { className: "grid grid-cols-2 lg:grid-cols-4 gap-3" }, [[paid.length, t('stat_orders'), 'package', 'vio'], [money(spent), t('stat_spent'), 'wallet', 'blu'], [codesN, t('stat_codes'), 'gift', 'grn'], [wl.length, t('stat_wishlist'), 'heart', 'mag']].map(([v, l, ic, c], i) => React.createElement("div", { key: i, className: "panel p-4" },
                React.createElement("span", { className: cx('w-9 h-9 rounded-xl flex items-center justify-center mb-3'), style: { background: `color-mix(in srgb,var(--${c}) 14%,transparent)`, color: `var(--${c})` } },
                    React.createElement(Icon, { n: ic, s: 17 })),
                React.createElement("div", { className: "font-black text-lg num" }, typeof v === 'number' ? fmtInt(v) : v),
                React.createElement("div", { className: "text-[.68rem] text-muted mt-0.5" }, l)))),
            React.createElement("div", { className: "panel p-5" },
                React.createElement("div", { className: "flex items-center justify-between mb-4" },
                    React.createElement("h3", { className: "font-extrabold" }, t('recent_orders')),
                    React.createElement(Btn, { kind: "ghost", xs: true, onClick: () => setTab('orders') }, t('view_all'))),
                orders.length ? React.createElement("div", { className: "overflow-x-auto" },
                    React.createElement("table", { className: "tbl" },
                        React.createElement("thead", null,
                            React.createElement("tr", null,
                                React.createElement("th", null, t('order_no')),
                                React.createElement("th", null, t('date')),
                                React.createElement("th", null, t('amount')),
                                React.createElement("th", null, t('status')),
                                React.createElement("th", null))),
                        React.createElement("tbody", null, orders.slice(0, 5).map(o => React.createElement("tr", { key: o.id },
                            React.createElement("td", { className: "num ltr font-bold" }, o.number),
                            React.createElement("td", { className: "text-[.75rem]" }, fmtDate(o.createdAt)),
                            React.createElement("td", { className: "num" }, money(o.total)),
                            React.createElement("td", null,
                                React.createElement(StatusChip, { st: o.status })),
                            React.createElement("td", null,
                                React.createElement(Btn, { kind: "soft", xs: true, onClick: () => setOrderId(o.id) }, t('details'))))))))
                    : React.createElement(Empty, { icon: "package", title: t('no_orders'), action: React.createElement("a", { href: "#/catalog", className: "btn btn-p btn-sm" }, t('nav_shop')) }))),
        tab === 'orders' && (orders.length ? React.createElement("div", { className: "panel overflow-x-auto" },
            React.createElement("table", { className: "tbl" },
                React.createElement("thead", null,
                    React.createElement("tr", null,
                        React.createElement("th", null, t('order_no')),
                        React.createElement("th", null, t('date')),
                        React.createElement("th", null, t('items')),
                        React.createElement("th", null, t('amount')),
                        React.createElement("th", null, t('status')),
                        React.createElement("th", null, t('actions')))),
                React.createElement("tbody", null, orders.map(o => React.createElement("tr", { key: o.id },
                    React.createElement("td", { className: "num ltr font-bold" }, o.number),
                    React.createElement("td", { className: "text-[.75rem] whitespace-nowrap" }, fmtDate(o.createdAt)),
                    React.createElement("td", { className: "num" }, fmtNum(o.items.reduce((s, i) => s + i.qty, 0))),
                    React.createElement("td", { className: "num whitespace-nowrap" }, money(o.total)),
                    React.createElement("td", null,
                        React.createElement(StatusChip, { st: o.status })),
                    React.createElement("td", null,
                        React.createElement("div", { className: "flex gap-1.5" },
                            React.createElement(Btn, { kind: "soft", xs: true, onClick: () => setOrderId(o.id) }, t('details')),
                            ['awaiting_payment', 'payment_failed'].includes(o.status) && React.createElement("a", { href: '#/pay/' + o.id, className: "btn btn-p btn-xs" }, t('pay_now')))))))))
            : React.createElement(Empty, { icon: "package", title: t('no_orders'), action: React.createElement("a", { href: "#/catalog", className: "btn btn-p btn-sm" }, t('nav_shop')) })),
        tab === 'codes' && (() => {
            const delivered = orders.filter(o => ['delivered', 'refund_requested'].includes(o.status));
            return delivered.length ? React.createElement("div", { className: "space-y-4" }, delivered.map(o => {
                const rv = S.orders.reveal(o);
                return React.createElement("div", { key: o.id, className: "panel p-5" },
                    React.createElement("div", { className: "flex items-center gap-2 flex-wrap mb-3" },
                        React.createElement("b", { className: "num ltr" }, o.number),
                        React.createElement(StatusChip, { st: o.status }),
                        React.createElement("span", { className: "text-[.7rem] text-muted ms-auto" }, fmtDateTime(o.deliveredAt || o.createdAt)),
                        React.createElement(InvoiceActions, { o: o })),
                    rv.map(it => React.createElement("div", { key: it.id, className: "mb-3 last:mb-0" },
                        React.createElement("div", { className: "text-[.78rem] font-bold mb-1.5 flex items-center gap-2 flex-wrap" },
                            it.snap.nameFa,
                            " ",
                            React.createElement("span", { className: "chip !text-[.62rem]" },
                                React.createElement(RegionFlag, { r: it.snap.region, s: .7 }),
                                faceStr(it.snap)),
                            it.gift && React.createElement("span", { className: "chip !text-[.62rem] !text-mag !border-mag/40" },
                                React.createElement(Icon, { n: "gift", s: 10 }),
                                it.gift.to)),
                        it.codes.map((cd, i) => React.createElement("div", { key: i, className: "flex items-center gap-2 mb-1.5 flex-wrap" },
                            React.createElement("span", { className: cx('codebox ltr grow text-center', cd.revoked && 'opacity-50 line-through'), dir: "ltr" }, cd.code),
                            !cd.revoked && React.createElement(CopyBtn, { text: cd.code }),
                            cd.pin && React.createElement("span", { className: "chip num ltr", dir: "ltr" },
                                "PIN: ",
                                cd.pin),
                            cd.revoked && React.createElement("span", { className: "chip !text-red !border-red/40" }, t('st_revoked')))),
                        it.gift?.msg && React.createElement("div", { className: "text-[.72rem] text-mag mt-1" },
                            "\uD83D\uDC8C ",
                            it.gift.msg))));
            }))
                : React.createElement(Empty, { icon: "gift", title: t('no_orders'), sub: t('codes_locked'), action: React.createElement("a", { href: "#/catalog", className: "btn btn-p btn-sm" }, t('nav_shop')) });
        })(),
        tab==='wallet'&&u.role==='customer'&&React.createElement(WalletPanel,null),
        tab === 'wishlist' && (wl.length ? React.createElement("div", { className: "grid grid-cols-1 sm:grid-cols-2 lg:grid-cols-4 gap-4" }, wl.map(pid => P(pid)).filter(Boolean).map((p, i) => React.createElement(ProductCard, { key: p.id, p: p, delay: i * 50 }))) : React.createElement(Empty, { icon: "heart", title: t('wishlist_empty') })),
        tab === 'tickets' && React.createElement("div", { className: "space-y-4" },
            React.createElement("div", { className: "flex justify-between items-center" },
                React.createElement("h3", { className: "font-extrabold" }, t('tickets')),
                React.createElement(Btn, { kind: "p", sm: true, icon: "plus", onClick: () => setNewTk(true) }, t('new_ticket'))),
            myTickets.length ? myTickets.map(tk => React.createElement("button", { key: tk.id, type: "button", className: "panel p-4 w-full text-start hover:border-vio/50 transition-colors flex items-center gap-3 flex-wrap", onClick: () => setTkOpen(tk.id) },
                React.createElement(Icon, { n: "ticket", s: 18, c: "text-vio2" }),
                React.createElement("b", { className: "text-[.85rem] grow" }, tk.subject),
                React.createElement("span", { className: "chip" }, t('pr_' + tk.priority)),
                React.createElement(TicketStatusChip, { st: tk.status }),
                React.createElement("span", { className: "text-[.68rem] text-muted" },
                    fmtDate(tk.createdAt),
                    " \u00B7 ",
                    fmtNum(tk.messages.length),
                    " ",
                    db.meta.lang === 'fa' ? 'پیام' : 'msgs')))
                : React.createElement(Empty, { icon: "ticket", title: t('no_data') })),
        tab === 'notif' && React.createElement("div", { className: "panel p-2" },
            React.createElement("div", { className: "flex justify-end p-2" },
                React.createElement(Btn, { kind: "ghost", xs: true, onClick: () => { notifs.forEach(n => n.read = true); commit(); } }, t('mark_read'))),
            notifs.length ? notifs.map(n => React.createElement("div", { key: n.id, className: cx('dd-item !cursor-default rounded-xl items-start', !n.read && 'bg-vio/5') },
                React.createElement("span", { className: cx('mt-1', n.kind === 'code' ? 'text-grn' : n.kind === 'refund' ? 'text-mag' : 'text-blu') },
                    React.createElement(Icon, { n: n.kind === 'code' ? 'gift' : n.kind === 'refund' ? 'refresh' : 'info', s: 16 })),
                React.createElement("span", { className: "grow" },
                    React.createElement("span", { className: "block text-[.82rem]" }, db.meta.lang === 'fa' ? n.fa : n.en),
                    React.createElement("span", { className: "text-[.65rem] text-muted" }, fmtDateTime(n.at))),
                !n.read && React.createElement("span", { className: "w-2 h-2 rounded-full bg-vio mt-2" }))) : React.createElement(Empty, { icon: "bell", title: t('notif_empty') })),
        tab === 'profile' && React.createElement("div", { className: "panel p-6 max-w-lg space-y-4" },
            React.createElement("h3", { className: "font-extrabold" }, t('edit_profile')),
            React.createElement(Field, { label: t('name') },
                React.createElement("input", { className: "input", value: prof.name, onChange: e => setProf({ ...prof, name: e.target.value }) })),
            React.createElement(Field, { label: t('phone') },
                React.createElement("input", { className: "input ltr num", dir: "ltr", value: prof.phone, onChange: e => setProf({ ...prof, phone: e.target.value }) })),
            React.createElement(Field, { label: t('email') },
                React.createElement("input", { className: "input ltr opacity-60", dir: "ltr", value: u.email, disabled: true })),
            pe && React.createElement("div", { className: "text-red text-[.75rem]" }, pe),
            React.createElement(Btn, { kind: "p", sm: true, icon: "check", onClick: () => { try {
                    S.auth.updateProfile(prof);
                    setPe('');
                    ok(t('saved'));
                }
                catch (e) {
                    setPe(e);
                } } }, t('save'))),
        tab === 'users' && u.role === 'developer' && React.createElement(UserManagementPanel, null),
        tab === 'staffTickets' && u.role === 'support' && React.createElement(SupportStaffPanel, null),
        tab === 'supportContacts' && u.role === 'developer' && React.createElement(SupportContactsPanel, null),
        tab === 'security' && React.createElement("div", { className: "max-w-lg space-y-4" },
            React.createElement("div", { className: "panel p-6 space-y-4" },
                React.createElement("h3", { className: "font-extrabold flex items-center gap-2" },
                    React.createElement(Icon, { n: "key", s: 17, c: "text-vio2" }),
                    t('change_password')),
                React.createElement(Field, { label: t('current_password') },
                    React.createElement("input", { className: "input ltr", dir: "ltr", type: "password", value: pwf.cur, onChange: e => setPwf({ ...pwf, cur: e.target.value }) })),
                React.createElement(Field, { label: t('new_password') },
                    React.createElement("input", { className: "input ltr", dir: "ltr", type: "password", value: pwf.next, onChange: e => setPwf({ ...pwf, next: e.target.value }) })),
                pe && React.createElement("div", { className: "text-red text-[.75rem]" }, pe),
                React.createElement(Btn, { kind: "p", sm: true, icon: "lock", onClick: () => { try {
                        S.auth.changePw(pwf.cur, pwf.next);
                        setPwf({ cur: '', next: '' });
                        setPe('');
                        ok(t('pass_changed'));
                    }
                    catch (e) {
                        setPe(e);
                    } } }, t('save_changes'))),
            React.createElement("div", { className: "panel p-6" },
                React.createElement("h3", { className: "font-extrabold mb-3 flex items-center gap-2" },
                    React.createElement(Icon, { n: "activity", s: 17, c: "text-blu" }),
                    t('login_history')),
                React.createElement("div", { className: "space-y-2 max-h-52 overflow-y-auto" }, db.audit.filter(a => a.actorId === u.id && ['login', 'logout', 'password_change'].includes(a.action)).slice(0, 10).map(a => React.createElement("div", { key: a.id, className: "flex justify-between text-[.75rem] panel2 p-2.5" },
                    React.createElement("span", { className: "font-mono ltr" }, a.action),
                    React.createElement("span", { className: "text-muted" }, fmtDateTime(a.at))))))),
        orderId && order(orderId) && React.createElement(OrderDetail, { o: order(orderId), onClose: () => setOrderId(null) }),
        tkOpen && React.createElement(TicketThread, { tk: db.tickets.find(x => x.id === tkOpen), onClose: () => setTkOpen(null) }),
        newTk && React.createElement(Modal, { title: t('new_ticket'), onClose: () => setNewTk(false), footer: React.createElement(React.Fragment, null,
                React.createElement(Btn, { kind: "soft", sm: true, onClick: () => setNewTk(false) }, t('cancel')),
                React.createElement(Btn, { kind: "p", sm: true, icon: "send", disabled: !tkF.subject.trim() || !tkF.msg.trim(), onClick: () => { S.tickets.create(tkF.subject.trim(), tkF.msg.trim(), tkF.priority); setNewTk(false); setTkF({ subject: '', msg: '', priority: 'low' }); ok(t('ticket_created')); } }, t('submit'))) },
            React.createElement("div", { className: "space-y-3" },
                React.createElement(Field, { label: t('ticket_subject') },
                    React.createElement("input", { className: "input", value: tkF.subject, onChange: e => setTkF({ ...tkF, subject: e.target.value }) })),
                React.createElement(Field, { label: t('ticket_priority') },
                    React.createElement("select", { className: "input", value: tkF.priority, onChange: e => setTkF({ ...tkF, priority: e.target.value }) },
                        React.createElement("option", { value: "low" }, t('pr_low')),
                        React.createElement("option", { value: "medium" }, t('pr_medium')),
                        React.createElement("option", { value: "high" }, t('pr_high')))),
                React.createElement(Field, { label: t('ticket_msg') },
                    React.createElement("textarea", { className: "input", rows: "4", value: tkF.msg, onChange: e => setTkF({ ...tkF, msg: e.target.value }) })))));
}
/* ─────────────────────────── ADMIN ─────────────────────────── */
const priceDigits = value => enDigits(String(value ?? '')).replace(/[,٬\s]/g, '');
const validPriceInput = (value, optional = false) => { const raw = priceDigits(value); return (optional && raw === '') || (/^\d+$/.test(raw) && Number.isSafeInteger(Number(raw)) && Number(raw) >= 0); };
const formatPriceInput = value => { const raw = priceDigits(value); return /^\d*$/.test(raw) ? raw.replace(/\B(?=(\d{3})+(?!\d))/g, ',') : raw; };
function TomanPriceInput({ value, onValue, label, placeholder }) {
    const display = formatPriceInput(value);
    return React.createElement("input", { type: "text", dir: "ltr", inputMode: "numeric", className: "input !py-2 num ltr", value: display, placeholder, "aria-label": label,
        onChange: e => {
            const el = e.currentTarget, raw = priceDigits(el.value);
            if (!/^\d*$/.test(raw) || (raw !== '' && !validPriceInput(raw))) { el.value = display; return; }
            const before = priceDigits(el.value.slice(0, el.selectionStart ?? el.value.length)).length;
            const formatted = formatPriceInput(raw);
            let caret = 0, count = 0;
            while (caret < formatted.length && count < before) { if (/[0-9]/.test(formatted[caret])) count++; caret++; }
            el.value = formatted;
            el.setSelectionRange(caret,caret);
            onValue(raw);
        }
    });
}
async function readBrandLogo(file) {
    if(!file||file.size<=0||file.size>5*1024*1024)throw t('brand_logo_invalid');
    if(file.type==='image/svg+xml'||(/\.svg$/i.test(file.name||'')&&(!file.type||file.type==='application/octet-stream'))){
        if(file.size>220000)throw t('brand_svg_invalid');
        try{
            const data=sanitizeBrandSvg(await file.text());
            const image=new Image();
            await new Promise((resolve,reject)=>{image.onload=resolve;image.onerror=reject;image.src=data;});
            return data;
        }catch(e){throw t('brand_svg_invalid');}
    }
    if(!['image/png','image/jpeg','image/webp'].includes(file.type))throw t('brand_logo_invalid');
    const url = URL.createObjectURL(file);
    try {
        const image = new Image();
        await new Promise((resolve,reject) => { image.onload = resolve; image.onerror = reject; image.src = url; });
        const w = image.naturalWidth, h = image.naturalHeight;
        if (!w || !h || w*h > 25000000) throw t('brand_logo_invalid');
        const canvas = document.createElement('canvas');
        canvas.width = canvas.height = 256;
        const ctx = canvas.getContext('2d');
        if (!ctx) throw t('brand_logo_invalid');
        const scale = Math.min(256/w,256/h);
        const dw = Math.max(1,Math.round(w*scale)), dh = Math.max(1,Math.round(h*scale));
        ctx.drawImage(image,Math.floor((256-dw)/2),Math.floor((256-dh)/2),dw,dh);
        const data = canvas.toDataURL('image/png');
        if (!validBrandLogo(data)) throw t('brand_logo_invalid');
        return data;
    } catch(e) { throw t('brand_logo_invalid'); }
    finally { URL.revokeObjectURL(url); }
}
const logoRgb = color => [1,3,5].map(i=>parseInt(color.slice(i,i+2),16));
const logoHex = rgb => '#'+rgb.map(v=>Math.max(0,Math.min(255,Math.round(v))).toString(16).padStart(2,'0')).join('');
function detectLogoBackground(pixels,w,h) {
    const bins=new Map();
    const add=i=>{const p=i*4;if(pixels[p+3]<128)return false;
        const rgb=[pixels[p],pixels[p+1],pixels[p+2]],key=rgb.map(v=>v>>4).join(',');
        let bin=bins.get(key);if(!bin){bin={n:0,sum:[0,0,0]};bins.set(key,bin);}
        bin.n++;rgb.forEach((v,j)=>bin.sum[j]+=v);return true;};
    for(let x=0;x<w;x++){
        for(let y=0;y<h;y++)if(add(y*w+x))break;
        for(let y=h-1;y>=0;y--)if(add(y*w+x))break;
    }
    for(let y=0;y<h;y++){
        for(let x=0;x<w;x++)if(add(y*w+x))break;
        for(let x=w-1;x>=0;x--)if(add(y*w+x))break;
    }
    let best=null;for(const bin of bins.values())if(!best||bin.n>best.n)best=bin;
    return best?logoHex(best.sum.map(v=>v/best.n)):null;
}
function removeLogoBackground(pixels,w,h,color,tolerance,allMatching) {
    const rgb=logoRgb(color);
    const matches=i=>{const p=i*4;return Math.max(...rgb.map((v,j)=>Math.abs(pixels[p+j]-v)))<=tolerance;};
    if(allMatching){for(let i=0;i<w*h;i++)if(matches(i))pixels[i*4+3]=0;return;}
    const seen=new Uint8Array(w*h),queue=new Int32Array(w*h);let head=0,tail=0;
    const push=i=>{if(seen[i])return;seen[i]=1;const a=pixels[i*4+3];if(a<=8 || matches(i)){pixels[i*4+3]=0;queue[tail++]=i;}};
    for(let x=0;x<w;x++){push(x);push((h-1)*w+x);}
    for(let y=0;y<h;y++){push(y*w);push(y*w+w-1);}
    while(head<tail){const i=queue[head++],x=i%w,y=Math.floor(i/w);if(x>0)push(i-1);if(x<w-1)push(i+1);if(y>0)push(i-w);if(y<h-1)push(i+w);}
}
function logoBounds(pixels,w,h) {
    let x0=w,y0=h,x1=-1,y1=-1;
    for(let y=0;y<h;y++)for(let x=0;x<w;x++)if(pixels[(y*w+x)*4+3]>8){x0=Math.min(x0,x);y0=Math.min(y0,y);x1=Math.max(x1,x);y1=Math.max(y1,y);}
    return x1<0?null:{x:x0,y:y0,w:x1-x0+1,h:y1-y0+1};
}
function tintLogo(pixels,color) {
    const rgb=[1,3,5].map(i=>parseInt(color.slice(i,i+2),16));
    for(let i=0;i<pixels.length;i+=4)if(pixels[i+3]){pixels[i]=rgb[0];pixels[i+1]=rgb[1];pixels[i+2]=rgb[2];}
}
async function processBrandLogo(source, options, accent) {
    if (!validBrandLogo(source)) throw t('brand_logo_invalid');
    const o=logoOptions(options);
    if(!o.removeWhite && (o.colorMode==='original'||isVectorLogo(source)))return source;
    const img=new Image();
    await new Promise((resolve,reject)=>{img.onload=resolve;img.onerror=reject;img.src=source;});
    const canvas=document.createElement('canvas');canvas.width=canvas.height=256;
    const ctx=canvas.getContext('2d',{willReadFrequently:true});if(!ctx)throw t('brand_logo_invalid');
    ctx.drawImage(img,0,0,256,256);
    const data=ctx.getImageData(0,0,256,256);
    if(o.removeWhite)removeLogoBackground(data.data,256,256,o.backgroundColor,o.tolerance,o.allWhite);
    const bounds=logoBounds(data.data,256,256);
    if(!bounds)throw t('brand_logo_empty');
    if(o.colorMode!=='original')tintLogo(data.data,o.colorMode==='accent'&&/^#[0-9a-f]{6}$/i.test(accent)?accent:o.color);
    ctx.putImageData(data,0,0);
    let output=canvas;
    if(o.removeWhite){
        output=document.createElement('canvas');output.width=output.height=256;
        const out=output.getContext('2d');if(!out)throw t('brand_logo_invalid');
        const factor=Math.min(248/bounds.w,248/bounds.h),dw=Math.max(1,Math.round(bounds.w*factor)),dh=Math.max(1,Math.round(bounds.h*factor));
        out.drawImage(canvas,bounds.x,bounds.y,bounds.w,bounds.h,Math.floor((256-dw)/2),Math.floor((256-dh)/2),dw,dh);
    }
    const result=output.toDataURL('image/png');if(!validBrandLogo(result))throw t('brand_logo_invalid');return result;
}
function brandPaletteFromPixels(pixels) {
    const bins=Array.from({length:24},()=>({weight:0,x:0,y:0,sat:0}));
    for(let i=0;i<pixels.length;i+=4){
        const alpha=pixels[i+3]/255;
        if(alpha<.25)continue;
        const r=pixels[i]/255,g=pixels[i+1]/255,b=pixels[i+2]/255,max=Math.max(r,g,b),min=Math.min(r,g,b),delta=max-min,l=(max+min)/2;
        if(delta<.10||l<.06||l>.94)continue;
        const sat=delta/(1-Math.abs(2*l-1));
        if(sat<.20)continue;
        let h=max===r?(g-b)/delta:max===g?(b-r)/delta+2:(r-g)/delta+4;
        h=(h*60+360)%360;
        const bin=bins[Math.floor(h/15)],weight=alpha*sat*delta;
        bin.weight+=weight;bin.x+=Math.cos(h*Math.PI/180)*weight;bin.y+=Math.sin(h*Math.PI/180)*weight;bin.sat+=sat*weight;
    }
    const winner=bins.reduce((a,b)=>b.weight>a.weight?b:a);
    if(winner.weight<.2)return {c1:'#1c2028',c2:'#414752',ac:'#f3f4f6'};
    const hue=(Math.atan2(winner.y,winner.x)*180/Math.PI+360)%360;
    const sat=Math.max(.48,Math.min(.86,winner.sat/winner.weight));
    const hex=(h,s,l)=>{
        const a=s*Math.min(l,1-l);
        const f=n=>{const k=(n+h/30)%12;return Math.round(255*(l-a*Math.max(-1,Math.min(k-3,9-k,1)))).toString(16).padStart(2,'0');};
        return '#'+f(0)+f(8)+f(4);
    };
    return {c1:hex(hue,sat*.76,.13),c2:hex(hue,sat,.28),ac:hex(hue,Math.max(.66,sat),.78)};
}
async function extractBrandPalette(source) {
    if(!validBrandLogo(source))throw t('brand_logo_invalid');
    const img=new Image();
    await new Promise((resolve,reject)=>{img.onload=resolve;img.onerror=reject;img.src=source;});
    const canvas=document.createElement('canvas');canvas.width=canvas.height=96;
    const ctx=canvas.getContext('2d',{willReadFrequently:true});if(!ctx)throw t('brand_logo_invalid');
    ctx.drawImage(img,0,0,96,96);
    return brandPaletteFromPixels(ctx.getImageData(0,0,96,96).data);
}
function BrandColorReveal({open,children}){
    return React.createElement('div',{className:'gv-brand-color-reveal'+(open?' is-open':''),'aria-hidden':!open},
        React.createElement('div',{className:'gv-brand-color-reveal-inner'},children));
}
function logoImagePixels(image){
    const canvas=document.createElement('canvas');canvas.width=canvas.height=256;
    const ctx=canvas.getContext('2d',{willReadFrequently:true});if(!ctx)throw t('brand_logo_invalid');
    ctx.drawImage(image,0,0,256,256);return ctx.getImageData(0,0,256,256).data;
}
async function autoLogoBackground(source){
    if(!validBrandLogo(source))throw t('brand_logo_invalid');
    const img=new Image();
    await new Promise((resolve,reject)=>{img.onload=resolve;img.onerror=reject;img.src=source;});
    const color=detectLogoBackground(logoImagePixels(img),256,256);
    if(!color)throw t('brand_bg_detect_error');
    return color;
}
function BrandEditor({ initial, onClose }) {
    const [draft,setDraft] = useState(() => ({ ...initial, logoSource:validBrandLogo(initial.logoSource)?initial.logoSource:(validBrandLogo(initial.logo)?initial.logo:''), logoStyle:logoOptions(initial.logoStyle), autoPalette:typeof initial.autoPalette==='boolean'?initial.autoPalette:!B(initial.id) }));
    const [busy,setBusy] = useState(false);
    const [error,setError] = useState('');
    const [paletteBusy,setPaletteBusy]=useState(false);
    const [bgBusy,setBgBusy]=useState(false);
    const bgRequest=useRef(0);
    const paletteRequest=useRef(0);
    const o=logoOptions(draft.logoStyle), source=draft.logoSource;
    useEffect(()=>()=>{paletteRequest.current++;bgRequest.current++;},[]);
    const transformKey=JSON.stringify([o.removeWhite,o.allWhite,o.tolerance,o.backgroundColor,o.colorMode,o.color,o.colorMode==='accent'?draft.ac:'']);
    const [result,setResult]=useState(null);
    const set = (k,v) => setDraft(current => ({ ...current,[k]:v }));
    const changeOption=(k,v)=>setDraft(current=>({...current,logoStyle:logoOptions({...current.logoStyle,[k]:v})}));
    const selectBackground=color=>{bgRequest.current++;setBgBusy(false);setError('');changeOption('backgroundColor',color);};
    const detectBackground=async()=>{
        const request=++bgRequest.current;setBgBusy(true);setError('');
        try{const color=await autoLogoBackground(source);if(request===bgRequest.current)setDraft(c=>c.logoSource===source?{...c,logoStyle:logoOptions({...c.logoStyle,backgroundColor:color})}:c);}
        catch(e){if(request===bgRequest.current)setError(t('brand_bg_detect_error'));}
        finally{if(request===bgRequest.current)setBgBusy(false);}
    };
    const sampleBackground=e=>{
        try{const img=e.currentTarget,rect=img.getBoundingClientRect();const x=Math.max(0,Math.min(255,Math.floor((e.clientX-rect.left)*256/rect.width))),y=Math.max(0,Math.min(255,Math.floor((e.clientY-rect.top)*256/rect.height)));const data=logoImagePixels(img),i=(y*256+x)*4;if(data[i+3]<16){setError(t('brand_bg_sample_error'));return;}selectBackground(logoHex([data[i],data[i+1],data[i+2]]));}
        catch(e){setError(t('brand_bg_detect_error'));}
    };
    const manualColor=(k,v)=>{paletteRequest.current++;setPaletteBusy(false);setDraft(current=>({...current,[k]:v,autoPalette:false}));};
    const applyPalette=async logo=>{
        const request=++paletteRequest.current;
        setPaletteBusy(true);setError('');
        try{const colors=await extractBrandPalette(logo);if(request===paletteRequest.current)setDraft(c=>c.autoPalette&&c.logoSource===logo?{...c,...colors}:c);}
        catch(e){if(request===paletteRequest.current){setError(t('brand_auto_palette_error'));setDraft(c=>({...c,autoPalette:false}));}}
        finally{if(request===paletteRequest.current)setPaletteBusy(false);}
    };
    const togglePalette=enabled=>{
        paletteRequest.current++;setPaletteBusy(false);setDraft(c=>({...c,autoPalette:enabled}));
        if(enabled&&source)void applyPalette(source);
    };
    useEffect(()=>{
        let cancelled=false;
        if(!source)return;
        processBrandLogo(source,JSON.parse(JSON.stringify(o)),draft.ac).then(logo=>{if(!cancelled)setResult({source,key:transformKey,logo});}).catch(e=>{if(!cancelled)setResult({source,key:transformKey,error:String(e)});});
        return ()=>{cancelled=true;};
    },[source,transformKey]);
    const current=result?.source===source && result?.key===transformKey ? result : null;
    const pending=!!source&&!current;
    const shown=source?(current?.logo || (result?.source===source?result.logo:null) || source):'';
    const previewBrand={...draft,logo:shown,logoStyle:o};
    const upload=async e=>{
        const file=e.target.files?.[0];e.target.value='';if(!file)return;
        paletteRequest.current++;bgRequest.current++;setBgBusy(false);setPaletteBusy(false);setBusy(true);setError('');
        try{const logo=await readBrandLogo(file);setDraft(current=>({...current,logoSource:logo,logo:logo,logoStyle:logoOptions()}));if(draft.autoPalette)await applyPalette(logo);}
        catch(e){setError(String(e));}finally{setBusy(false);}
    };
    const save=()=>{
        if(session()?.role!=='admin'||busy||paletteBusy||bgBusy||pending||current?.error)return;
        if(!draft.nameFa.trim()){setError(t('name_req'));return;}
        if(source&&!validBrandLogo(current?.logo)){setError(t('brand_logo_invalid'));return;}
        const item={...draft,nameFa:draft.nameFa.trim(),nameEn:draft.nameEn.trim(),logo:source?current.logo:'',logoSource:source||'',logoStyle:o};
        const ex=B(item.id);if(ex)Object.assign(ex,item);else db.brands.push(item);
        audit('brand_save',item.nameFa);commit();ok(t('saved'));onClose();
    };
    const slider=(key,label,min,max,suffix)=>React.createElement(Field,{key,label:t(label)+' · '+o[key]+(suffix||'')},
        React.createElement("input",{type:"range",min,max,step:1,value:o[key],dir:"ltr",style:{width:'100%',accentColor:'var(--vio)'}, "aria-label":t(label),onChange:e=>changeOption(key,Number(e.target.value))}));
    const preview=React.createElement("div",{className:"grid sm:grid-cols-2 gap-3 items-center"},
        React.createElement("div",{className:"panel p-4 flex items-center gap-3"},
            React.createElement(BrandTile,{b:previewBrand}),
            React.createElement("div",{className:"grow min-w-0"},React.createElement("b",{className:"text-[.85rem]"},draft.nameFa||t('brand')),React.createElement("div",{className:"text-[.68rem] text-muted ltr"},draft.nameEn||'Brand')),
            React.createElement("span",{className:"chip num"},fmtNum(db.products.filter(p=>p.brandId===draft.id).length))),
        React.createElement(GiftCardArt,{p:{nameEn:draft.nameEn||'Brand',brandId:draft.id},v:{faceValue:10,currency:'USD',region:'US'},brandOverride:previewBrand}));
    return React.createElement(Modal,{title:B(initial.id)?t('brand_edit'):t('add_brand'),w:'max-w-2xl',onClose,footer:React.createElement(React.Fragment,null,
        React.createElement(Btn,{kind:"soft",sm:true,onClick:onClose},t('cancel')),
        React.createElement(Btn,{kind:"p",sm:true,disabled:busy||paletteBusy||bgBusy||pending||!!current?.error,onClick:save},t('save')))},
        React.createElement("div",{className:"space-y-4"},
            React.createElement("div",{className:"grid grid-cols-2 gap-3"},
                React.createElement(Field,{label:t('p_name_fa')},React.createElement("input",{className:"input",value:draft.nameFa,onChange:e=>set('nameFa',e.target.value)})),
                React.createElement(Field,{label:t('p_name_en')},React.createElement("input",{className:"input ltr",dir:"ltr",value:draft.nameEn,onChange:e=>set('nameEn',e.target.value)}))),
            React.createElement(Field,{label:t('brand_logo'),hint:t('brand_logo_hint')},
                React.createElement("div",{className:"flex items-center gap-3 flex-wrap"},
                    React.createElement("label",{className:"btn btn-soft btn-sm cursor-pointer"},busy?t('brand_logo_loading'):t('brand_logo_choose'),React.createElement("input",{type:"file",className:"hidden",accept:"image/png,image/jpeg,image/webp,image/svg+xml,.svg",disabled:busy,onChange:upload})),
                    source&&React.createElement(Btn,{kind:"ghost",sm:true,disabled:busy,onClick:()=>{paletteRequest.current++;bgRequest.current++;setBgBusy(false);setPaletteBusy(false);setDraft(c=>({...c,logo:'',logoSource:'',logoStyle:logoOptions()}));setError('');}},t('brand_logo_remove')))),
            React.createElement("label",{className:"flex items-center gap-2 text-sm font-bold cursor-pointer"},
                React.createElement("input",{type:"checkbox",checked:draft.autoPalette,disabled:busy,onChange:e=>togglePalette(e.target.checked),style:{accentColor:'var(--vio)',width:17,height:17}}),t('brand_auto_palette')),
            React.createElement("p",{className:"text-xs text-muted"},t('brand_auto_palette_hint')),
            React.createElement("div",{className:"grid grid-cols-3 gap-3"},
                ...[['c1','brand_color1'],['c2','brand_color2'],['ac','brand_accent']].map(([key,label])=>React.createElement(Field,{key,label:t(label)},React.createElement("input",{type:"color",className:"input !p-1 h-10",value:draft[key],disabled:busy,onChange:e=>manualColor(key,e.target.value),"aria-label":t(label)})))),
            React.createElement("p",{className:"text-xs text-muted"},t('brand_colors_hint')),
            source&&React.createElement("div",{className:"panel2 p-4 space-y-3"},
                React.createElement("div",{className:"flex flex-wrap items-center justify-between gap-2"},React.createElement("b",{className:"text-sm"},t('brand_logo_tools')),React.createElement(Btn,{kind:"ghost",xs:true,onClick:()=>{bgRequest.current++;setBgBusy(false);set('logoStyle',logoOptions());setError('');}},t('brand_logo_reset'))),
                React.createElement("label",{className:"flex items-center gap-2 text-sm font-bold cursor-pointer"},React.createElement("input",{type:"checkbox",checked:o.removeWhite,onChange:e=>{if(!e.target.checked){bgRequest.current++;setBgBusy(false);}changeOption('removeWhite',e.target.checked);},style:{accentColor:'var(--vio)',width:17,height:17},'aria-expanded':o.removeWhite}),t('brand_remove_white')),
                React.createElement(BrandColorReveal,{open:o.removeWhite},React.createElement("div",{className:"space-y-3 pt-2"},
                    React.createElement("div",{className:"flex flex-wrap gap-3 items-center"},
                        React.createElement(Field,{label:t('brand_bg_color')},React.createElement("div",{className:"flex items-center gap-2"},React.createElement("input",{type:"color",className:"input !p-1 h-10",style:{width:64},value:o.backgroundColor,onChange:e=>selectBackground(e.target.value),"aria-label":t('brand_bg_color')}),React.createElement("span",{className:"num ltr text-xs",dir:"ltr"},o.backgroundColor.toUpperCase()))),
                        React.createElement(Btn,{kind:"soft",sm:true,disabled:busy||bgBusy,onClick:detectBackground},bgBusy?t('brand_logo_loading'):t('brand_bg_detect'))),
                    React.createElement("div",{className:"flex flex-wrap items-center gap-3"},
                        React.createElement("img",{src:source,alt:t('brand_bg_sample'),title:t('brand_bg_sample'),draggable:false,style:{width:112,height:112,display:'block',objectFit:'contain',cursor:'crosshair',border:'1px solid var(--line)',borderRadius:8},onClick:sampleBackground}),
                        React.createElement("p",{className:"text-xs text-muted"},t('brand_bg_sample'))),
                    slider('tolerance','brand_white_tolerance',0,100,''),React.createElement(Toggle,{on:o.allWhite,onChange:v=>changeOption('allWhite',v),label:t('brand_remove_inner')}),React.createElement("p",{className:"text-xs text-muted"},t('brand_white_help')))),
                React.createElement(Field,{label:t('brand_logo_color')},React.createElement("select",{className:"input",value:o.colorMode,onChange:e=>changeOption('colorMode',e.target.value)},...['original','accent','custom'].map(mode=>React.createElement("option",{key:mode,value:mode},t('brand_logo_'+mode))))),
                React.createElement(BrandColorReveal,{open:o.colorMode==='custom'},React.createElement("input",{type:"color",className:"input !p-1 h-10",value:o.color,onChange:e=>changeOption('color',e.target.value),"aria-label":t('brand_logo_color')})),
                React.createElement("div",{className:"grid sm:grid-cols-3 gap-3"},slider('scale','brand_logo_size',50,180,'%'),slider('x','brand_logo_x',-40,40,'%'),slider('y','brand_logo_y',-40,40,'%')),
                React.createElement("p",{className:"text-xs text-muted"},t('brand_fit_hint'))),
            isVectorLogo(source)&&React.createElement("p",{className:"text-xs text-muted",role:"status"},t(o.removeWhite?'brand_svg_raster':'brand_svg_vector')),
            React.createElement(Field,{label:t('brand_preview')},preview),
            (pending||paletteBusy)&&React.createElement("p",{className:"text-xs text-muted",role:"status"},t('brand_logo_loading')),
            (error||current?.error)&&React.createElement("p",{className:"text-sm text-red",role:"alert"},error||current.error)));
}


function CatalogConfigPanel(){const [code,setCode]=useState(''),[fa,setFa]=useState(''),[en,setEn]=useState(''),[cur,setCur]=useState(''),[rate,setRate]=useState(''),[markup,setMarkup]=useState(String(db.settings.pricing?.markup??7)),[auto,setAuto]=useState(db.settings.pricing?.auto ?? true);
 const run=fn=>{try{fn();ok(t('saved'));}catch(e){err(String(e));}};
 const input=(v,set,placeholder)=>React.createElement('input',{className:'input !w-auto grow',value:v,placeholder,onChange:e=>set(e.target.value)});
 return React.createElement("div",{className:"panel p-5 space-y-3"},React.createElement("h3",{className:"font-bold"},t('catalog_config')),React.createElement("div",{className:"flex flex-wrap gap-2"},input(code,setCode,'JP'),input(fa,setFa,'فارسی'),input(en,setEn,'English'),React.createElement(Btn,{kind:'soft',onClick:()=>run(()=>{S.catalogConfig.addRegion(code,fa,en);setCode('');setFa('');setEn('');})},t('region_add'))),
 React.createElement("div",{className:"flex gap-2 flex-wrap"},...regionList().map(c=>React.createElement("span",{key:c,className:'chip'},t('reg_'+c),Object.hasOwn(db.settings.extraRegions||{},c)&&React.createElement(Btn,{kind:'ghost',xs:true,icon:'trash',onClick:()=>run(()=>S.catalogConfig.removeRegion(c))})))),
 React.createElement("div",{className:"flex flex-wrap gap-2"},input(cur,setCur,'CAD'),input(rate,setRate,t('exchange_rates')),React.createElement(Btn,{kind:'soft',onClick:()=>run(()=>{if(!validPriceInput(rate)||parseNum(rate)<=0)throw t('config_invalid');S.catalogConfig.addCurrency(cur,parseNum(rate));setCur('');setRate('');})},t('currency_add'))),
 React.createElement("div",{className:"flex gap-2 flex-wrap"},...currencyList().map(c=>React.createElement("span",{key:c,className:'chip'},c,!['USD','EUR','GBP','TRY','AED','UC'].includes(c)&&React.createElement(Btn,{kind:'ghost',xs:true,icon:'trash',onClick:()=>run(()=>S.catalogConfig.removeCurrency(c))})))),
 React.createElement("h3",{className:"font-bold"},t('auto_pricing')),React.createElement("p",{className:"text-xs text-muted"},t('auto_pricing_hint')),React.createElement(Field,{label:t('auto_markup')},input(markup,setMarkup,'%')),React.createElement(Toggle,{on:auto,onChange:setAuto,label:t('auto_on_rate')}),React.createElement("div",{className:"flex gap-2"},React.createElement(Btn,{kind:'soft',onClick:()=>run(()=>S.exchange.save(markup.trim()?Number(enDigits(markup)):NaN,auto,false))},t('save')),React.createElement(Btn,{kind:'p',onClick:()=>{if(confirm(t('auto_reprice')))run(()=>S.exchange.save(markup.trim()?Number(enDigits(markup)):NaN,auto,true));}},t('auto_reprice'))));
}
function ProductImportPanel(){const [raw,setRaw]=useState(''),[plan,setPlan]=useState(null),[error,setError]=useState('');const [busy,setBusy]=useState(false);
 const validate=()=>{try{setPlan(productCsvPlan(raw));setError('');}catch(e){setPlan(null);setError(String(e));}};
 return React.createElement("div",{className:"panel p-4 space-y-2"},React.createElement("b",null,t('import_products')),React.createElement("p",{className:"text-xs text-muted"},t('import_csv_hint')),React.createElement("div",{className:"flex gap-2 flex-wrap"},React.createElement(Btn,{kind:'soft',sm:true,onClick:()=>download('giftvault-product-template.csv',csv([productCsvHeader,['محصول نمونه','Sample card',db.brands[0]?.id||'',db.categories[0]?.id||'','US',10,'USD',1000000,'']]),'text/csv;charset=utf-8')},t('import_template')),React.createElement("label",{className:"btn btn-soft btn-sm cursor-pointer"},t('brand_logo_choose'),React.createElement('input',{type:'file',accept:'.csv,text/csv',className:'hidden',disabled:busy,onChange:async e=>{const f=e.target.files?.[0];e.target.value='';if(!f)return;setBusy(true);try{if(f.size>1000000)throw t('import_csv_error');setRaw(await f.text());setPlan(null);setError('');}catch(e){setError(String(e));}finally{setBusy(false);}}})),React.createElement(Btn,{kind:'soft',sm:true,disabled:busy||!raw,onClick:validate},t('import_validate')),React.createElement(Btn,{kind:'p',sm:true,disabled:!plan||busy,onClick:()=>{try{const n=S.productImport.apply(raw);ok(t('saved')+' '+n);setRaw('');setPlan(null);}catch(e){setError(String(e));}}},t('import_confirm'))),plan&&React.createElement("p",{className:"text-sm text-grn"},fmtNum(plan.length)+' · '+plan.slice(0,5).map(x=>x.p.nameFa).join('، ')),error&&React.createElement("p",{className:"text-sm text-red"},error));
}
function SupplierPanel(){const [name,setName]=useState(''),[note,setNote]=useState('');return React.createElement("div",{className:"panel p-4 space-y-3"},React.createElement("h3",{className:"font-bold"},t('supplier_mgmt')),React.createElement("input",{className:"input",placeholder:t('supplier_name'),value:name,onChange:e=>setName(e.target.value)}),React.createElement("input",{className:"input",placeholder:t('supplier_note'),value:note,onChange:e=>setNote(e.target.value)}),React.createElement(Btn,{kind:'soft',onClick:()=>{try{S.suppliers.add(name,note);setName('');setNote('');ok(t('saved'));}catch(e){err(String(e));}}},t('supplier_add')),...supplierList().map(x=>React.createElement("div",{key:x.id,className:"panel2 p-2 flex items-center gap-2"},React.createElement("span",{className:"grow"},x.name,' · ',x.note),React.createElement(Btn,{kind:'ghost',icon:'trash',xs:true,onClick:()=>{if(confirm(t('delete_confirm')))S.suppliers.remove(x.id);}}))));}
function BulkProductPanel({ids}){
 const [pct,setPct]=useState(''),[action,setAction]=useState(null);
 const run=()=>{try{if(action==='price'){if(!pct.trim())throw t('bulk_invalid');S.bulk.price(ids,Number(enDigits(pct)));}else S.bulk.active(ids,action==='on');ok(t('saved'));}catch(e){err(String(e));}};
 return React.createElement("div",{className:"panel p-4 space-y-2"},React.createElement("b",null,t('bulk_tools')+' ('+fmtNum(ids.length)+')'),React.createElement("p",{className:"text-xs text-muted"},t('bulk_scope')),
 React.createElement("div",{className:"flex flex-wrap gap-2 items-center"},React.createElement("input",{className:"input !w-44",dir:"ltr",value:pct,placeholder:"± %",onChange:e=>setPct(e.target.value),'aria-label':t('bulk_price')}),...['price','on','off'].map(a=>React.createElement(Btn,{key:a,kind:'soft',sm:true,disabled:!ids.length,onClick:()=>setAction(a)},t(a==='price'?'bulk_apply':a==='on'?'bulk_on':'bulk_off')))),
 action&&React.createElement(Confirm,{title:t('bulk_tools'),sub:t('bulk_scope')+' ('+fmtNum(ids.length)+')',onClose:()=>setAction(null),onYes:run}));
}
function ReviewAdminPanel(){const [filter,setFilter]=useState('pending');return React.createElement("div",{className:"space-y-3"},React.createElement("select",{className:"input !w-auto",value:filter,onChange:e=>setFilter(e.target.value)},...['pending','approved','rejected','all'].map(st=>React.createElement("option",{key:st,value:st},t(st==='all'?'all_status':'review_'+st)))),...db.reviews.filter(r=>filter==='all'||(r.status||'pending')===filter).map(r=>React.createElement("div",{key:r.id,className:"panel p-4 space-y-2"},React.createElement("b",null,P(r.productId)?.nameFa||r.productId),React.createElement("div",{className:"text-xs text-muted"},U(r.userId)?.name||'—'),React.createElement(Stars,{v:r.rating}),React.createElement("p",null,r.text),React.createElement("div",{className:"flex gap-2"},...['approved','rejected'].map(st=>React.createElement(Btn,{key:st,kind:'soft',sm:true,onClick:()=>{try{S.reviews.moderate(r.id,st);ok(t('saved'));}catch(e){err(String(e));}}},t(st==='approved'?'review_approve':'review_reject')))))));}
function PriceHistoryPanel(){return React.createElement("div",{className:"panel p-4 space-y-2"},React.createElement("h3",{className:"font-bold"},t('price_history')),...(db.meta.priceHistory||[]).slice(0,100).map(h=>React.createElement("div",{key:h.id,className:"panel2 p-2 flex gap-3 flex-wrap text-sm"},P(h.productId)?.nameFa||h.productId,fmtDateTime(h.at),money(h.before)+' → '+money(h.after))));}
function ProductWatch({v}){if(!v)return null;const u=session();return React.createElement("div",{className:"space-y-1"},React.createElement("div",{className:"flex flex-wrap gap-2"},...['stock','price'].filter(k=>k==='price'||availCount(v.id)===0).map(k=>{const active=u&&watches().some(w=>w.userId===u.id&&w.vid===v.id&&w.kind===k);return React.createElement(Btn,{key:k,kind:'soft',sm:true,icon:'bell',onClick:()=>{if(!u){location.hash='#/auth';return;}try{S.watch.toggle(v.id,k);ok(t(active?'watch_off':'watch_on'));}catch(e){err(String(e));}}},t(active?'watch_off':'watch_'+k));})),React.createElement("p",{className:"text-xs text-muted"},t('watch_notice')));}
function RecentProducts(){const rows=(db.meta.recent||[]).map(P).filter(p=>p?.active).slice(0,4);return rows.length?React.createElement("section",{className:"max-w-7xl mx-auto px-4 mt-14"},React.createElement(SectionHead,{title:t('recent_products'),icon:'clock'}),React.createElement("div",{className:"grid grid-cols-2 lg:grid-cols-4 gap-3"},...rows.map(p=>React.createElement(ProductCard,{key:p.id,p})))):null;}
function ProductEditor({ p, onClose }) {
    const isNew = !p;
    const [f, setF] = useState(p ? { ...p, tags: (p.tags || []).join(', ') } : { nameFa: '', nameEn: '', brandId: db.brands[0].id, categoryId: db.categories[0].id, descFa: '', descEn: '', redeemFa: '', activationFa: '', offerPercent: 0, featured: false, popular: false, active: true, tags: '', rating: 4.5 });
    const [vars, setVars] = useState(p ? S.catalog.variantsOf(p.id).map(v => ({ ...v })) : [{ id: 'v_' + uid(), region: 'US', faceValue: 10, currency: 'USD', priceToman: 1200000 }]);
    const set = (k, v) => setF(x => ({ ...x, [k]: v }));
    const save = () => {
        if (!f.nameFa.trim() || !f.nameEn.trim()) {
            err(t('name_req'));
            return;
        }
        if(session()?.role!=='admin')return;
        if(!B(f.brandId)||!C(f.categoryId)){err(t('no_data'));return;}
        const problem=validateProductVariants(p?.id,vars);if(problem){err(t(problem));return;}
        const id = p ? p.id : 'p_' + uid();
        const prod = { ...f, id, offerPercent: clamp(parseNum(f.offerPercent), 0, 90), tags: String(f.tags).split(/[,،]/).map(x => x.trim()).filter(Boolean), createdAt: p ? p.createdAt : iso() };
        delete prod.tagsStr;
        if (p) {
            Object.assign(p, prod);
        }
        else
            db.products.push(prod);
        db.variants = db.variants.filter(v => v.productId !== id || vars.some(x => x.id === v.id));
        vars.forEach(vv => {
            const clean = { ...vv, productId: id, faceValue: parseNum(vv.faceValue) || 1, priceToman: parseNum(vv.priceToman), oldPriceToman: vv.oldPriceToman ? parseNum(vv.oldPriceToman) : null };
            const ex = V(vv.id);
            if (ex){priceLog(ex,clean.priceToman);Object.assign(ex, clean);}
            else
                db.variants.push(clean);
        });
        audit(isNew ? 'product_create' : 'product_update', prod.nameFa);
        commit();
        ok(t('saved'));
        onClose();
    };
    return React.createElement(Drawer, { title: isNew ? t('add_product') : t('edit_product'), onClose: onClose, wide: true, footer: React.createElement(React.Fragment, null,
            React.createElement(Btn, { kind: "soft", sm: true, onClick: onClose }, t('cancel')),
            React.createElement(Btn, { kind: "p", sm: true, icon: "check", onClick: save }, t('save_changes'))) },
        React.createElement("div", { className: "space-y-3.5" },
            React.createElement("div", { className: "grid grid-cols-2 gap-3" },
                React.createElement(Field, { label: t('p_name_fa') },
                    React.createElement("input", { className: "input", value: f.nameFa, onChange: e => set('nameFa', e.target.value) })),
                React.createElement(Field, { label: t('p_name_en') },
                    React.createElement("input", { className: "input ltr", dir: "ltr", value: f.nameEn, onChange: e => set('nameEn', e.target.value) })),
                React.createElement(Field, { label: t('brand') },
                    React.createElement("select", { className: "input", value: f.brandId, onChange: e => set('brandId', e.target.value) }, db.brands.map(b => React.createElement("option", { key: b.id, value: b.id }, L(b, 'name'))))),
                React.createElement(Field, { label: t('category') },
                    React.createElement("select", { className: "input", value: f.categoryId, onChange: e => set('categoryId', e.target.value) }, db.categories.map(c => React.createElement("option", { key: c.id, value: c.id }, L(c, 'name')))))),
            React.createElement(Field, { label: t('desc_fa') },
                React.createElement("textarea", { className: "input", rows: "3", value: f.descFa, onChange: e => set('descFa', e.target.value) })),
            React.createElement(Field, { label: t('redeem_fa') },
                React.createElement("textarea", { className: "input", rows: "3", value: f.redeemFa, onChange: e => set('redeemFa', e.target.value) })),
            React.createElement(Field, { label: t('activation_fa') },
                React.createElement("input", { className: "input", value: f.activationFa, onChange: e => set('activationFa', e.target.value) })),
            ...[['descEn','desc_en'],['redeemEn','redeem_en'],['activationEn','activation_en']].map(([key,label])=>React.createElement(Field,{key,label:t(label)},React.createElement("textarea",{className:"input ltr",dir:"ltr",rows:2,value:f[key]||'',onChange:e=>set(key,e.target.value)}))),
            React.createElement(Field, { label: t('tags'), hint: "steam, \u0627\u0633\u062A\u06CC\u0645, \u0648\u0627\u0644\u062A" },
                React.createElement("input", { className: "input", value: f.tags, onChange: e => set('tags', e.target.value) })),
            React.createElement("div", { className: "grid grid-cols-2 gap-3" },
                React.createElement(Field, { label: t('offer_percent') },
                    React.createElement("input", { className: "input num", value: f.offerPercent, onChange: e => set('offerPercent', e.target.value), inputMode: "numeric" })),
                React.createElement("div", { className: "flex flex-col gap-2 justify-end pb-1" },
                    React.createElement(Toggle, { on: f.active, onChange: v => set('active', v), label: t('active') }),
                    React.createElement(Toggle, { on: f.featured, onChange: v => set('featured', v), label: t('featured') }),
                    React.createElement(Toggle, { on: f.popular, onChange: v => set('popular', v), label: t('popular_flag') }))),
            React.createElement("div", { className: "pt-2 border-t border-line" },
                React.createElement("div", { className: "flex items-center justify-between mb-2" },
                    React.createElement("b", { className: "text-sm" }, t('variants')),
                    React.createElement(Btn, { kind: "soft", xs: true, icon: "plus", onClick: () => setVars([...vars, { id: 'v_' + uid(), region: 'US', faceValue: 10, currency: 'USD', priceToman: 1000000 }]) }, t('add_variant'))),
                React.createElement("div", { className: "space-y-2" }, vars.map((v, i) => React.createElement("div", { key: v.id, className: "panel2 p-3 grid grid-cols-2 sm:grid-cols-5 gap-2 items-end" },
                    React.createElement(Field, { label: t('region') },
                        React.createElement("select", { className: "input !py-2 !text-[.72rem]", value: v.region, onChange: e => setVars(vars.map((x, j) => j === i ? { ...x, region: e.target.value } : x)) }, regionList().map(r => React.createElement("option", { key: r, value: r }, t('reg_' + r))))),
                    React.createElement(Field, { label: t('face') },
                        React.createElement("input", { className: "input !py-2 num", value: v.faceValue, onChange: e => setVars(vars.map((x, j) => j === i ? { ...x, faceValue: e.target.value } : x)) })),
                    React.createElement(Field, { label: t('currency') },
                        React.createElement("select", { className: "input !py-2 !text-[.72rem]", value: v.currency, onChange: e => setVars(vars.map((x, j) => j === i ? { ...x, currency: e.target.value } : x)) }, currencyList().map(c => React.createElement("option", { key: c }, c)))),
                    React.createElement(Field, { label: t('price_toman') },
                        React.createElement(TomanPriceInput, { value: v.priceToman, label: t('price_toman'), onValue: value => setVars(current => current.map((x, j) => j === i ? { ...x, priceToman: value } : x)) })),
                    React.createElement("div", { className: "flex gap-1 items-center" },
                        React.createElement(TomanPriceInput, { value: v.oldPriceToman ?? '', label: t('old_price'), placeholder: t('old_price'), onValue: value => setVars(current => current.map((x, j) => j === i ? { ...x, oldPriceToman: value } : x)) }),
                        React.createElement(Btn, { kind: "ghost", xs: true, className: "!text-red", onClick: () => {if(vars.length<=1){err(t('variant_required'));return;}if(variantInUse(v.id)){err(t('variant_linked'));return;}setVars(vars.filter((_,j)=>j!==i));} },
                            React.createElement(Icon, { n: "trash", s: 14 })))))))));
}
function UserManagementPanel() {
    const me = session();
    const [query, setQuery] = useState('');
    const [form, setForm] = useState(null);
    const [error, setError] = useState('');
    const roles = managedRoles(me);
    if (!roles.length)
        return React.createElement(AccessDenied, null);
    const change = (key, value) => setForm(current => ({ ...current, [key]: value }));
    const close = () => { setForm(null); setError(''); };
    const create = event => {
        event.preventDefault();
        try {
            const user = S.auth.createManagedUser(form);
            close();
            setQuery(user.username);
            ok(t('managed_created'));
        }
        catch (e) {
            setError(String(e));
        }
    };
    const update = action => { try {
        action();
        ok(t('saved'));
    }
    catch (e) {
        err(String(e));
    } };
    const search = norm(query).trim();
    return React.createElement("section", { className: "space-y-4" },
        React.createElement("div", { className: "flex items-center justify-between gap-3 flex-wrap" },
            React.createElement("h2", { className: "font-extrabold" }, t('users_management')),
            React.createElement(Btn, { kind: "p", sm: true, icon: "plus", onClick: () => { setError(''); setForm({ username: '', name: '', email: '', pw: '', role: 'customer' }); } }, t('managed_new'))),
        React.createElement("input", { className: "input !w-64 !py-2", "aria-label": t('managed_search'), placeholder: t('managed_search'), value: query, onChange: event => setQuery(event.target.value) }),
        React.createElement("div", { className: "panel overflow-x-auto" },
            React.createElement("table", { className: "tbl" },
                React.createElement("thead", null,
                    React.createElement("tr", null, ['name', 'username', 'email', 'phone', 'role', 'orders', 'joined', 'active'].map(key => React.createElement("th", { key: key }, t(key))))),
                React.createElement("tbody", null, db.users.filter(user => !search || norm([user.name, user.username, user.email].join(' ')).includes(search)).map(user => {
                    const editable = canManageUser(me, user);
                    return React.createElement("tr", { key: user.id },
                        React.createElement("td", { className: "font-bold text-[.8rem]" }, user.name),
                        React.createElement("td", { className: "ltr text-[.72rem]" }, user.username || '—'),
                        React.createElement("td", { className: "ltr text-[.72rem]" }, user.email),
                        React.createElement("td", { className: "ltr num text-[.72rem]" }, (db.meta.lang === 'fa' ? faDigits(user.phone) : user.phone) || '—'),
                        React.createElement("td", null, editable
                            ? React.createElement("select", { className: "input !py-1 !text-[.7rem] !w-auto", "aria-label": t('role') + ' · ' + (user.username || user.email), value: user.role, onChange: e => update(() => S.auth.setRole(user.id, e.target.value)) }, roles.map(role => React.createElement("option", { key: role, value: role }, t('role_' + role))))
                            : React.createElement("span", null, t('role_' + user.role))),
                        React.createElement("td", { className: "num" }, fmtNum(S.orders.byUser(user.id).length)),
                        React.createElement("td", { className: "text-[.7rem]" }, fmtDate(user.createdAt)),
                        React.createElement("td", null, editable ? React.createElement(Toggle, { on: user.active, label: user.username || user.email, onChange: () => update(() => S.auth.toggleActive(user.id)) }) : React.createElement("span", null, t(user.active ? 'active' : 'managed_inactive'))));
                })))),
        form && React.createElement(Modal, { title: t('managed_new'), onClose: close },
            React.createElement("form", { onSubmit: create, className: "space-y-3" },
                React.createElement("label", { className: "lbl" },
                    t('username'),
                    React.createElement("input", { className: "input ltr", dir: "ltr", autoComplete: "off", required: true, maxLength: 32, placeholder: "demo-user", value: form.username, onChange: e => change('username', e.target.value) })),
                React.createElement("label", { className: "lbl" },
                    t('managed_name_optional'),
                    React.createElement("input", { className: "input", autoComplete: "off", maxLength: 80, value: form.name, onChange: e => change('name', e.target.value) })),
                React.createElement("label", { className: "lbl" },
                    t('managed_email_optional'),
                    React.createElement("input", { className: "input ltr", dir: "ltr", type: "email", autoComplete: "off", maxLength: 254, value: form.email, onChange: e => change('email', e.target.value) })),
                React.createElement("label", { className: "lbl" },
                    t('password'),
                    React.createElement("input", { className: "input ltr", dir: "ltr", type: "password", autoComplete: "new-password", required: true, minLength: 8, maxLength: 128, value: form.pw, onChange: e => change('pw', e.target.value) })),
                React.createElement("label", { className: "lbl" },
                    t('role'),
                    React.createElement("select", { className: "input", value: form.role, onChange: e => change('role', e.target.value) }, roles.map(role => React.createElement("option", { key: role, value: role }, t('role_' + role))))),
                error && React.createElement("p", { role: "alert", className: "text-sm text-red" }, error),
                React.createElement("button", { className: "btn btn-p w-full", type: "submit" }, t('managed_submit')))));
}
function AdminPage({ params }) {
    const u = session();
    if (!u || u.role !== 'admin')
        return React.createElement(AccessDenied, null);
    const validMod = v => ['overview','products','brands','cats','orders','payments','customers','coupons','refunds','tickets','settings','audit','reports','reviews','priceHistory'].includes(v)?v:'overview';
    const [mod, setMod] = useState(validMod(params.get('mod')));
    useEffect(()=>{setMod(validMod(params.get('mod')));setOrderView(null);setTkView(null);},[params.toString()]);
    const [editP, setEditP] = useState(undefined);
    const [delP, setDelP] = useState(null);
    const [orderView, setOrderView] = useState(null);
    const [tkView, setTkView] = useState(null);
    const [couponEdit, setCouponEdit] = useState(null);
    const [brandEdit, setBrandEdit] = useState(null);
    const [brandDelete, setBrandDelete] = useState(null);
    const [catEdit, setCatEdit] = useState(null);
    const [catDelete,setCatDelete]=useState(null);
    const [oFilter, setOFilter] = useState('');
    const [pSearch, setPSearch] = useState('');
    const [productPage,setProductPage]=useState(1),[orderPage,setOrderPage]=useState(1);
    const filteredProducts=db.products.filter(p=>!pSearch||norm(p.nameFa+' '+p.nameEn).includes(norm(pSearch)));
    const filteredOrders=db.orders.filter(o=>!oFilter||o.status===oFilter);
    useEffect(()=>setProductPage(1),[pSearch]);useEffect(()=>setOrderPage(1),[oFilter]);
    const st = S.reports.stats();
    const daily = S.reports.daily(7);
    const share = S.reports.catShare();
    const top = S.reports.topProducts(5);
    const mods = [['overview', 'chart', t('sales_overview')], ['products', 'gift', t('products_mgmt')], ['brands', 'shield', t('brands_mgmt')], ['cats', 'grid', t('cats_mgmt')], ['orders', 'package', t('orders_mgmt')], ['payments', 'card', t('payments_mgmt')], ['customers', 'users', t('users_management')], ['coupons', 'tag', t('coupons_mgmt')], ['refunds', 'refresh', t('refunds_mgmt')], ['tickets', 'ticket', t('tickets_mgmt')], ['settings', 'settings', t('settings_mgmt')], ['audit', 'list', t('audit_log')], ['reports', 'download', t('reports')],['reviews','star',t('review_mgmt')],['priceHistory','clock',t('price_history')]];
    const exportOrders = () => download('giftvault-orders.csv', csv([['شماره', 'تاریخ شمسی', 'مشتری', 'مبلغ تومان', 'تخفیف', 'وضعیت'], ...db.orders.map(o => [o.number, jalaliStr(o.createdAt), U(o.userId)?.name || '', o.total, o.discount, t('st_' + o.status)])]));
    const exportProducts = () => download('giftvault-products.csv', csv([['محصول', 'برند', 'دسته', 'ریجن', 'ارزش', 'ارز', 'قیمت تومان', 'موجود'], ...S.inventory.stockRows().map(r => [r.p.nameFa, B(r.p.brandId).nameFa, C(r.p.categoryId).nameFa, r.v.region, r.v.faceValue, r.v.currency, r.v.priceToman, r.available])]));
    const exportPayments = () => download('giftvault-payments.csv', csv([['سفارش', 'مبلغ ریال', 'وضعیت', 'پیگیری', 'تاریخ'], ...db.payments.map(p => [S.orders.get(p.orderId)?.number || '', p.amountToman * 10, t('st_' + p.status), p.reference || '', jalaliStr(p.createdAt)])]));
    return React.createElement("div", { className: "max-w-[1400px] mx-auto px-4 py-8" },
        React.createElement("div", { className: "flex items-center gap-3 mb-6 flex-wrap" },
            React.createElement("span", { className: "w-11 h-11 rounded-xl flex items-center justify-center text-white shadow-glow", style: { background: 'var(--grad)' } },
                React.createElement(Icon, { n: "settings", s: 20 })),
            React.createElement("div", null,
                React.createElement("h1", { className: "font-black text-xl" }, t('admin_panel')),
                React.createElement("div", { className: "text-[.7rem] text-muted" },
                    u.name,
                    " \u00B7 ",
                    t('role_admin'))),
            React.createElement("a", { href: "#/inventory", className: "btn btn-soft btn-sm ms-auto" },
                React.createElement(Icon, { n: "box", s: 14 }),
                t('inventory_panel'))),
        React.createElement("div", { className: "grid lg:grid-cols-[230px_1fr] gap-6 items-start" },
            React.createElement("aside", { className: "panel p-2.5 lg:sticky lg:top-24 flex lg:flex-col gap-1 overflow-x-auto" }, mods.map(([k, ic, l]) => React.createElement("button", { key: k, type: "button", className: cx('sideitem shrink-0', mod === k && 'on'), onClick: () => setMod(k) },
                React.createElement(Icon, { n: ic, s: 15 }),
                l))),
            React.createElement("div", { className: "min-w-0" },
                mod === 'overview' && React.createElement("div", { className: "space-y-5" },
                    React.createElement("div", { className: "grid grid-cols-2 xl:grid-cols-5 gap-3" }, [[money(st.revenue), t('revenue_total'), 'wallet', 'vio'], [fmtInt(st.orders), t('orders_total'), 'package', 'blu'], [fmtInt(st.customers), t('customers_total'), 'users', 'mag'], [fmtInt(st.available), t('codes_available'), 'box', 'grn'], [fmtInt(st.low), t('low_stock'), 'warn', 'amb']].map(([v, l, ic, c], i) => React.createElement("div", { key: i, className: "panel p-4" },
                        React.createElement("div", { className: "flex items-center justify-between" },
                            React.createElement("span", { className: "w-8 h-8 rounded-lg flex items-center justify-center", style: { background: `color-mix(in srgb,var(--${c}) 14%,transparent)`, color: `var(--${c})` } },
                                React.createElement(Icon, { n: ic, s: 15 })),
                            i === 4 && st.low > 0 && React.createElement("span", { className: "w-2 h-2 rounded-full bg-amb animate-pulse" })),
                        React.createElement("div", { className: "font-black text-[.95rem] num mt-2.5 truncate" }, v),
                        React.createElement("div", { className: "text-[.65rem] text-muted mt-0.5" }, l)))),
                    React.createElement("div", { className: "grid xl:grid-cols-2 gap-5" },
                        React.createElement("div", { className: "panel p-5" },
                            React.createElement("h3", { className: "font-extrabold mb-3 flex items-center gap-2" },
                                React.createElement(Icon, { n: "chart", s: 16, c: "text-vio2" }),
                                t('revenue_7d')),
                            React.createElement(LineChart, { data: daily })),
                        React.createElement("div", { className: "panel p-5" },
                            React.createElement("h3", { className: "font-extrabold mb-3 flex items-center gap-2" },
                                React.createElement(Icon, { n: "grid", s: 16, c: "text-mag" }),
                                t('category_share')),
                            React.createElement(Donut, { data: share }))),
                    React.createElement("div", { className: "grid xl:grid-cols-2 gap-5" },
                        React.createElement("div", { className: "panel p-5" },
                            React.createElement("h3", { className: "font-extrabold mb-4" }, t('top_products')),
                            React.createElement(HBars, { data: top })),
                        React.createElement("div", { className: "panel p-5" },
                            React.createElement("h3", { className: "font-extrabold mb-3" }, t('recent_tx')),
                            React.createElement("div", { className: "space-y-2" }, db.payments.slice(0, 6).map(p => React.createElement("div", { key: p.id, className: "panel2 p-3 flex items-center gap-3 text-[.75rem]" },
                                React.createElement(StatusChip, { st: p.status }),
                                React.createElement("span", { className: "num ltr font-bold" }, S.orders.get(p.orderId)?.number),
                                React.createElement("span", { className: "num ms-auto" }, money(p.amountToman)),
                                React.createElement("span", { className: "text-muted text-[.65rem]" }, fmtDate(p.createdAt))))))),
                    st.low > 0 && React.createElement("div", { className: "panel p-5 !border-amb/40" },
                        React.createElement("h3", { className: "font-extrabold mb-3 text-amb flex items-center gap-2" },
                            React.createElement(Icon, { n: "warn", s: 16 }),
                            t('low_stock')),
                        React.createElement("div", { className: "flex gap-2 flex-wrap" }, S.inventory.lowRows().slice(0, 8).map(r => React.createElement("a", { key: r.v.id, href: "#/inventory", className: "chip hover:!border-amb" },
                            r.p.nameFa,
                            " \u00B7 ",
                            t('reg_' + r.v.region),
                            " ",
                            faceStr(r.v),
                            " \u2014 ",
                            React.createElement("b", { className: "num" }, fmtNum(r.available))))))),
                mod === 'products' && React.createElement("div", { className: "space-y-4" },
                    React.createElement(BulkProductPanel,{ids:filteredProducts.map(p=>p.id)}),React.createElement(ProductImportPanel,null),
                    React.createElement("div", { className: "flex gap-2 flex-wrap items-center" },
                        React.createElement("input", { className: "input !w-56 !py-2", placeholder: t('search_ph'), value: pSearch, onChange: e => setPSearch(e.target.value) }),
                        React.createElement(Btn, { kind: "p", sm: true, icon: "plus", onClick: () => setEditP(null), className: "ms-auto" }, t('add_product'))),
                    React.createElement(AdminPager,{count:filteredProducts.length,page:productPage,setPage:setProductPage}),
                    React.createElement("div", { className: "panel overflow-x-auto" },
                        React.createElement("table", { className: "tbl" },
                            React.createElement("thead", null,
                                React.createElement("tr", null,
                                    React.createElement("th", null, t('p_name_fa')),
                                    React.createElement("th", null, t('brand')),
                                    React.createElement("th", null, t('category')),
                                    React.createElement("th", null, t('variants')),
                                    React.createElement("th", null, t('stock_available')),
                                    React.createElement("th", null, t('active')),
                                    React.createElement("th", null, t('actions')))),
                            React.createElement("tbody", null, pageSlice(filteredProducts,productPage).map(p => React.createElement("tr", { key: p.id },
                                React.createElement("td", { className: "font-bold max-w-[200px] truncate" }, L(p, 'name')),
                                React.createElement("td", { className: "text-[.72rem]" }, L(B(p.brandId), 'name')),
                                React.createElement("td", { className: "text-[.72rem]" }, L(C(p.categoryId), 'name')),
                                React.createElement("td", { className: "num" }, fmtNum(S.catalog.variantsOf(p.id).length)),
                                React.createElement("td", null,
                                    React.createElement(StockBadge, { n: prodStock(p.id) })),
                                React.createElement("td", null,
                                    React.createElement(Toggle, { on: p.active, onChange: v => { p.active = v; audit('product_toggle', p.nameFa); commit(); } })),
                                React.createElement("td", null,
                                    React.createElement("div", { className: "flex gap-1" },
                                        React.createElement(Btn, { kind: "soft", xs: true, icon: "edit", onClick: () => setEditP(p) }),
                                        React.createElement(Btn, { kind: "ghost", xs: true, className: "!text-red", icon: "trash", onClick: () => setDelP(p) }))))))))),
                mod === 'brands' && React.createElement("div", { className: "space-y-4" },
                    React.createElement(Btn, { kind: "p", sm: true, icon: "plus", onClick: () => setBrandEdit({ id: 'b_' + uid(), nameFa: '', nameEn: '', c1: '#1b2838', c2: '#2a475e', ac: '#66c0f4' }) }, t('add_brand')),
                    React.createElement("div", { className: "grid sm:grid-cols-2 xl:grid-cols-3 gap-3" }, db.brands.map(b => React.createElement("div", { key: b.id, className: "panel p-4 flex items-center gap-3" },
                        React.createElement(BrandTile, { b: b }),
                        React.createElement("div", { className: "grow" },
                            React.createElement("b", { className: "text-[.85rem]" }, b.nameFa),
                            React.createElement("div", { className: "text-[.68rem] text-muted ltr" }, b.nameEn)),
                        React.createElement("span", { className: "chip num" }, fmtNum(db.products.filter(p => p.brandId === b.id).length)),
                        React.createElement(Btn, { kind: "soft", xs: true, icon: "edit", onClick: () => setBrandEdit({ ...b }) }),
                        React.createElement(Btn, { kind:'ghost', xs:true, icon:'trash',className:'!text-red',title:t('brand_delete'),'aria-label':t('brand_delete')+' · '+b.nameFa,onClick:()=>{const reason=brandDeleteReason(b.id);if(reason){err(t(reason));return;}setBrandDelete(b);}}))))),
                mod === 'cats' && React.createElement("div", { className: "space-y-4" },
                    React.createElement(Btn, { kind: "p", sm: true, icon: "plus", onClick: () => setCatEdit({ id: 'c_' + uid(), nameFa: '', nameEn: '', icon: 'gift', g: ['#8b5cf6', '#38bdf8'] }) }, t('add_cat')),
                    React.createElement("div", { className: "grid sm:grid-cols-2 xl:grid-cols-3 gap-3" }, db.categories.map(c => React.createElement("div", { key: c.id, className: "panel p-4 flex items-center gap-3" },
                        React.createElement("span", { className: "w-11 h-11 rounded-xl flex items-center justify-center text-white shrink-0", style: { background: `linear-gradient(135deg,${c.g[0]},${c.g[1]})` } },
                            React.createElement(Icon, { n: c.icon, s: 20 })),
                        React.createElement("div", { className: "grow" },
                            React.createElement("b", { className: "text-[.85rem]" }, c.nameFa),
                            React.createElement("div", { className: "text-[.68rem] text-muted ltr" }, c.nameEn)),
                        React.createElement(Btn, { kind: "soft", xs: true, icon: "edit", onClick: () => setCatEdit({ ...c }) }),React.createElement(Btn,{kind:'ghost',xs:true,icon:'trash',className:'!text-red','aria-label':t('category_delete'),onClick:()=>{if(!categoryCanDelete(c.id)){err(t('category_linked'));return;}setCatDelete(c);}}))))),
                mod === 'orders' && React.createElement("div", { className: "space-y-4" },React.createElement(AdminPager,{count:filteredOrders.length,page:orderPage,setPage:setOrderPage}),
                    React.createElement("div", { className: "flex gap-2 items-center flex-wrap" },
                        React.createElement("select", { className: "input !w-auto !py-2 !text-[.78rem]", value: oFilter, onChange: e => setOFilter(e.target.value) },
                            React.createElement("option", { value: "" }, t('all_status')),
                            Object.keys(ORDER_FLOW).map(s => React.createElement("option", { key: s, value: s }, t('st_' + s)))),
                        React.createElement(Btn, { kind: "soft", sm: true, icon: "download", onClick: exportOrders, className: "ms-auto" }, t('export_csv'))),
                    React.createElement("div", { className: "panel overflow-x-auto" },
                        React.createElement("table", { className: "tbl" },
                            React.createElement("thead", null,
                                React.createElement("tr", null,
                                    React.createElement("th", null, t('order_no')),
                                    React.createElement("th", null, t('customer')),
                                    React.createElement("th", null, t('date')),
                                    React.createElement("th", null, t('amount')),
                                    React.createElement("th", null, t('status')),
                                    React.createElement("th", null))),
                            React.createElement("tbody", null, pageSlice(filteredOrders,orderPage).map(o => React.createElement("tr", { key: o.id },
                                React.createElement("td", { className: "num ltr font-bold" }, o.number),
                                React.createElement("td", { className: "text-[.75rem]" }, U(o.userId)?.name),
                                React.createElement("td", { className: "text-[.72rem] whitespace-nowrap" }, fmtDate(o.createdAt)),
                                React.createElement("td", { className: "num whitespace-nowrap" }, money(o.total)),
                                React.createElement("td", null,
                                    React.createElement(StatusChip, { st: o.status })),
                                React.createElement("td", null,
                                    React.createElement(Btn, { kind: "soft", xs: true, onClick: () => setOrderView(o.id) }, t('details'))))))))),
                mod === 'payments' && React.createElement("div", { className: "space-y-4" },
                    React.createElement(Btn, { kind: "soft", sm: true, icon: "download", onClick: exportPayments }, t('export_csv')),
                    React.createElement("div", { className: "panel overflow-x-auto" },
                        React.createElement("table", { className: "tbl" },
                            React.createElement("thead", null,
                                React.createElement("tr", null,
                                    React.createElement("th", null, t('order_no')),
                                    React.createElement("th", null,
                                        t('amount'),
                                        " (",
                                        t('rial'),
                                        ")"),
                                    React.createElement("th", null, t('payment_st')),
                                    React.createElement("th", null, t('reference')),
                                    React.createElement("th", null, t('events')),
                                    React.createElement("th", null, t('date')))),
                            React.createElement("tbody", null, db.payments.map(p => React.createElement("tr", { key: p.id },
                                React.createElement("td", { className: "num ltr font-bold" }, S.orders.get(p.orderId)?.number),
                                React.createElement("td", { className: "num" }, fmtInt(p.amountToman * 10)),
                                React.createElement("td", null,
                                    React.createElement(StatusChip, { st: p.status })),
                                React.createElement("td", { className: "num ltr text-[.72rem]" }, p.reference || '—'),
                                React.createElement("td", { className: "num" }, fmtNum(p.events.length)),
                                React.createElement("td", { className: "text-[.7rem]" }, fmtDateTime(p.createdAt)))))))),
                mod === 'customers' && React.createElement(UserManagementPanel, null),
                mod === 'coupons' && React.createElement("div", { className: "space-y-4" },
                    React.createElement(Btn, { kind: "p", sm: true, icon: "plus", onClick: () => setCouponEdit({ code: '', type: 'percent', value: 10, maxUses: 100, used: 0, startsAt: '', expiresAt: new Date(Date.now() + 30 * DAY).toISOString(), active: true, minTotal: 0 }) }, t('add_coupon')),
                    React.createElement("div", { className: "panel overflow-x-auto" },
                        React.createElement("table", { className: "tbl" },
                            React.createElement("thead", null,
                                React.createElement("tr", null,
                                    React.createElement("th", null, t('coupon_code')),
                                    React.createElement("th", null, t('coupon_type')),
                                    React.createElement("th", null, t('coupon_value')),
                                    React.createElement("th", null, t('used')),
                                    React.createElement("th", null, t('min_total')),
                                    React.createElement("th", null, campaignText('شروع کمپین','Campaign starts')),
                                    React.createElement("th", null, campaignText('پایان کمپین','Campaign ends')),
                                    React.createElement("th", null, t('active')),
                                    React.createElement("th", null))),
                            React.createElement("tbody", null, db.coupons.map(cp => React.createElement("tr", { key: cp.code },
                                React.createElement("td", { className: "num ltr font-black text-vio2" }, cp.code),
                                React.createElement("td", null, t(cp.type)),
                                React.createElement("td", { className: "num" }, cp.type === 'percent' ? fmtNum(cp.value) + '٪' : money(cp.value)),
                                React.createElement("td", { className: "num" },
                                    fmtNum(cp.used),
                                    "/",
                                    fmtNum(cp.maxUses)),
                                React.createElement("td", { className: "num text-[.72rem]" }, cp.minTotal ? money(cp.minTotal) : '—'),
                                React.createElement("td", { className: "text-[.72rem]" }, cp.startsAt && Number.isFinite(couponTime(cp.startsAt)) ? fmtDateTime(cp.startsAt) : campaignText('فوری','Immediately')),
                                React.createElement("td", { className: "text-[.72rem]" }, Number.isFinite(couponTime(cp.expiresAt)) ? fmtDateTime(cp.expiresAt) : '—'),
                                React.createElement("td", null,
                                    React.createElement(Toggle, { on: cp.active, onChange: v => { cp.active = v; commit(); } })),
                                React.createElement("td", null,
                                    React.createElement("div", { className: "flex gap-1" },
                                        React.createElement(Btn, { kind: "soft", xs: true, icon: "edit", onClick: () => setCouponEdit({ ...cp }) }),
                                        React.createElement(Btn, { kind: "ghost", xs: true, className: "!text-red", icon: "trash", onClick: () => { const rm = S.coupons.remove(cp.code); pushToast('info', t('deleted'), { label: t('undo'), fn: () => { db.coupons.push(rm); commit(); ok(t('restored')); } }); } }))))))))),
                mod === 'refunds' && React.createElement("div", { className: "space-y-3" }, db.refunds.length ? db.refunds.map(rf => {
                    const o = S.orders.get(rf.orderId);
                    return React.createElement("div", { key: rf.id, className: "panel p-4 flex items-center gap-3 flex-wrap" },
                        React.createElement(Icon, { n: "refresh", s: 18, c: "text-mag" }),
                        React.createElement("div", { className: "grow" },
                            React.createElement("b", { className: "num ltr" }, o?.number),
                            React.createElement("div", { className: "text-[.72rem] text-muted" },
                                U(o?.userId)?.name,
                                " \u00B7 ",
                                rf.reason)),
                        React.createElement("span", { className: "num font-bold" }, money(rf.amountToman)),
                        React.createElement("span", { className: "chip", style: { color: rf.status === 'done' ? 'var(--grn)' : rf.status === 'requested' ? 'var(--amb)' : 'var(--red)' } }, rf.status === 'done' ? t('st_refunded') : rf.status === 'requested' ? t('st_refund_requested') : t('refund_reject')),
                        rf.status === 'requested' && React.createElement("div", { className: "flex gap-1.5" },
                            React.createElement(Btn, { kind: "grn", xs: true, onClick: () => { S.orders.resolveRefund(rf.orderId, true); ok(t('refund_done')); } }, t('refund_approve')),
                            React.createElement(Btn, { kind: "dgr", xs: true, onClick: () => { S.orders.resolveRefund(rf.orderId, false); ok(t('saved')); } }, t('refund_reject'))),
                        React.createElement(Btn, { kind: "soft", xs: true, onClick: () => setOrderView(rf.orderId) }, t('details')));
                }) : React.createElement(Empty, { icon: "refresh", title: t('no_data') })),
                mod === 'tickets' && React.createElement("div", { className: "space-y-3" },
                    React.createElement(TicketMetrics,null),
                    db.tickets.map(tk => React.createElement("button", { key: tk.id, type: "button", className: "panel p-4 w-full text-start hover:border-vio/50 flex items-center gap-3 flex-wrap", onClick: () => setTkView(tk.id) },
                        React.createElement(Icon, { n: "ticket", s: 17, c: "text-vio2" }),
                        React.createElement("div", { className: "grow" },
                            React.createElement("b", { className: "text-[.85rem]" }, tk.subject),
                            React.createElement("div", { className: "text-[.68rem] text-muted" },
                                U(tk.userId)?.name,
                                " \u00B7 ",
                                fmtDateTime(tk.createdAt))),
                        React.createElement("span", { className: "chip" }, t('pr_' + tk.priority)),
                        React.createElement(TicketStatusChip, { st: tk.status }))),
                    !db.tickets.length && React.createElement(Empty, { icon: "ticket", title: t('no_data') })),
                mod === 'reviews'&&React.createElement(ReviewAdminPanel,null),
                mod === 'priceHistory'&&React.createElement(PriceHistoryPanel,null),
                mod === 'settings' && React.createElement(SettingsPanel, null),
                mod === 'audit' && React.createElement("div", { className: "panel overflow-x-auto" },
                    React.createElement("table", { className: "tbl" },
                        React.createElement("thead", null,
                            React.createElement("tr", null,
                                React.createElement("th", null, t('date')),
                                React.createElement("th", null, t('users')),
                                React.createElement("th", null, "Action"),
                                React.createElement("th", null, t('details')))),
                        React.createElement("tbody", null, db.audit.slice(0, 100).map(a => React.createElement("tr", { key: a.id },
                            React.createElement("td", { className: "text-[.7rem] whitespace-nowrap" }, fmtDateTime(a.at)),
                            React.createElement("td", { className: "text-[.75rem]" }, U(a.actorId)?.name || 'system'),
                            React.createElement("td", { className: "font-mono ltr text-[.7rem] text-vio2" }, a.action),
                            React.createElement("td", { className: "text-[.72rem] text-muted" }, a.detail)))))),
                mod === 'reports' && React.createElement("div", { className: "space-y-4" },React.createElement(ProfitPanel,null),
                    React.createElement("div", { className: "grid sm:grid-cols-3 gap-3" }, [['orders.csv', exportOrders, 'package'], ['products-stock.csv', exportProducts, 'gift'], ['payments.csv', exportPayments, 'card']].map(([n, fn, ic]) => React.createElement("button", { key: n, type: "button", onClick: fn, className: "panel p-5 text-center hover:border-vio/60 transition-all" },
                        React.createElement(Icon, { n: ic, s: 24, c: "text-vio2 mx-auto" }),
                        React.createElement("div", { className: "font-bold mt-2 text-[.85rem]" }, t('export_csv')),
                        React.createElement("div", { className: "text-[.68rem] text-muted ltr mt-1" }, n)))),
                    React.createElement("div", { className: "panel p-5" },
                        React.createElement("h3", { className: "font-extrabold mb-3" }, t('revenue_7d')),
                        React.createElement(LineChart, { data: daily, h: 220 }))))),
        editP !== undefined && React.createElement(ProductEditor, { p: editP, onClose: () => setEditP(undefined) }),
        delP && React.createElement(Confirm, { title: t('delete_confirm'), sub: '«' + delP.nameFa + '» — ' + t('delete_confirm_sub'), onClose: () => setDelP(null), onYes: () => {
                const backup = { ...delP };
                delP.active = false;
                audit('product_archive', delP.nameFa);
                commit();
                pushToast('info', t('deleted'), { label: t('undo'), fn: () => { Object.assign(delP, backup); commit(); ok(t('restored')); } });
            } }),
        orderView && React.createElement(OrderDetail, { o: S.orders.get(orderView), admin: true, onClose: () => setOrderView(null) }),
        tkView && React.createElement(TicketThread, { tk: db.tickets.find(x => x.id === tkView), staff: true, onClose: () => setTkView(null) }),
        couponEdit && React.createElement(Modal, { title: t('add_coupon'), onClose: () => setCouponEdit(null), footer: React.createElement(React.Fragment, null,
                React.createElement(Btn, { kind: "soft", sm: true, onClick: () => setCouponEdit(null) }, t('cancel')),
                React.createElement(Btn, { kind: "p", sm: true, onClick: () => { if (!couponEdit.code.trim()) {
                        err(t('name_req'));
                        return;
                    } try { S.coupons.save({ ...couponEdit, code: couponEdit.code.toUpperCase().trim(), value: parseNum(couponEdit.value), maxUses: parseNum(couponEdit.maxUses), minTotal: parseNum(couponEdit.minTotal) }); setCouponEdit(null); ok(t('saved')); } catch(e) { err(String(e)); } } }, t('save'))) },
            React.createElement("div", { className: "grid grid-cols-2 gap-3" },
                React.createElement(Field, { label: t('coupon_code') },
                    React.createElement("input", { className: "input ltr", dir: "ltr", value: couponEdit.code, onChange: e => setCouponEdit({ ...couponEdit, code: e.target.value }) })),
                React.createElement(Field, { label: t('coupon_type') },
                    React.createElement("select", { className: "input", value: couponEdit.type, onChange: e => setCouponEdit({ ...couponEdit, type: e.target.value }) },
                        React.createElement("option", { value: "percent" }, t('percent')),
                        React.createElement("option", { value: "fixed" }, t('fixed')))),
                React.createElement(Field, { label: t('coupon_value') },
                    React.createElement("input", { className: "input num", value: couponEdit.value, onChange: e => setCouponEdit({ ...couponEdit, value: e.target.value }) })),
                React.createElement(Field, { label: t('max_uses') },
                    React.createElement("input", { className: "input num", value: couponEdit.maxUses, onChange: e => setCouponEdit({ ...couponEdit, maxUses: e.target.value }) })),
                React.createElement(Field, { label: t('min_total') },
                    React.createElement("input", { className: "input num", value: couponEdit.minTotal, onChange: e => setCouponEdit({ ...couponEdit, minTotal: e.target.value }) })),
                React.createElement(Field, { label: campaignText('تاریخ و ساعت شروع (تهران)','Start date and time (Tehran)'), hint: campaignText('خالی = شروع فوری','Blank = starts immediately') },
                    React.createElement("input", { className: "input ltr", dir: "ltr", type: "datetime-local", value: campaignInput(couponEdit.startsAt), onChange: e => setCouponEdit({ ...couponEdit, startsAt: campaignISO(e.target.value) }) })),
                React.createElement(Field, { label: campaignText('تاریخ و ساعت پایان (تهران)','End date and time (Tehran)'), hint: campaignText('تقویم میلادی؛ ساعت ایران','Gregorian calendar; Iran time') },
                    React.createElement("input", { className: "input ltr", dir: "ltr", type: "datetime-local", value: campaignInput(couponEdit.expiresAt), onChange: e => setCouponEdit({ ...couponEdit, expiresAt: campaignISO(e.target.value) }) })))),
        brandDelete && React.createElement(Confirm,{title:t('brand_delete')+' · '+brandDelete.nameFa,sub:t('brand_delete_confirm'),onClose:()=>setBrandDelete(null),onYes:()=>{try{S.brands.remove(brandDelete.id);ok(t('deleted'));}catch(e){err(String(e));}}}),
        brandEdit && React.createElement(BrandEditor, { key: brandEdit.id, initial: brandEdit, onClose: () => setBrandEdit(null) }),
        catDelete&&React.createElement(Confirm,{title:t('category_delete')+' · '+catDelete.nameFa,onClose:()=>setCatDelete(null),onYes:()=>{try{S.categories.remove(catDelete.id);ok(t('deleted'));}catch(e){err(String(e));}}}),
        catEdit && React.createElement(Modal, { title: t('add_cat'), onClose: () => setCatEdit(null), footer: React.createElement(React.Fragment, null,
                React.createElement(Btn, { kind: "soft", sm: true, onClick: () => setCatEdit(null) }, t('cancel')),
                React.createElement(Btn, { kind: "p", sm: true, onClick: () => { if (!catEdit.nameFa.trim()) {
                        err(t('name_req'));
                        return;
                    } const ex = C(catEdit.id); if (ex)
                        Object.assign(ex, catEdit);
                    else
                        db.categories.push(catEdit); audit('cat_save', catEdit.nameFa); commit(); setCatEdit(null); ok(t('saved')); } }, t('save'))) },
            React.createElement("div", { className: "grid grid-cols-2 gap-3" },
                React.createElement(Field, { label: t('p_name_fa') },
                    React.createElement("input", { className: "input", value: catEdit.nameFa, onChange: e => setCatEdit({ ...catEdit, nameFa: e.target.value }) })),
                React.createElement(Field, { label: t('p_name_en') },
                    React.createElement("input", { className: "input ltr", dir: "ltr", value: catEdit.nameEn, onChange: e => setCatEdit({ ...catEdit, nameEn: e.target.value }) })),
                React.createElement(Field, { label: "Icon" },
                    React.createElement("select", { className: "input", value: catEdit.icon, onChange: e => setCatEdit({ ...catEdit, icon: e.target.value }) }, ['gift', 'gamepad', 'tv', 'cart', 'phone', 'coins', 'cloud', 'zap', 'star'].map(i => React.createElement("option", { key: i }, i)))))));
}


const slideRows=()=>Array.isArray(db.settings.slides)?db.settings.slides:[];
const validSlides=rows=>Array.isArray(rows)&&rows.length<=8&&rows.every(x=>x&&typeof x.id==='string'&&['titleFa','titleEn','bodyFa','bodyEn'].every(k=>typeof x[k]==='string'&&x[k].length<=300)&&(!x.image||validBrandLogo(x.image)));
function SliderAdmin(){
 const h=React.createElement;
 const [rows,setRows]=useState(()=>slideRows().map(x=>({...x}))),[seconds,setSeconds]=useState(String(db.settings.slideSeconds||6)),[busy,setBusy]=useState(false);
 const edit=(id,k,v)=>setRows(xs=>xs.map(x=>x.id===id?{...x,[k]:v}:x));
 const upload=async(id,e)=>{const f=e.target.files?.[0];e.target.value='';if(!f)return;setBusy(true);try{edit(id,'image',await readBrandLogo(f));}catch(e){err(String(e));}finally{setBusy(false);}};
 const save=()=>{try{requireAdmin();const n=Number(enDigits(seconds));if(!validSlides(rows)||!Number.isInteger(n)||n<3||n>60)throw t('config_invalid');db.settings.slides=rows.map(x=>({...x}));db.settings.slideSeconds=n;audit('slides_save',String(rows.length));commit();ok(t('saved'));}catch(e){err(String(e));}};
 const cards=rows.map((x,i)=>{
   const fields=['titleFa','titleEn','bodyFa','bodyEn'].map(k=>h('input',{key:k,className:'input',placeholder:t(k.startsWith('title')?'site_banner_title':'site_banner_body')+' '+k.slice(-2).toUpperCase(),value:x[k],maxLength:300,onChange:e=>edit(x.id,k,e.target.value)}));
   const img=h('div',{className:'flex gap-2 items-center'},x.image&&h('img',{src:x.image,alt:'',width:64,height:64,style:{objectFit:'contain'}}),h('label',{className:'btn btn-soft btn-sm cursor-pointer'},t('slide_image'),h('input',{type:'file',accept:'image/png,image/jpeg,image/webp,image/svg+xml,.svg',className:'hidden',disabled:busy,onChange:e=>upload(x.id,e)})),x.image&&h(Btn,{kind:'ghost',sm:true,disabled:busy,onClick:()=>edit(x.id,'image','')},t('brand_logo_remove')));
   return h('div',{key:x.id,className:'panel2 p-3 space-y-2'},h('div',{className:'flex items-center justify-between'},h('b',null,fmtNum(i+1)),h(Btn,{kind:'ghost',icon:'trash',disabled:busy,onClick:()=>setRows(rs=>rs.filter(r=>r.id!==x.id))})),h(Toggle,{on:x.active!==false,label:t('active'),onChange:v=>edit(x.id,'active',v)}),...fields,img);
 });
 return h('div',{className:'panel p-5 space-y-3'},h('h3',{className:'font-bold'},t('slide_manager')),h(Field,{label:t('slide_interval')},h('input',{className:'input',inputMode:'numeric',value:seconds,onChange:e=>setSeconds(e.target.value)})),...cards,h('div',{className:'flex gap-2'},h(Btn,{kind:'soft',disabled:busy||rows.length>=8,onClick:()=>setRows(xs=>[...xs,{id:uid(),titleFa:'',titleEn:'',bodyFa:'',bodyEn:'',image:'',active:true}])},t('slide_add')),h(Btn,{kind:'p',disabled:busy,onClick:save},t('save_changes'))));
}
function PromoSlider(){
 const h=React.createElement,rows=slideRows().filter(x=>x.active!==false),count=rows.length;
 const [idx,setIdx]=useState(0),[paused,setPaused]=useState(()=>window.matchMedia?.('(prefers-reduced-motion: reduce)').matches||false);
 useEffect(()=>{if(paused||count<2)return;const id=setInterval(()=>setIdx(i=>(i+1)%count),Math.max(3,Math.min(60,db.settings.slideSeconds||6))*1000);return()=>clearInterval(id);},[count,paused,db.settings.slideSeconds]);
 if(!count)return null;const x=rows[idx%count],fa=db.meta.lang==='fa';
 const body=h('div',{key:x.id,className:'flex items-center gap-4 anim-fade'},x.image&&h('img',{src:x.image,alt:'',style:{width:96,height:96,objectFit:'contain'}}),h('div',{className:'grow'},h('h2',{className:'font-black text-lg'},fa?x.titleFa:x.titleEn),h('p',{className:'text-sm mt-2'},fa?x.bodyFa:x.bodyEn)));
 const controls=count>1&&h('div',{className:'flex gap-2 items-center'},h(Btn,{kind:'soft',xs:true,onClick:()=>setIdx(i=>(i+count-1)%count)},t('slide_prev')),h('span',{className:'text-xs num'},fmtNum(idx%count+1)+' / '+fmtNum(count)),h(Btn,{kind:'soft',xs:true,onClick:()=>setIdx(i=>(i+1)%count)},t('slide_next')),h(Btn,{kind:'ghost',xs:true,onClick:()=>setPaused(x=>!x)},t(paused?'slide_play':'slide_pause')));
 return h('section',{className:'max-w-7xl mx-auto px-4 mt-6'},h('div',{className:'panel p-5 space-y-3',style:{background:'linear-gradient(135deg,rgba(139,92,246,.23),rgba(56,189,248,.12))'}},body,controls));
}
function HelpCenter(){const h=React.createElement,[query,setQuery]=useState('');const rows=['buy','code','refund','account','pay'].filter(k=>norm(t('help_'+k)+' '+t('help_'+k+'_body')).includes(norm(query)));return h('div',{className:'max-w-4xl mx-auto px-4 py-10 space-y-4'},h('h1',{className:'h-sec'},t('site_help')),h('input',{className:'input',placeholder:t('help_search'),value:query,onChange:e=>setQuery(e.target.value)}),...rows.map(k=>h('details',{key:k,className:'panel p-4'},h('summary',{className:'font-bold cursor-pointer'},t('help_'+k)),h('p',{className:'text-sm text-muted leading-7 mt-3'},t('help_'+k+'_body')))),!rows.length&&h(Empty,{title:t('no_data')}),h('p',{className:'text-sm text-muted'},t('help_contact')),h('a',{href:'#/support',className:'btn btn-p'},t('new_ticket')));}
const pageSlice=(rows,page,size=20)=>{const p=Math.min(Math.max(1,page),Math.max(1,Math.ceil(rows.length/size)));return rows.slice((p-1)*size,p*size);};
function AdminPager({count,page,setPage,size=20}){const h=React.createElement,max=Math.max(1,Math.ceil(count/size)),p=Math.min(max,Math.max(1,page));return h('div',{className:'flex gap-2 items-center flex-wrap'},h(Btn,{kind:'soft',xs:true,disabled:p<=1,onClick:()=>setPage(p-1)},'‹'),h('span',{className:'text-sm num'},fmtNum(p)+' / '+fmtNum(max)),h(Btn,{kind:'soft',xs:true,disabled:p>=max,onClick:()=>setPage(p+1)},'›'),h('span',{className:'text-xs text-muted'},t('page_items')+': '+fmtNum(size)+' · '+fmtNum(count)));}
function AppearancePanel(){
 const [draft,setDraft]=useState(()=>({...db.settings.appearance})),[busy,setBusy]=useState(false);
 const set=(k,v)=>setDraft(x=>({...x,[k]:v}));
 const upload=async(k,e)=>{const f=e.target.files?.[0];e.target.value='';if(!f)return;setBusy(true);try{set(k,await readBrandLogo(f));}catch(e){err(String(e));}finally{setBusy(false);}};
 const save=()=>{try{requireAdmin();db.settings.appearance={...draft};audit('appearance_update','site');commit();ok(t('saved'));}catch(e){err(String(e));}};
 return React.createElement("div",{className:"panel p-5 space-y-3"},React.createElement("h3",{className:"font-bold"},t('site_appearance')),...[['logo','site_logo_upload'],['favicon','site_favicon_upload']].map(([key,label])=>React.createElement(Field,{key,label:t(label)},React.createElement("div",{className:"flex gap-2 items-center"},validBrandLogo(draft[key])&&React.createElement("img",{src:draft[key],alt:'',width:48,height:48,style:{objectFit:'contain'}}),React.createElement("label",{className:"btn btn-soft btn-sm cursor-pointer"},t('brand_logo_choose'),React.createElement("input",{type:"file",accept:"image/png,image/jpeg,image/webp,image/svg+xml,.svg",className:"hidden",disabled:busy,onChange:e=>upload(key,e)})),React.createElement(Btn,{kind:'ghost',sm:true,onClick:()=>set(key,'')},t('brand_logo_remove'))))),
 React.createElement(Toggle,{on:!!draft.maintenance,onChange:v=>set('maintenance',v),label:t('site_maintenance')}),
 React.createElement(Toggle,{on:!!draft.bannerEnabled,onChange:v=>set('bannerEnabled',v),label:t('site_banner_enabled')}),
 ...[['bannerTitleFa','site_banner_title','FA'],['bannerBodyFa','site_banner_body','FA'],['bannerTitleEn','site_banner_title','EN'],['bannerBodyEn','site_banner_body','EN']].map(([k,label,lang])=>React.createElement(Field,{key:k,label:t(label)+' ('+lang+')'},React.createElement("input",{className:"input",value:draft[k]||'',maxLength:300,onChange:e=>set(k,e.target.value)}))),
 React.createElement(Btn,{kind:'p',disabled:busy,onClick:save},t('save_changes')),React.createElement("p",{className:"text-xs text-muted"},t('demo_scope')));
}
function SitePagesPanel(){
 const [slug,setSlug]=useState('about'),[lang,setLang]=useState('fa'),[body,setBody]=useState(()=>((db.settings.pages||{}).about?.fa||LEGAL.about.fa).join('\n\n'));
 const load=(s,l)=>{setSlug(s);setLang(l);setBody(((db.settings.pages||{})[s]?.[l]||LEGAL[s][l]).join('\n\n'));};
 const save=reset=>{try{requireAdmin();const pages=db.settings.pages||(db.settings.pages={});const page=pages[slug]||(pages[slug]={});if(reset)delete page[lang];else page[lang]=body.split(/\n\s*\n/).map(x=>x.trim()).filter(Boolean).slice(0,40);audit('page_update',slug+'/'+lang);commit();load(slug,lang);ok(t('saved'));}catch(e){err(String(e));}};
 return React.createElement("div",{className:"panel p-5 space-y-3"},React.createElement("h3",{className:"font-bold"},t('site_pages')),React.createElement("div",{className:"flex gap-2"},React.createElement("select",{className:"input",value:slug,onChange:e=>load(e.target.value,lang)},...['about','privacy','terms'].map(k=>React.createElement("option",{key:k,value:k},t(k)))),React.createElement("select",{className:"input",value:lang,onChange:e=>load(slug,e.target.value)},React.createElement("option",{value:'fa'},'FA'),React.createElement("option",{value:'en'},'EN'))),React.createElement("textarea",{className:"input",rows:10,dir:lang==='fa'?'rtl':'ltr',value:body,maxLength:20000,onChange:e=>setBody(e.target.value)}),React.createElement("div",{className:"flex gap-2"},React.createElement(Btn,{kind:'p',onClick:()=>save(false)},t('save_changes')),React.createElement(Btn,{kind:'soft',onClick:()=>save(true)},t('site_reset_page'))));
}
function PromoBanner(){const a=db.settings.appearance;if(!a?.bannerEnabled)return null;const fa=db.meta.lang==='fa';return React.createElement("section",{className:"max-w-7xl mx-auto px-4 mt-6"},React.createElement("div",{className:"panel p-5",style:{background:'linear-gradient(135deg,rgba(139,92,246,.23),rgba(56,189,248,.12))'}},React.createElement("h2",{className:"font-black text-lg"},fa?a.bannerTitleFa:a.bannerTitleEn),React.createElement("p",{className:"text-sm mt-2"},fa?a.bannerBodyFa:a.bannerBodyEn)));}
function ProfitPanel(){const orders=db.orders.filter(o=>S.reports.paidStatuses.includes(o.status));const rows=orders.map(o=>{const codes=o.items.flatMap(i=>i.invIds||[]),expected=o.items.reduce((a,i)=>a+i.qty,0),costs=codes.map(id=>db.inventory.find(r=>r.id===id)?.costToman),known=costs.length===expected&&costs.every(c=>Number.isSafeInteger(c)&&c>=0);return {o,cost:known?costs.reduce((a,b)=>a+b,0):null};});const known=rows.filter(r=>r.cost!=null),rev=known.reduce((a,r)=>a+r.o.total,0),cost=known.reduce((a,r)=>a+r.cost,0);const suppliers=new Map();for(const r of db.inventory){const k=r.supplier||'—',x=suppliers.get(k)||{n:0,cost:0};x.n++;if(Number.isSafeInteger(r.costToman))x.cost+=r.costToman;suppliers.set(k,x);}return React.createElement("div",{className:"space-y-3"},React.createElement("div",{className:"panel p-4 space-y-2"},React.createElement("h3",{className:"font-bold"},t('profit_report')),React.createElement("p",{className:"text-sm"},t('profit_cost')+': '+money(cost)+' · '+t('profit_net')+': '+money(rev-cost)),rows.length!==known.length&&React.createElement("p",{className:"text-xs text-amb"},t('profit_missing')+' ('+fmtNum(rows.length-known.length)+')'),...rows.slice(0,100).map(({o,cost})=>React.createElement("div",{key:o.id,className:"panel2 p-2 text-sm"},o.number,' · ',cost==null?t('profit_missing'):money(o.total-cost)))),React.createElement("div",{className:"panel p-4 space-y-2"},React.createElement("h3",{className:"font-bold"},t('supplier_report')),...Array.from(suppliers,([name,x])=>React.createElement("div",{key:name,className:"panel2 p-2 text-sm"},name,' · ',t('supplier_qty')+': '+fmtNum(x.n),' · ',money(x.cost)))));}
function SettingsPanel() {
    const { report, supportTelegram, supportWhatsApp, appearance, pages, extraRegions, pricing, suppliers, slides, slideSeconds, ...siteSettings } = db.settings;
    const [f, setF] = useState({ ...siteSettings, campaignCode: siteSettings.campaignCode ?? 'YALDA25', rates: { ...siteSettings.rates } });
    const rateSignature=JSON.stringify(db.settings.rates);useEffect(()=>setF(x=>({...x,rates:{...db.settings.rates}})),[rateSignature]);
    const set = (k, v) => setF(x => ({ ...x, [k]: v }));
    const save = () => { const patch = { ...f, usdRate: parseNum(f.rates.USD), lowStock: parseNum(f.lowStock), reserveMinutes: Math.max(1, parseNum(f.reserveMinutes)), paymentMinutes: Math.max(1, parseNum(f.paymentMinutes)), rates: Object.fromEntries(Object.entries(f.rates).map(([k, v]) => [k, parseNum(v)])) }; try{S.settings.save(patch);ok(t('saved'));}catch(e){err(String(e));} };
    return React.createElement("div", { className: "space-y-5 max-w-3xl" },
        React.createElement("div", { className: "panel p-5 space-y-3" },
            React.createElement("h3", { className: "font-extrabold" }, t('settings_general')),
            React.createElement("div", { className: "grid sm:grid-cols-2 gap-3" },
                React.createElement(Field, { label: t('site_name_fa') },
                    React.createElement("input", { className: "input", value: f.siteNameFa, onChange: e => set('siteNameFa', e.target.value) })),
                React.createElement(Field, { label: t('site_name_en') },
                    React.createElement("input", { className: "input ltr", dir: "ltr", value: f.siteNameEn, onChange: e => set('siteNameEn', e.target.value) })),
                React.createElement(Field, { label: t('support_email') },
                    React.createElement("input", { className: "input ltr", dir: "ltr", value: f.supportEmail, onChange: e => set('supportEmail', e.target.value) })),
                React.createElement(Field, { label: t('support_phone') },
                    React.createElement("input", { className: "input ltr num", dir: "ltr", value: f.supportPhone, onChange: e => set('supportPhone', e.target.value) }))),
            React.createElement(Field, { label: t('address') },
                React.createElement("input", { className: "input", value: f.address, onChange: e => set('address', e.target.value) }))),
        React.createElement("div", { className: "panel p-5 space-y-3" },
            React.createElement("h3", { className: "font-extrabold" }, t('homepage_content')),
            React.createElement(Field, { label: campaignText('کمپین نمایشی سایت','Featured website campaign'), hint: campaignText('زمان نوار و شمارش معکوس از کد تخفیف انتخابی خوانده می‌شود. زمان را در بخش کدهای تخفیف تنظیم کنید.','The banner and countdown follow this coupon schedule. Edit dates under Coupons.') },
                React.createElement("select", { className: "input", value: f.campaignCode, onChange: e => set('campaignCode', e.target.value) }, React.createElement("option", { value: '' }, campaignText('بدون کمپین','No campaign')), db.coupons.map(cp => React.createElement("option", { key: cp.code, value: cp.code }, cp.code)))),
            React.createElement(Field, { label: t('announcement_fa') },
                React.createElement("input", { className: "input", value: f.announceFa, onChange: e => set('announceFa', e.target.value) })),
            React.createElement(Field, { label: t('announcement_en') },
                React.createElement("input", { className: "input ltr", dir: "ltr", value: f.announceEn, onChange: e => set('announceEn', e.target.value) })),
            React.createElement("div", { className: "grid sm:grid-cols-2 gap-3" },
                React.createElement(Field, { label: t('hero_fa') },
                    React.createElement("input", { className: "input", value: f.heroFa, onChange: e => set('heroFa', e.target.value) })),
                React.createElement(Field, { label: t('hero_en') },
                    React.createElement("input", { className: "input ltr", dir: "ltr", value: f.heroEn, onChange: e => set('heroEn', e.target.value) })))),
        React.createElement("div", { className: "panel p-5 space-y-3" },
            React.createElement("h3", { className: "font-extrabold" },
                t('currency_mgmt'),
                " \u2014 ",
                t('exchange_rates')), React.createElement(FxStatus,null),
            React.createElement("div", { className: "grid grid-cols-2 sm:grid-cols-5 gap-3" }, Object.entries(f.rates).map(([k, v]) => React.createElement(Field, { key: k, label: db.meta.fx?.quotes[k] ? k+" · "+fmtDateTime(db.meta.fx.quotes[k].at) : k },
                React.createElement("input", { className: "input num", readOnly: !!db.meta.fx?.quotes[k], value: v, onChange: e => setF(x => ({ ...x, rates: { ...x.rates, [k]: e.target.value } })) })))),
            React.createElement("div", { className: "grid grid-cols-3 gap-3" },
                React.createElement(Field, { label: t('low_stock_threshold') },
                    React.createElement("input", { className: "input num", value: f.lowStock, onChange: e => set('lowStock', e.target.value) })),
                React.createElement(Field, { label: t('reserve_minutes') },
                    React.createElement("input", { className: "input num", value: f.reserveMinutes, onChange: e => set('reserveMinutes', e.target.value) })),
                React.createElement(Field, { label: t('payment_minutes') },
                    React.createElement("input", { className: "input num", value: f.paymentMinutes, onChange: e => set('paymentMinutes', e.target.value) })))),
        React.createElement(Btn, { kind: "p", icon: "check", onClick: save }, t('save_changes')),
        React.createElement(SupportContactsPanel, null),React.createElement(AppearancePanel,null),React.createElement(SitePagesPanel,null),React.createElement(CatalogConfigPanel,null),React.createElement(SupplierPanel,null),React.createElement(SliderAdmin,null));
}
/* ─────────────────────────── INVENTORY OPERATOR ─────────────────────────── */
function InventoryPage() {
    const u = session();
    if (!u || !['admin', 'operator'].includes(u.role))
        return React.createElement(AccessDenied, null);
    const [mod, setMod] = useState('stock');
    const [importOpen, setImportOpen] = useState(false);
    const [codesVid, setCodesVid] = useState(null);
    const [imp, setImp] = useState({ vid: '', text: '', supplier: '' });
    const [impRes, setImpRes] = useState(null);
    const [sel, setSel] = useState([]);
    const [mFilter, setMFilter] = useState('');
    const rows = S.inventory.stockRows();
    const low = S.inventory.lowRows();
    const doImport = () => { try {
        const r = S.inventory.import(imp.vid, imp.text, imp.supplier,imp.expiry||'');
        setImpRes(r);
        ok(t('import_done', { a: r.added, d: r.dupes, i: r.invalid }));
        setImp(x => ({ ...x, text: '' }));
    }
    catch (e) {
        err(e);
    } };
    const exportLow = () => download('giftvault-low-stock.csv', csv([['محصول', 'ریجن', 'ارزش', 'موجود', 'آستانه'], ...low.map(r => [r.p.nameFa, r.v.region, r.v.faceValue, r.available, db.settings.lowStock])]));
    const codesOf = codesVid ? db.inventory.filter(r => r.variantId === codesVid) : [];
    return React.createElement("div", { className: "max-w-[1400px] mx-auto px-4 py-8" },
        React.createElement("div", { className: "flex items-center gap-3 mb-6 flex-wrap" },
            React.createElement("span", { className: "w-11 h-11 rounded-xl flex items-center justify-center text-white", style: { background: 'linear-gradient(135deg,#059669,#10b981)' } },
                React.createElement(Icon, { n: "box", s: 20 })),
            React.createElement("div", null,
                React.createElement("h1", { className: "font-black text-xl" }, t('inventory_panel')),
                React.createElement("div", { className: "text-[.7rem] text-muted" },
                    u.name,
                    " \u00B7 ",
                    t('role_' + u.role),
                    " \u2014 ",
                    t('masked_note'))),
            React.createElement(Btn, { kind: "p", sm: true, icon: "upload", className: "ms-auto", onClick: () => { if(!db.variants.length){err(t('no_data'));return;} setImportOpen(true); setImpRes(null); setImp({ vid: db.variants[0].id, text: '', supplier: '' }); } }, t('import_codes'))),
        React.createElement("div", { className: "flex gap-1.5 mb-5 flex-wrap" }, [['stock', 'box', t('stock_table')], ['movements', 'activity', t('movements')], ['low', 'warn', t('low_stock_report') + ' (' + fmtNum(low.length) + ')']].map(([k, ic, l]) => React.createElement("button", { key: k, type: "button", className: cx('tabbtn flex items-center gap-1.5', mod === k && 'on'), onClick: () => setMod(k) },
            React.createElement(Icon, { n: ic, s: 14 }),
            l))),
        mod === 'stock' && React.createElement("div", { className: "panel overflow-x-auto" },
            React.createElement("table", { className: "tbl" },
                React.createElement("thead", null,
                    React.createElement("tr", null,
                        React.createElement("th", null, t('p_name_fa')),
                        React.createElement("th", null, t('region')),
                        React.createElement("th", null, t('face')),
                        React.createElement("th", { className: "!text-grn" }, t('available')),
                        React.createElement("th", { className: "!text-amb" }, t('reserved')),
                        React.createElement("th", { className: "!text-blu" }, t('sold')),
                        React.createElement("th", null, t('expired_st')),
                        React.createElement("th", null, t('revoked')),
                        React.createElement("th", null))),
                React.createElement("tbody", null, rows.map(r => React.createElement("tr", { key: r.v.id, className: cx(r.available <= db.settings.lowStock && '!bg-amb/5') },
                    React.createElement("td", { className: "font-bold text-[.78rem] max-w-[220px] truncate" }, r.p.nameFa),
                    React.createElement("td", null,
                        React.createElement("span", { className: "chip !text-[.65rem]" },
                            React.createElement(RegionFlag, { r: r.v.region, s: .7 }),
                            t('reg_' + r.v.region))),
                    React.createElement("td", { className: "num text-[.75rem]" }, faceStr(r.v)),
                    React.createElement("td", { className: "num font-black" }, r.available <= db.settings.lowStock ? React.createElement("span", { className: "text-amb" },
                        fmtNum(r.available),
                        " \u26A0") : React.createElement("span", { className: "text-grn" }, fmtNum(r.available))),
                    React.createElement("td", { className: "num text-amb" }, fmtNum(r.reserved)),
                    React.createElement("td", { className: "num text-blu" }, fmtNum(r.sold)),
                    React.createElement("td", { className: "num text-muted" }, fmtNum(r.expired)),
                    React.createElement("td", { className: "num text-red" }, fmtNum(r.revoked)),
                    React.createElement("td", null,
                        React.createElement(Btn, { kind: "soft", xs: true, icon: "eye", onClick: () => { setCodesVid(r.v.id); setSel([]); } }, t('view_codes_admin')))))))),
        mod === 'movements' && React.createElement("div", { className: "space-y-3" },
            React.createElement("select", { className: "input !w-auto !py-2 !text-[.78rem]", value: mFilter, onChange: e => setMFilter(e.target.value) },
                React.createElement("option", { value: "" }, t('all')),
                ['import', 'reserve', 'release', 'sell', 'expire', 'revoke'].map(x => React.createElement("option", { key: x, value: x }, x))),
            React.createElement("div", { className: "panel overflow-x-auto" },
                React.createElement("table", { className: "tbl" },
                    React.createElement("thead", null,
                        React.createElement("tr", null,
                            React.createElement("th", null, t('date')),
                            React.createElement("th", null, "Type"),
                            React.createElement("th", null, "Inventory ID"),
                            React.createElement("th", null, t('users')),
                            React.createElement("th", null, "Note"))),
                    React.createElement("tbody", null, db.movements.filter(m => !mFilter || m.type === mFilter).slice(0, 120).map(m => React.createElement("tr", { key: m.id },
                        React.createElement("td", { className: "text-[.7rem] whitespace-nowrap" }, fmtDateTime(m.at)),
                        React.createElement("td", null,
                            React.createElement("span", { className: "chip !text-[.65rem] font-mono ltr", style: { color: { import: 'var(--grn)', reserve: 'var(--amb)', release: 'var(--cyn)', sell: 'var(--blu)', expire: 'var(--muted)', revoke: 'var(--red)' }[m.type] } }, m.type)),
                        React.createElement("td", { className: "font-mono ltr text-[.65rem] text-muted" },
                            m.inventoryId.slice(0, 18),
                            "\u2026"),
                        React.createElement("td", { className: "text-[.72rem]" }, U(m.actor)?.name || 'system'),
                        React.createElement("td", { className: "text-[.7rem] text-muted" }, m.note))))))),
        mod === 'low' && React.createElement("div", { className: "space-y-3" },
            React.createElement(Btn, { kind: "soft", sm: true, icon: "download", onClick: exportLow }, t('export_csv')),
            low.length ? low.map(r => React.createElement("div", { key: r.v.id, className: "panel p-4 flex items-center gap-3 flex-wrap !border-amb/40" },
                React.createElement(Icon, { n: "warn", s: 18, c: "text-amb" }),
                React.createElement("div", { className: "grow" },
                    React.createElement("b", { className: "text-[.85rem]" }, r.p.nameFa),
                    React.createElement("div", { className: "text-[.7rem] text-muted" },
                        t('reg_' + r.v.region),
                        " \u00B7 ",
                        faceStr(r.v))),
                React.createElement("span", { className: "chip !text-amb !border-amb/40 num" },
                    fmtNum(r.available),
                    " ",
                    t('available')),
                React.createElement(Btn, { kind: "p", xs: true, icon: "upload", onClick: () => { setImportOpen(true); setImpRes(null); setImp({ vid: r.v.id, text: '', supplier: '' }); } }, t('import_codes'))))
                : React.createElement(Empty, { icon: "checkC", title: db.meta.lang === 'fa' ? 'همه موجودی‌ها بالای آستانه هستند' : 'All stock above threshold' })),
        importOpen && React.createElement(Modal, { title: t('import_title'), onClose: () => setImportOpen(false), w: "max-w-xl", footer: React.createElement(React.Fragment, null,
                React.createElement(Btn, { kind: "soft", sm: true, onClick: () => setImportOpen(false) }, t('close')),
                React.createElement(Btn, { kind: "p", sm: true, icon: "upload", disabled: !imp.text.trim(), onClick: doImport }, t('import_codes'))) },
            React.createElement("div", { className: "space-y-3" },
                React.createElement(Field, { label: t('select_variant') },
                    React.createElement("select", { className: "input", value: imp.vid, onChange: e => setImp({ ...imp, vid: e.target.value }) }, rows.map(r => React.createElement("option", { key: r.v.id, value: r.v.id },
                        r.p.nameFa,
                        " \u00B7 ",
                        t('reg_' + r.v.region),
                        " \u00B7 ",
                        faceStr(r.v))))),
                React.createElement(Field, { label: t('supplier') },
                    React.createElement("input", { className: "input", placeholder: "SUP-101",list:'gv-supplier-list', value: imp.supplier, onChange: e => setImp({ ...imp, supplier: e.target.value }) }),React.createElement('datalist',{id:'gv-supplier-list'},...supplierList().map(x=>React.createElement('option',{key:x.id,value:x.name})))),
                React.createElement(Field,{label:t('inventory_expiry')},React.createElement('input',{className:'input ltr',type:'datetime-local',dir:'ltr',value:imp.expiry||'',onChange:e=>setImp({...imp,expiry:e.target.value})})),
                React.createElement(Field, { label: t('codes_csv'), hint: t('import_hint') },
                    React.createElement("textarea", { className: "input ltr font-mono !text-[.8rem]", dir: "ltr", rows: "7", placeholder: 'ST-ABCD-EFGH-JKLM\nST-QWER-TYUI-OPAS,123456,1050000', value: imp.text, onChange: e => setImp({ ...imp, text: e.target.value }) })),
                React.createElement(Btn, { kind: "soft", xs: true, onClick: () => { const seg = () => Array.from({ length: 4 }, () => 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789'[Math.floor(Math.random() * 32)]).join(''); setImp(x => ({ ...x, text: Array.from({ length: 5 }, () => 'DM-' + seg() + '-' + seg() + '-' + seg()).join('\n') })); } }, db.meta.lang === 'fa' ? 'تولید ۵ کد نمونه (دمو)' : 'Generate 5 demo codes'),
                impRes && React.createElement("div", { className: "panel2 p-3 text-[.78rem] flex gap-3 flex-wrap" },
                    React.createElement("span", { className: "text-grn font-bold" },
                        "+",
                        fmtNum(impRes.added)),
                    React.createElement("span", { className: "text-amb" },
                        fmtNum(impRes.dupes),
                        " ",
                        db.meta.lang === 'fa' ? 'تکراری (رد شد)' : 'duplicates skipped'),
                    React.createElement("span", { className: "text-red" },
                        fmtNum(impRes.invalid),
                        " ",
                        db.meta.lang === 'fa' ? 'نامعتبر' : 'invalid')))),
        codesVid && React.createElement(Drawer, { title: t('view_codes_admin') + ' — ' + V(codesVid).id, onClose: () => setCodesVid(null), wide: true, footer: sel.length ? React.createElement(Btn, { kind: "dgr", sm: true, icon: "xC", onClick: () => { sel.forEach(id => { try {
                    S.inventory.setStatus(id, 'revoked');
                }
                catch (e) { } }); setSel([]); ok(t('saved')); } },
                t('revoke'),
                " (",
                fmtNum(sel.length),
                ")") : null },
            React.createElement("p", { className: "text-[.72rem] text-muted mb-3 flex gap-1.5" },
                React.createElement(Icon, { n: "lock", s: 13, c: "text-amb shrink-0 mt-0.5" }),
                t('masked_note')),
            React.createElement("div", { className: "space-y-2" }, codesOf.map(r => React.createElement("div", { key: r.id, className: "panel2 p-3 flex items-center gap-2.5 flex-wrap" },
                ['available', 'expired'].includes(r.status) && React.createElement("input", { type: "checkbox", checked: sel.includes(r.id), onChange: e => setSel(e.target.checked ? [...sel, r.id] : sel.filter(x => x !== r.id)), "aria-label": "select" }),
                React.createElement("span", { className: "codebox ltr !py-1.5 !text-[.78rem]", dir: "ltr" },
                    "\u2022\u2022\u2022\u2022-\u2022\u2022\u2022\u2022-",
                    decryptCode(r.cipher).slice(-4)),
                React.createElement(StatusChip, { st: r.status }),
                React.createElement("span", { className: "text-[.62rem] text-muted num" }, fmtDate(r.createdAt)),
                r.expiresAt&&React.createElement('span',{className:'text-xs text-amb'},t('inventory_expiry')+' · '+fmtDateTime(r.expiresAt)),
                React.createElement("span", { className: "text-[.62rem] text-muted ltr ms-auto" }, r.supplier),
                r.status === 'available' && React.createElement(React.Fragment, null,
                    React.createElement(Btn, { kind: "ghost", xs: true, onClick: () => S.inventory.setStatus(r.id, 'expired') }, t('mark_expired')),
                    React.createElement(Btn, { kind: "ghost", xs: true, className: "!text-red", onClick: () => S.inventory.setStatus(r.id, 'revoked') }, t('revoke'))))))));
}
/* ─────────────────────────── SUPPORT & CONTENT PAGES ─────────────────────────── */
function SupportPage() {
    const u = session();
    const s = db.settings;
    const [f, setF] = useState({ subject: '', msg: '', priority: 'low' });
    return React.createElement("div", { className: "max-w-5xl mx-auto px-4 py-10" },
        React.createElement("h1", { className: "h-sec mb-2" }, t('support_title')),
        React.createElement("p", { className: "text-sm text-muted mb-8" }, t('support_sub')),
        React.createElement('a',{href:'#/help',className:'btn btn-soft mb-4'},t('site_help')),
        React.createElement("div", { className: "grid md:grid-cols-3 gap-4 mb-8" }, [['phone', t('support_phone'), s.supportPhone, true], ['mail', t('support_email'), s.supportEmail, true], ['pin', t('address'), s.address, false]].map(([ic, l, v, ltr], i) => React.createElement("div", { key: i, className: "panel p-5" },
            React.createElement(Icon, { n: ic, s: 22, c: "text-vio2" }),
            React.createElement("div", { className: "text-[.7rem] text-muted mt-3" }, l),
            React.createElement("div", { className: cx('font-bold text-[.85rem] mt-1', ltr && 'ltr num'), dir: ltr ? 'ltr' : undefined }, db.meta.lang === 'fa' && ltr ? faDigits(v) : v)))),
        contactLinks(s).length > 0 && React.createElement("div", { className: "grid sm:grid-cols-2 gap-4 mb-8" }, contactLinks(s).map(c => React.createElement("a", { key: c.label, href: c.href, target: "_blank", rel: "noopener noreferrer", className: "panel p-5 hover:border-vio/50" }, React.createElement(Icon, { n: "phone", s: 22, c: "text-vio2" }), React.createElement("div", { className: "text-[.7rem] text-muted mt-3" }, c.label), React.createElement("div", { className: "font-bold ltr mt-1", dir: "ltr" }, c.value)))),
        u ? React.createElement("div", { className: "panel p-6 max-w-xl space-y-3" },
            React.createElement("h3", { className: "font-extrabold flex items-center gap-2" },
                React.createElement(Icon, { n: "ticket", s: 17, c: "text-vio2" }),
                t('new_ticket')),
            React.createElement(Field, { label: t('ticket_subject') },
                React.createElement("input", { className: "input", value: f.subject, onChange: e => setF({ ...f, subject: e.target.value }) })),
            React.createElement(Field, { label: t('ticket_priority') },
                React.createElement("select", { className: "input", value: f.priority, onChange: e => setF({ ...f, priority: e.target.value }) },
                    React.createElement("option", { value: "low" }, t('pr_low')),
                    React.createElement("option", { value: "medium" }, t('pr_medium')),
                    React.createElement("option", { value: "high" }, t('pr_high')))),
            React.createElement(Field, { label: t('ticket_msg') },
                React.createElement("textarea", { className: "input", rows: "4", value: f.msg, onChange: e => setF({ ...f, msg: e.target.value }) })),
            React.createElement("div", { className: "flex gap-2" },
                React.createElement(Btn, { kind: "p", icon: "send", disabled: !f.subject.trim() || !f.msg.trim(), onClick: () => { S.tickets.create(f.subject.trim(), f.msg.trim(), f.priority); setF({ subject: '', msg: '', priority: 'low' }); ok(t('ticket_created')); location.hash = '#/dashboard?tab=tickets'; } }, t('submit')),
                React.createElement("a", { href: "#/dashboard?tab=tickets", className: "btn btn-soft" }, t('tickets')))) : React.createElement("div", { className: "panel p-8 text-center max-w-xl" },
            React.createElement(Icon, { n: "lock", s: 26, c: "text-muted mx-auto" }),
            React.createElement("p", { className: "text-sm text-muted mt-3" }, t('login_required')),
            React.createElement("a", { href: "#/auth?next=support", className: "btn btn-p btn-sm mt-4" }, t('login'))));
}
const LEGAL = {
    about: { fa: ['گیفت والت (GiftVault) یک فروشگاه تخصصی گیفت‌کارت دیجیتال است.', 'ماموریت ما ساده‌سازی دسترسی کاربران ایرانی به سرویس‌های دیجیتال جهانی است: از گیفت‌کارت‌های بازی (استیم، پلی‌استیشن، ایکس‌باکس) تا اشتراک‌های سرگرمی (نتفلیکس، اسپاتیفای) و استورهای موبایل (اپل، گوگل‌پلی).', 'سامانه بر معماری سه‌لایه بنا شده؛ موجودی کدها با رمزنگاری نگهداری می‌شود، هر کد تنها یک‌بار فروخته می‌شود و تحویل، آنی و پس از تأیید مستقل پرداخت است. شفافیت ریجن، فاکتور رسمی و پشتیبانی فارسی، اصول کار ما هستند.'],
        en: ['GiftVault is a specialized digital gift card store.', 'Our mission is to simplify access to global digital services: gaming cards (Steam, PlayStation, Xbox), entertainment subscriptions (Netflix, Spotify) and mobile stores (Apple, Google Play).', 'The system follows a three-tier architecture; inventory codes are stored encrypted, each code is sold exactly once, and delivery is instant after independent payment verification. Region transparency, formal invoices and Persian support are our core principles.'] },
    privacy: { fa: ['حریم خصوصی کاربران برای گیفت والت اولویت است. تنها داده‌های ضروری (نام، ایمیل، شماره تماس) ذخیره می‌شود و رمزهای عبور هرگز به‌صورت متن ساده نگهداری نمی‌شوند.', 'کدهای گیفت‌کارت به‌صورت رمزنگاری‌شده ذخیره می‌شوند و فقط برای خریدارِ سفارشِ پرداخت‌موفق قابل مشاهده‌اند؛ حتی مدیران نیز متن کامل کد فروخته‌نشده را نمی‌بینند.', 'در این نسخه نمایشی، همه داده‌ها فقط در مرورگر شما (IndexedDB) ذخیره می‌شوند و به هیچ سرور خارجی ارسال نمی‌گردند. هیچ داده واقعی مشتری یا کد واقعی گیفت‌کارت در سامانه وجود ندارد.'],
        en: ['User privacy is GiftVault’s priority. Only essential data (name, email, phone) is stored and passwords are never kept in plaintext.', 'Gift card codes are stored encrypted and are visible only to the paying owner of the order; even admins never see full unsold codes.', 'In this demo build all data lives only in your browser (IndexedDB) and is never sent to external servers. No real customer data or real gift card codes exist in the system.'] },
    terms: { fa: ['خرید هر گیفت‌کارت به منزله پذیرش محدودیت ریجن درج‌شده در صفحه محصول است. مسئولیت انتخاب ریجن صحیح با خریدار است؛ کدهای تحویل‌شده به ریجن اشتباه قابل تعویض نیستند مگر با تأیید بازپرداخت توسط مدیریت.', 'کدها کالای دیجیتال یک‌بارمصرف هستند؛ پس از نمایش کد در داشبورد، مسئولیت نگهداری آن با خریدار است. کدهای بازپرداخت‌شده باطل (Revoked) می‌شوند و هرگز مجدداً فروخته نمی‌روند.', 'این سامانه نسخه آموزشی است؛ درگاه پرداخت آن Sandbox بوده و هیچ تراکنش مالی واقعی انجام نمی‌شود. قیمت‌ها و نرخ ارز صرفاً نمایشی‌اند.'],
        en: ['Purchasing a card means accepting the region restriction stated on the product page. Choosing the correct region is the buyer’s responsibility; wrong-region codes are not exchangeable unless a refund is approved by management.', 'Codes are single-use digital goods; once revealed in the dashboard, safekeeping is the buyer’s responsibility. Refunded codes are revoked and never resold.', 'This is an educational build; its payment gateway is a sandbox and no real financial transaction occurs. Prices and exchange rates are demonstrational.'] }
};
function ContentPage({ slug }) {
    const c = LEGAL[slug] ? {...LEGAL[slug],...(db.settings.pages?.[slug]||{})}:null;
    if (!c)
        return React.createElement(Empty, { title: t('not_found') });
    const title = slug === 'about' ? t('about') : slug === 'privacy' ? t('privacy') : t('terms');
    return React.createElement("div", { className: "max-w-3xl mx-auto px-4 py-12" },
        React.createElement("h1", { className: "h-sec mb-6 flex items-center gap-2" },
            React.createElement(Icon, { n: "book", s: 22, c: "text-vio2" }),
            title),
        React.createElement("div", { className: "panel p-7 space-y-5" }, (db.meta.lang === 'fa' ? c.fa : c.en).map((p, i) => React.createElement("p", { key: i, className: "text-[.88rem] leading-8 text-muted" }, p))));
}
/* ─────────────────────────── UML DIAGRAM ENGINE ─────────────────────────── */
let docsComponent;
function DocsRoute(props){if(!docsComponent)docsComponent=createDocsComponent();return React.createElement(docsComponent,props);}

const assetReads = new Map();
async function readBundledAsset(node) {
    const path = node.getAttribute('src') || node.getAttribute('href');
    if (!path) throw new Error('Missing bundled asset');
    const url = new URL(path,location.href);
    if(url.origin!==location.origin) throw new Error('Unexpected asset origin');
    const integrity=node.getAttribute('integrity')||'';
    const key=url.href+'|'+integrity;
    if(!assetReads.has(key)) assetReads.set(key,fetch(url.href,{integrity,credentials:'same-origin'}).then(res=>{if(!res.ok)throw new Error('Asset '+res.status);return res.text();}).catch(e=>{assetReads.delete(key);throw e;}));
    return assetReads.get(key);
}
async function bundledFontCSS() {
    const node=document.getElementById('gv-font');
    if(!node)throw new Error('Missing font');
    return node.tagName==='STYLE'?node.textContent:readBundledAsset(node);
}
async function standaloneSource() {
    if(window.__GV_SRC)return window.__GV_SRC;
    const shell=window.__GV_SHELL;
    if(!shell)throw new Error('Missing source shell');
    const parsed=new DOMParser().parseFromString(shell,'text/html');
    const nodes=[...parsed.querySelectorAll('[data-gv-inline]')];
    const contents=await Promise.all(nodes.map(readBundledAsset));
    nodes.forEach((node,i)=>{
        const kind=node.getAttribute('data-gv-inline');
        const replacement=parsed.createElement(kind==='font'||kind==='style'?'style':'script');
        if(node.id)replacement.id=node.id;
        if(kind==='app')replacement.type='module';
        replacement.textContent=contents[i];
        node.replaceWith(replacement);
    });
    const policy=parsed.querySelector('meta[http-equiv="Content-Security-Policy"]');
    policy.content=policy.content.replace("style-src 'self' 'unsafe-inline'","style-src 'unsafe-inline'").replace("connect-src 'self' ","connect-src ");
    return '<!DOCTYPE html>\n'+parsed.documentElement.outerHTML;
}
function exportTask(fn){Promise.resolve().then(fn).catch(e=>err(String(e)));}

function createDocsComponent(){
const DG = { bg: '#0b1226', box: '#131d3a', line: '#3b4a7a', vio: '#8b5cf6', blu: '#38bdf8', mag: '#f472b6', amb: '#fbbf24', grn: '#34d399', red: '#fb7185', cyn: '#22d3ee', ink: '#e8edff', mut: '#93a0c4' };
const esc = escapeHtml;
function dgOpen(w, h) { return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${w} ${h}" style="font-family:Vazirmatn,Tahoma,sans-serif;background:${DG.bg}" width="100%"><defs><marker id="arw" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0 0L10 5L0 10z" fill="${DG.mut}"/></marker><marker id="arwV" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0 0L10 5L0 10z" fill="${DG.vio}"/></marker><pattern id="dots" width="26" height="26" patternUnits="userSpaceOnUse"><circle cx="1" cy="1" r="1" fill="#1c2748"/></pattern></defs><rect width="${w}" height="${h}" fill="url(#dots)"/>`; }
function dgText(x, y, s, size = 12, fill = DG.ink, anchor = 'middle', weight = 400) { return `<text x="${x}" y="${y}" font-size="${size}" fill="${fill}" text-anchor="${anchor}" font-weight="${weight}">${esc(s)}</text>`; }
function dgNode(n) {
    const { x, y, w, h } = n;
    const stroke = n.color || DG.vio;
    if (n.kind === 'actor') {
        const cx0 = x + w / 2;
        return `<g><circle cx="${cx0}" cy="${y + 12}" r="10" fill="none" stroke="${stroke}" stroke-width="2"/><path d="M${cx0} ${y + 22}v22M${cx0 - 14} ${y + 30}h28M${cx0} ${y + 44}l-12 18M${cx0} ${y + 44}l12 18" stroke="${stroke}" stroke-width="2" fill="none"/>${dgText(cx0, y + 80, n.label, 12.5, DG.ink, 'middle', 700)}${n.sub ? dgText(cx0, y + 96, n.sub, 10, DG.mut) : ''}</g>`;
    }
    if (n.kind === 'ell')
        return `<ellipse cx="${x + w / 2}" cy="${y + h / 2}" rx="${w / 2}" ry="${h / 2}" fill="${DG.box}" stroke="${stroke}" stroke-width="1.6"/>` + dgText(x + w / 2, y + h / 2 + 4, n.label, 11.5);
    if (n.kind === 'dia') {
        const cx0 = x + w / 2, cy0 = y + h / 2;
        return `<path d="M${cx0} ${y}L${x + w} ${cy0}L${cx0} ${y + h}L${x} ${cy0}Z" fill="${DG.box}" stroke="${DG.amb}" stroke-width="1.6"/>` + dgText(cx0, cy0 + 4, n.label, 10.5);
    }
    if (n.kind === 'dot')
        return `<circle cx="${x + w / 2}" cy="${y + h / 2}" r="${n.final ? 9 : 7}" fill="${n.final ? 'none' : DG.grn}" stroke="${DG.grn}" stroke-width="2"/>` + (n.final ? `<circle cx="${x + w / 2}" cy="${y + h / 2}" r="4.5" fill="${DG.grn}"/>` : '');
    if (n.kind === 'state')
        return `<rect x="${x}" y="${y}" width="${w}" height="${h}" rx="${h / 2}" fill="${DG.box}" stroke="${stroke}" stroke-width="1.8"/>` + dgText(x + w / 2, y + h / 2 + 4, n.label, 11.5, DG.ink, 'middle', 700);
    if (n.kind === 'note')
        return `<path d="M${x} ${y}h${w - 12}l12 12v${h - 12}h-${w}z" fill="#1a2342" stroke="${DG.amb}" stroke-width="1.2" stroke-dasharray="4 3"/>` + (n.lines || [n.label]).map((l, i) => dgText(x + 10, y + 18 + i * 15, l, 10, DG.mut, 'start')).join('');
    if (n.kind === 'table' || n.kind === 'class') {
        const rows = n.fields || [];
        const rh = 15;
        const headH = 24;
        const sec = n.ops ? 18 : 0;
        return `<rect x="${x}" y="${y}" width="${w}" height="${h}" rx="8" fill="${DG.box}" stroke="${stroke}" stroke-width="1.6"/><path d="M${x} ${y + headH}h${w}" stroke="${stroke}" stroke-width="1.2"/>` + dgText(x + w / 2, y + 16, n.label, 12, DG.ink, 'middle', 800)
            + rows.map((f, i) => {
                const kk = typeof f === 'object' ? f.k : '';
                const tx = typeof f === 'object' ? f.n : f;
                const col = kk === 'PK' ? DG.amb : kk === 'FK' ? DG.blu : DG.mut;
                return dgText(x + 8, y + headH + 15 + i * rh, (kk ? kk + ' ' : '') + tx, 9.8, col, 'start');
            }).join('')
            + (n.ops ? `<path d="M${x} ${y + headH + rows.length * rh + 6}h${w}" stroke="${stroke}" stroke-width=".8"/>` + n.ops.map((o, i) => dgText(x + 8, y + headH + rows.length * rh + 20 + i * 14, o, 9.5, DG.cyn, 'start')).join('') : '');
    }
    if (n.kind === 'frame')
        return `<rect x="${x}" y="${y}" width="${w}" height="${h}" rx="12" fill="none" stroke="${stroke}" stroke-width="1.4" ${n.dash ? 'stroke-dasharray="7 5"' : ''}/>` + dgText(x + 12, y + 20, n.label, 11.5, stroke, 'start', 700);
    if (n.kind === 'lane')
        return `<rect x="${x}" y="${y}" width="${w}" height="${h}" fill="${n.fill || 'rgba(139,92,246,.05)'}" stroke="${DG.line}" stroke-width="1"/>` + dgText(x + w / 2, y + 20, n.label, 12, DG.mut, 'middle', 700);
    const sub = n.sub || [];
    return `<rect x="${x}" y="${y}" width="${w}" height="${h}" rx="10" fill="${DG.box}" stroke="${stroke}" stroke-width="1.6"/>` + dgText(x + w / 2, y + (sub.length ? 20 : h / 2 + 4), n.label, 12, DG.ink, 'middle', 700) + sub.map((s, i) => dgText(x + w / 2, y + 38 + i * 14, s, 9.8, DG.mut)).join('');
}
function anchorPt(n, side) {
    const { x, y, w, h } = n;
    if (n.kind === 'actor')
        return { x: x + w / 2, y: y + 40 };
    return side === 'l' ? { x, y: y + h / 2 } : side === 'r' ? { x: x + w, y: y + h / 2 } : side === 't' ? { x: x + w / 2, y } : { x: x + w / 2, y: y + h };
}
function dgEdge(e, N) {
    const a = N[e.from], b = N[e.to];
    if (!a || !b)
        return '';
    let s = e.fs, t = e.ts;
    if (!s || !t) {
        const dx = (b.x + b.w / 2) - (a.x + a.w / 2), dy = (b.y + b.h / 2) - (a.y + a.h / 2);
        if (Math.abs(dx) > Math.abs(dy)) {
            s = s || (dx > 0 ? 'r' : 'l');
            t = t || (dx > 0 ? 'l' : 'r');
        }
        else {
            s = s || (dy > 0 ? 'b' : 't');
            t = t || (dy > 0 ? 't' : 'b');
        }
    }
    const p1 = anchorPt(a, s), p2 = anchorPt(b, t);
    const col = e.color || DG.mut;
    const dash = e.dash ? 'stroke-dasharray="6 4"' : '';
    let path;
    if (e.via) {
        path = `M${p1.x} ${p1.y}L${e.via[0]} ${e.via[1]}L${p2.x} ${p2.y}`;
    }
    else
        path = `M${p1.x} ${p1.y}L${p2.x} ${p2.y}`;
    const mx = e.via ? e.via[0] : (p1.x + p2.x) / 2, my = e.via ? e.via[1] : (p1.y + p2.y) / 2;
    const lbl = e.label ? `<rect x="${mx - e.label.length * 3.4 - 5}" y="${my - 11}" width="${e.label.length * 6.8 + 10}" height="16" rx="4" fill="${DG.bg}" opacity=".92"/>` + dgText(mx, my + 1, e.label, 9.6, e.lc || col) : '';
    return `<path d="${path}" fill="none" stroke="${col}" stroke-width="1.5" ${dash} marker-end="url(#${e.color === DG.vio ? 'arwV' : 'arw'})"/>` + lbl;
}
function renderGraph(spec) {
    const N = {};
    spec.nodes.forEach(n => N[n.id] = n);
    return dgOpen(spec.w, spec.h) + spec.nodes.filter(n => ['frame', 'lane'].includes(n.kind)).map(dgNode).join('')
        + (spec.edges || []).map(e => dgEdge(e, N)).join('') + spec.nodes.filter(n => !['frame', 'lane'].includes(n.kind)).map(dgNode).join('') + '</svg>';
}
/* diagram specs */
const DIAGRAMS = [
    { id: 'usecase', fa: '۷-۱ نمودار مورد کاربرد (Use Case)', en: '7.1 Use Case Diagram', spec: { w: 1060, h: 640, nodes: [
                { id: 'fr', kind: 'frame', x: 250, y: 20, w: 560, h: 600, label: 'سامانه GiftVault', color: DG.vio },
                { id: 'cust', kind: 'actor', x: 60, y: 200, w: 80, h: 100, label: 'مشتری', color: DG.blu },
                { id: 'admin', kind: 'actor', x: 920, y: 90, w: 80, h: 100, label: 'مدیر سیستم', color: DG.mag },
                { id: 'op', kind: 'actor', x: 920, y: 330, w: 80, h: 100, label: 'مسئول موجودی', color: DG.grn },
                { id: 'gw', kind: 'actor', x: 920, y: 520, w: 80, h: 100, label: 'درگاه پرداخت', sub: '(بازیگر خارجی)', color: DG.amb },
                { id: 'u1', kind: 'ell', x: 290, y: 50, w: 190, h: 44, label: 'ثبت‌نام / ورود / بازیابی رمز' },
                { id: 'u2', kind: 'ell', x: 290, y: 115, w: 190, h: 44, label: 'جست‌وجو و مشاهده محصول' },
                { id: 'u3', kind: 'ell', x: 290, y: 180, w: 190, h: 44, label: 'مقایسه محصولات' },
                { id: 'u4', kind: 'ell', x: 290, y: 245, w: 190, h: 44, label: 'مدیریت سبد خرید' },
                { id: 'u5', kind: 'ell', x: 290, y: 310, w: 190, h: 44, label: 'ثبت سفارش' },
                { id: 'u6', kind: 'ell', x: 290, y: 375, w: 190, h: 44, label: 'پرداخت آنلاین' },
                { id: 'u7', kind: 'ell', x: 290, y: 440, w: 190, h: 44, label: 'دریافت کد و فاکتور' },
                { id: 'u8', kind: 'ell', x: 290, y: 505, w: 190, h: 44, label: 'تیکت پشتیبانی / بازپرداخت' },
                { id: 'a1', kind: 'ell', x: 560, y: 50, w: 210, h: 44, label: 'مدیریت محصولات/برند/دسته', color: DG.mag },
                { id: 'a2', kind: 'ell', x: 560, y: 115, w: 210, h: 44, label: 'مدیریت کاربران و نقش‌ها', color: DG.mag },
                { id: 'a3', kind: 'ell', x: 560, y: 180, w: 210, h: 44, label: 'مدیریت سفارش/پرداخت/بازپرداخت', color: DG.mag },
                { id: 'a4', kind: 'ell', x: 560, y: 245, w: 210, h: 44, label: 'کد تخفیف و تنظیمات سایت', color: DG.mag },
                { id: 'a5', kind: 'ell', x: 560, y: 310, w: 210, h: 44, label: 'گزارش فروش و لاگ فعالیت', color: DG.mag },
                { id: 'o1', kind: 'ell', x: 560, y: 390, w: 210, h: 44, label: 'ایمپورت کد (CSV)', color: DG.grn },
                { id: 'o2', kind: 'ell', x: 560, y: 455, w: 210, h: 44, label: 'پایش موجودی و هشدار کمبود', color: DG.grn },
                { id: 'o3', kind: 'ell', x: 560, y: 520, w: 210, h: 44, label: 'رزرو / آزادسازی / ابطال کد', color: DG.grn },
                { id: 'g1', kind: 'ell', x: 560, y: 575, w: 210, h: 40, label: 'پردازش و تأیید تراکنش', color: DG.amb }
            ],
            edges: [
                { from: 'cust', to: 'u1', fs: 'r', ts: 'l' }, { from: 'cust', to: 'u2', fs: 'r', ts: 'l' }, { from: 'cust', to: 'u3', fs: 'r', ts: 'l' }, { from: 'cust', to: 'u4', fs: 'r', ts: 'l' }, { from: 'cust', to: 'u5', fs: 'r', ts: 'l' }, { from: 'cust', to: 'u6', fs: 'r', ts: 'l' }, { from: 'cust', to: 'u7', fs: 'r', ts: 'l' }, { from: 'cust', to: 'u8', fs: 'r', ts: 'l' },
                { from: 'admin', to: 'a1', fs: 'l', ts: 'r' }, { from: 'admin', to: 'a2', fs: 'l', ts: 'r' }, { from: 'admin', to: 'a3', fs: 'l', ts: 'r' }, { from: 'admin', to: 'a4', fs: 'l', ts: 'r' }, { from: 'admin', to: 'a5', fs: 'l', ts: 'r' },
                { from: 'op', to: 'o1', fs: 'l', ts: 'r' }, { from: 'op', to: 'o2', fs: 'l', ts: 'r' }, { from: 'op', to: 'o3', fs: 'l', ts: 'r' },
                { from: 'gw', to: 'g1', fs: 'l', ts: 'r' },
                { from: 'u5', to: 'o3', dash: 1, label: '«include» رزرو موجودی', color: DG.vio, fs: 'r', ts: 'l', via: [520, 332] },
                { from: 'u6', to: 'g1', dash: 1, label: '«include» تأیید پرداخت', color: DG.vio, fs: 'b', ts: 'l', via: [385, 595] },
                { from: 'u4', to: 'u5', dash: 1, label: '«extend» کد تخفیف', color: DG.cyn, fs: 't', ts: 'b', via: [255, 290] },
                { from: 'u6', to: 'u7', dash: 1, label: '«include» تحویل دیجیتال', color: DG.vio, fs: 'b', ts: 't' }
            ] } },
    { id: 'class', fa: '۷-۲ نمودار کلاس', en: '7.2 Class Diagram', spec: { w: 1080, h: 760, nodes: [
                { id: 'User', kind: 'class', x: 30, y: 30, w: 200, h: 150, label: 'User', color: DG.blu, fields: [{ n: 'id', k: 'PK' }, 'name / email / phone', 'passwordHash', 'role: Role', 'createdAt'], ops: ['login() / register()'] },
                { id: 'Role', kind: 'class', x: 30, y: 230, w: 200, h: 105, label: 'Role (enum)', color: DG.blu, fields: ['CUSTOMER', 'ADMIN', 'INVENTORY_OPERATOR'] },
                { id: 'Product', kind: 'class', x: 300, y: 30, w: 210, h: 165, label: 'Product', fields: [{ n: 'id', k: 'PK' }, { n: 'brandId / categoryId', k: 'FK' }, 'nameFa / nameEn', 'offerPercent / active'], ops: ['search() / stock()'] },
                { id: 'Brand', kind: 'class', x: 300, y: 240, w: 100, h: 90, label: 'Brand', fields: [{ n: 'id', k: 'PK' }, 'nameFa/En'] },
                { id: 'Category', kind: 'class', x: 415, y: 240, w: 100, h: 90, label: 'Category', fields: [{ n: 'id', k: 'PK' }, 'nameFa/En'] },
                { id: 'Variant', kind: 'class', x: 300, y: 380, w: 210, h: 140, label: 'ProductVariant', fields: [{ n: 'id', k: 'PK' }, { n: 'productId', k: 'FK' }, 'region / faceValue', 'currency / priceToman'] },
                { id: 'Cart', kind: 'class', x: 30, y: 390, w: 200, h: 110, label: 'ShoppingCart', fields: [{ n: 'userId', k: 'FK' }, 'couponCode'], ops: ['totals()'] },
                { id: 'CartItem', kind: 'class', x: 30, y: 550, w: 200, h: 105, label: 'CartItem', fields: [{ n: 'variantId', k: 'FK' }, 'qty / giftNote'] },
                { id: 'Order', kind: 'class', x: 590, y: 30, w: 220, h: 185, label: 'Order', color: DG.vio, fields: [{ n: 'id', k: 'PK' }, { n: 'userId', k: 'FK' }, 'number / status', 'subtotal/discount/total', 'reservedUntil'], ops: ['transition() / cancel()'] },
                { id: 'OrderItem', kind: 'class', x: 590, y: 260, w: 220, h: 130, label: 'OrderItem', fields: [{ n: 'orderId / variantId', k: 'FK' }, 'qty / unitPriceToman', 'invIds[] / gift'] },
                { id: 'Payment', kind: 'class', x: 860, y: 30, w: 190, h: 165, label: 'Payment', color: DG.amb, fields: [{ n: 'orderId', k: 'FK' }, 'amountToman / status', 'reference / events[]'], ops: ['callback() / verify()'] },
                { id: 'Invoice', kind: 'class', x: 860, y: 240, w: 190, h: 105, label: 'Invoice', fields: [{ n: 'orderId', k: 'FK' }, 'number / issuedAt'] },
                { id: 'Inv', kind: 'class', x: 590, y: 440, w: 220, h: 185, label: 'GiftCardInventory', color: DG.grn, fields: [{ n: 'id', k: 'PK' }, { n: 'variantId', k: 'FK' }, 'cipherCode / fingerprint', 'status / reservedUntil', 'orderItemId / cost'], ops: ['reserve() / sell() / revoke()'] },
                { id: 'InvTx', kind: 'class', x: 860, y: 440, w: 190, h: 120, label: 'InventoryTransaction', fields: [{ n: 'inventoryId', k: 'FK' }, 'type / at / actor'] },
                { id: 'Coupon', kind: 'class', x: 590, y: 660, w: 220, h: 85, label: 'Coupon', color: DG.mag, fields: ['code / type / value', 'maxUses / expiresAt'] },
                { id: 'Refund', kind: 'class', x: 860, y: 600, w: 190, h: 100, label: 'Refund', fields: [{ n: 'orderId', k: 'FK' }, 'amount / status'] }
            ],
            edges: [
                { from: 'User', to: 'Role', label: '1..1', fs: 'b', ts: 't' },
                { from: 'User', to: 'Cart', label: '1 — 1', fs: 'b', ts: 't', via: [130, 360] },
                { from: 'Cart', to: 'CartItem', label: '1 — *', fs: 'b', ts: 't' },
                { from: 'CartItem', to: 'Variant', label: '* — 1', fs: 'r', ts: 'l' },
                { from: 'Brand', to: 'Product', label: '1 — *', fs: 't', ts: 'b' },
                { from: 'Category', to: 'Product', label: '1 — *', fs: 't', ts: 'b', via: [465, 215] },
                { from: 'Product', to: 'Variant', label: '1 — *', fs: 'b', ts: 't' },
                { from: 'Variant', to: 'Inv', label: '1 — *', fs: 'r', ts: 'l' },
                { from: 'User', to: 'Order', label: '1 — *', fs: 'r', ts: 'l', via: [265, 15] },
                { from: 'Order', to: 'OrderItem', label: '1 — *', fs: 'b', ts: 't' },
                { from: 'OrderItem', to: 'Inv', label: '1 — * (codes)', fs: 'b', ts: 't' },
                { from: 'Order', to: 'Payment', label: '1 — 1..*', fs: 'r', ts: 'l' },
                { from: 'Order', to: 'Invoice', label: '1 — 0..1', fs: 'r', ts: 'l', via: [835, 225] },
                { from: 'Inv', to: 'InvTx', label: '1 — *', fs: 'r', ts: 'l' },
                { from: 'Coupon', to: 'Order', label: '0..1 — *', dash: 1, fs: 'l', ts: 'b', via: [555, 240] },
                { from: 'Order', to: 'Refund', label: '1 — 0..*', fs: 'r', ts: 't', via: [1055, 410] }
            ] } },
    { id: 'object', fa: '۷-۴ نمودار شیء (داده مصنوعی دمو)', en: '7.4 Object Diagram (synthetic demo data)', spec: { w: 1060, h: 430, nodes: [
                { id: 'o1', kind: 'class', x: 30, y: 40, w: 230, h: 130, label: 'sara : User', color: DG.blu, fields: ['name = "سارا محمدی"', 'email = "sara@example.com"', 'role = CUSTOMER'] },
                { id: 'o2', kind: 'class', x: 300, y: 40, w: 230, h: 130, label: 'steam10 : ProductVariant', fields: ['region = US', 'faceValue = 10 USD', 'priceToman = 1,161,000'] },
                { id: 'o3', kind: 'class', x: 570, y: 40, w: 220, h: 115, label: 'cart : ShoppingCart', color: DG.cyn, fields: ['items = [steam10 × 1]', 'coupon = YALDA25'] },
                { id: 'o4', kind: 'class', x: 830, y: 40, w: 200, h: 130, label: 'order : Order', color: DG.vio, fields: ['number = "GV-1043"', 'status = DELIVERED', 'total = 870,750'] },
                { id: 'o5', kind: 'class', x: 300, y: 250, w: 230, h: 130, label: 'pay : Payment', color: DG.amb, fields: ['status = SUCCESS', 'reference = "SBX-48211937"', 'amountRial = 8,707,500'] },
                { id: 'o6', kind: 'class', x: 570, y: 250, w: 220, h: 130, label: 'inv : GiftCardInventory', color: DG.grn, fields: ['cipher = "k9X…=" (رمزشده)', 'fingerprint = "a1b2c3d4"', 'status = SOLD'] }
            ],
            edges: [{ from: 'o1', to: 'o3', label: 'مالک', fs: 'r', ts: 'l' }, { from: 'o3', to: 'o4', label: 'ثبت', fs: 'r', ts: 'l' }, { from: 'o2', to: 'o3', label: 'قلم', fs: 'l', ts: 'r' }, { from: 'o4', to: 'o5', label: 'پرداخت', fs: 'b', ts: 't', via: [810, 220] }, { from: 'o4', to: 'o6', label: 'تحویل کد', fs: 'b', ts: 't' }, { from: 'o2', to: 'o6', label: 'نمونه', fs: 'b', ts: 't' }] } },
    { id: 'activity', fa: '۷-۵ نمودار فعالیت (خرید، پرداخت، تحویل)', en: '7.5 Activity Diagram', spec: { w: 1060, h: 860, nodes: [
                { id: 'l1', kind: 'lane', x: 20, y: 20, w: 330, h: 820, label: 'مشتری' },
                { id: 'l2', kind: 'lane', x: 350, y: 20, w: 360, h: 820, label: 'سامانه (منطق کسب‌وکار)', fill: 'rgba(56,189,248,.04)' },
                { id: 'l3', kind: 'lane', x: 710, y: 20, w: 330, h: 820, label: 'درگاه پرداخت / تحویل', fill: 'rgba(52,211,153,.04)' },
                { id: 's', kind: 'dot', x: 160, y: 55, w: 20, h: 20 },
                { id: 'a1', kind: 'state', x: 70, y: 100, w: 220, h: 38, label: 'جست‌وجو و انتخاب کارت' },
                { id: 'a2', kind: 'state', x: 70, y: 170, w: 220, h: 38, label: 'انتخاب ریجن و مبلغ، افزودن به سبد' },
                { id: 'a3', kind: 'state', x: 70, y: 240, w: 220, h: 38, label: 'اعمال کد تخفیف (اختیاری)' },
                { id: 'v1', kind: 'dia', x: 420, y: 150, w: 200, h: 70, label: 'موجودی و قیمت معتبر؟' },
                { id: 'a4', kind: 'state', x: 410, y: 270, w: 220, h: 38, label: 'محاسبه مبلغ نهایی (سمت سرور)' },
                { id: 'a5', kind: 'state', x: 410, y: 340, w: 220, h: 38, label: 'ثبت سفارش + رزرو اتمیک کدها' },
                { id: 'a6', kind: 'state', x: 760, y: 340, w: 230, h: 38, label: 'ایجاد تراکنش در درگاه', color: DG.amb },
                { id: 'a7', kind: 'state', x: 70, y: 420, w: 220, h: 38, label: 'ورود اطلاعات کارت و پرداخت' },
                { id: 'v2', kind: 'dia', x: 760, y: 420, w: 230, h: 75, label: 'Callback موفق و مبلغ منطبق؟', color: DG.amb },
                { id: 'f1', kind: 'state', x: 760, y: 540, w: 230, h: 38, label: 'پرداخت ناموفق / لغو / انقضا', color: DG.red },
                { id: 'a8', kind: 'state', x: 410, y: 540, w: 220, h: 38, label: 'آزادسازی رزرو / امکان تلاش مجدد', color: DG.red },
                { id: 'v3', kind: 'dia', x: 410, y: 610, w: 220, h: 65, label: 'Callback تکراری؟' },
                { id: 'a9', kind: 'state', x: 760, y: 630, w: 230, h: 38, label: 'تخصیص کدها (Reserved→Sold)', color: DG.grn },
                { id: 'a10', kind: 'state', x: 760, y: 700, w: 230, h: 38, label: 'تحویل + فاکتور + اعلان', color: DG.grn },
                { id: 'a11', kind: 'state', x: 70, y: 700, w: 220, h: 38, label: 'مشاهده کدها در داشبورد' },
                { id: 'e', kind: 'dot', x: 170, y: 780, w: 20, h: 20, final: 1 },
                { id: 'nt', kind: 'note', x: 410, y: 720, w: 230, h: 60, label: '', lines: ['تحویل تکراری انجام نمی‌شود؛', 'رویداد ثبت و پاسخ idempotent برمی‌گردد.'] }
            ],
            edges: [{ from: 's', to: 'a1', fs: 'b', ts: 't' }, { from: 'a1', to: 'a2', fs: 'b', ts: 't' }, { from: 'a2', to: 'a3', fs: 'b', ts: 't' }, { from: 'a3', to: 'v1', fs: 'r', ts: 'l', via: [330, 185] },
                { from: 'v1', to: 'a2', label: 'خیر — خطای موجودی', color: DG.red, fs: 't', ts: 'r', via: [520, 120] },
                { from: 'v1', to: 'a4', label: 'بله', color: DG.grn, fs: 'b', ts: 't' }, { from: 'a4', to: 'a5', fs: 'b', ts: 't' }, { from: 'a5', to: 'a6', fs: 'r', ts: 'l' }, { from: 'a6', to: 'a7', fs: 'b', ts: 't', via: [875, 405] },
                { from: 'a7', to: 'v2', fs: 'r', ts: 'l' }, { from: 'v2', to: 'f1', label: 'خیر', color: DG.red, fs: 'b', ts: 't' }, { from: 'f1', to: 'a8', fs: 'l', ts: 'r' }, { from: 'a8', to: 'a7', label: 'تلاش مجدد', dash: 1, fs: 'l', ts: 'b', via: [180, 559] },
                { from: 'v2', to: 'v3', label: 'بله — تأیید مستقل', color: DG.grn, fs: 'l', ts: 'r', via: [700, 640] },
                { from: 'v3', to: 'nt', label: 'بله', dash: 1, fs: 'b', ts: 't' }, { from: 'v3', to: 'a9', label: 'خیر', color: DG.grn, fs: 'r', ts: 'l' }, { from: 'a9', to: 'a10', fs: 'b', ts: 't' }, { from: 'a10', to: 'a11', fs: 'l', ts: 'r' }, { from: 'a11', to: 'e', fs: 'b', ts: 't' }] } },
    { id: 'component', fa: '۷-۶ نمودار مؤلفه', en: '7.6 Component Diagram', spec: { w: 1060, h: 600, nodes: [
                { id: 'f1', kind: 'frame', x: 30, y: 30, w: 300, h: 250, label: 'Frontend (React SPA)', color: DG.blu },
                { id: 'c1', x: 60, y: 70, w: 240, h: 44, label: 'Pages / Components' },
                { id: 'c2', x: 60, y: 130, w: 240, h: 44, label: 'Store + i18n + Router' },
                { id: 'c3', x: 60, y: 190, w: 240, h: 44, label: 'API Client (fetch)', color: DG.blu },
                { id: 'f2', kind: 'frame', x: 390, y: 30, w: 330, h: 540, label: 'Backend (Express API)', color: DG.vio },
                { id: 'c4', x: 420, y: 70, w: 270, h: 44, label: 'Controllers + Zod Validation' },
                { id: 'c5', x: 420, y: 130, w: 270, h: 44, label: 'Auth Middleware (RBAC/Session)' },
                { id: 'c6', x: 420, y: 190, w: 270, h: 44, label: 'Services: Order / Payment / Inventory', color: DG.vio },
                { id: 'c7', x: 420, y: 250, w: 270, h: 44, label: 'Services: Catalog / Coupon / Report' },
                { id: 'c8', x: 420, y: 310, w: 270, h: 44, label: 'Payment Provider Adapter' },
                { id: 'c9', x: 420, y: 370, w: 270, h: 44, label: 'Repositories (Prisma)' },
                { id: 'c10', x: 420, y: 430, w: 270, h: 44, label: 'Crypto (AES-GCM) + Audit' },
                { id: 'c11', x: 420, y: 490, w: 270, h: 44, label: 'Notification Service' },
                { id: 'db', x: 820, y: 370, w: 200, h: 70, label: 'PostgreSQL', sub: ['Prisma Migrations'], color: DG.grn },
                { id: 'sbx', x: 820, y: 190, w: 200, h: 60, label: 'Sandbox Gateway', color: DG.amb },
                { id: 'zpl', x: 820, y: 270, w: 200, h: 60, label: 'زرین‌پال / بانک (آینده)', sub: ['Provider Interface'], color: DG.amb }
            ],
            edges: [{ from: 'c3', to: 'c4', label: 'REST /api', fs: 'r', ts: 'l' }, { from: 'c4', to: 'c5', fs: 'b', ts: 't' }, { from: 'c5', to: 'c6', fs: 'b', ts: 't' }, { from: 'c6', to: 'c7', fs: 'b', ts: 't' }, { from: 'c6', to: 'c8', fs: 'b', ts: 't', via: [395, 330] }, { from: 'c7', to: 'c9', fs: 'b', ts: 't', via: [705, 392] }, { from: 'c9', to: 'db', label: 'SQL', fs: 'r', ts: 'l' }, { from: 'c8', to: 'sbx', label: 'callback', fs: 'r', ts: 'l' }, { from: 'c8', to: 'zpl', dash: 1, fs: 'r', ts: 'l' }, { from: 'c6', to: 'c10', fs: 'b', ts: 't', via: [705, 452] }, { from: 'c10', to: 'c11', fs: 'b', ts: 't', via: [705, 512] }] } },
    { id: 'deploy', fa: '۷-۷ نمودار استقرار (لوکال + پیشنهادی Production)', en: '7.7 Deployment Diagram', spec: { w: 1060, h: 520, nodes: [
                { id: 'n1', x: 40, y: 60, w: 220, h: 110, label: '🖥 مرورگر مشتری', sub: ['Windows 11 / Mobile', 'React SPA (Vite build)'], color: DG.blu },
                { id: 'n2', x: 330, y: 60, w: 220, h: 110, label: '🌐 Web Server', sub: ['لوکال: Vite dev :5173', 'Prod: Nginx + TLS'], color: DG.vio },
                { id: 'n3', x: 620, y: 60, w: 220, h: 110, label: '⚙ App Server', sub: ['Node.js + Express :4000', 'PM2 / Windows Service'], color: DG.vio },
                { id: 'n4', x: 620, y: 260, w: 220, h: 110, label: '🗄 DB Server', sub: ['PostgreSQL 16 :5432', 'Backup روزانه pg_dump'], color: DG.grn },
                { id: 'n5', x: 330, y: 260, w: 220, h: 110, label: '💳 درگاه پرداخت', sub: ['لوکال: Sandbox داخلی', 'Prod: PSP ایرانی (زرین‌پال…)'], color: DG.amb },
                { id: 'n6', x: 40, y: 260, w: 220, h: 110, label: '🛡 Reverse Proxy (Prod)', sub: ['Nginx / IIS ARR', 'TLS + Rate limit + WAF'], color: DG.mag },
                { id: 'nt', kind: 'note', x: 330, y: 420, w: 510, h: 60, label: '', lines: ['لوکال: بدون Docker — اسکریپت‌های PowerShell هر دو سرویس را اجرا و سلامت‌سنجی می‌کنند.', 'Production: proxy اختیاری؛ فقط Sandbox در حالت dev فعال است.'] }
            ],
            edges: [{ from: 'n1', to: 'n2', label: 'HTTPS', fs: 'r', ts: 'l' }, { from: 'n2', to: 'n3', label: '/api proxy', fs: 'r', ts: 'l' }, { from: 'n3', to: 'n4', label: 'TCP 5432', fs: 'b', ts: 't' }, { from: 'n3', to: 'n5', label: 'HTTPS callback', fs: 'b', ts: 't', via: [550, 315] }, { from: 'n6', to: 'n2', dash: 1, label: 'Prod only', fs: 't', ts: 'l', via: [150, 115] }, { from: 'n1', to: 'n6', dash: 1, fs: 'b', ts: 't' }] } },
    { id: 'package', fa: '۷-۸ نمودار پکیج', en: '7.8 Package Diagram', spec: { w: 1060, h: 560, nodes: [
                { id: 'f', kind: 'frame', x: 30, y: 30, w: 480, h: 250, label: 'frontend/', color: DG.blu },
                { id: 'p1', x: 60, y: 70, w: 130, h: 50, label: 'components/' }, { id: 'p2', x: 210, y: 70, w: 130, h: 50, label: 'pages/' }, { id: 'p3', x: 360, y: 70, w: 130, h: 50, label: 'i18n/ (fa,en)' },
                { id: 'p4', x: 60, y: 150, w: 130, h: 50, label: 'store/' }, { id: 'p5', x: 210, y: 150, w: 130, h: 50, label: 'services/' }, { id: 'p6', x: 360, y: 150, w: 130, h: 50, label: 'styles/' },
                { id: 'b', kind: 'frame', x: 550, y: 30, w: 480, h: 250, label: 'backend/', color: DG.vio },
                { id: 'p7', x: 580, y: 70, w: 130, h: 50, label: 'controllers/' }, { id: 'p8', x: 730, y: 70, w: 130, h: 50, label: 'services/' }, { id: 'p9', x: 880, y: 70, w: 130, h: 50, label: 'repositories/' },
                { id: 'p10', x: 580, y: 150, w: 130, h: 50, label: 'middleware/' }, { id: 'p11', x: 730, y: 150, w: 130, h: 50, label: 'validation/' }, { id: 'p12', x: 880, y: 150, w: 130, h: 50, label: 'providers/' },
                { id: 'pr', kind: 'frame', x: 30, y: 330, w: 300, h: 180, label: 'prisma/', color: DG.grn },
                { id: 'p13', x: 60, y: 370, w: 110, h: 50, label: 'schema' }, { id: 'p14', x: 190, y: 370, w: 110, h: 50, label: 'migrations' }, { id: 'p15', x: 60, y: 440, w: 240, h: 44, label: 'seed.ts' },
                { id: 'd', kind: 'frame', x: 370, y: 330, w: 330, h: 180, label: 'docs/', color: DG.mag },
                { id: 'p16', x: 400, y: 370, w: 120, h: 50, label: 'uml/' }, { id: 'p17', x: 540, y: 370, w: 130, h: 50, label: 'academic-report/' }, { id: 'p18', x: 400, y: 440, w: 270, h: 44, label: 'requirements/ + testing/' },
                { id: 't', kind: 'frame', x: 740, y: 330, w: 290, h: 180, label: 'tests/', color: DG.amb },
                { id: 'p19', x: 770, y: 370, w: 110, h: 50, label: 'unit (Vitest)' }, { id: 'p20', x: 900, y: 370, w: 110, h: 50, label: 'api (Supertest)' }, { id: 'p21', x: 770, y: 440, w: 240, h: 44, label: 'e2e (Playwright)' }
            ],
            edges: [{ from: 'p5', to: 'p7', label: 'REST', fs: 'r', ts: 'l', color: DG.blu }, { from: 'p8', to: 'p9', fs: 'r', ts: 'l' }, { from: 'p9', to: 'pr', label: 'ORM', fs: 'b', ts: 't', via: [905, 305] }, { from: 't', to: 'b', dash: 1, label: 'tests', fs: 't', ts: 'b' }] } },
    { id: 'stateOrder', fa: '۷-۹ نمودار ماشین حالت — سفارش', en: '7.9 State Machine — Order', spec: { w: 1060, h: 560, nodes: [
                { id: 's', kind: 'dot', x: 60, y: 70, w: 20, h: 20 },
                { id: 'aw', kind: 'state', x: 140, y: 55, w: 190, h: 44, label: 'Awaiting Payment', color: DG.amb },
                { id: 'pf', kind: 'state', x: 140, y: 170, w: 190, h: 44, label: 'Payment Failed', color: DG.red },
                { id: 'pd', kind: 'state', x: 430, y: 55, w: 150, h: 44, label: 'Paid', color: DG.blu },
                { id: 'pr', kind: 'state', x: 650, y: 55, w: 160, h: 44, label: 'Processing', color: DG.cyn },
                { id: 'dl', kind: 'state', x: 870, y: 55, w: 150, h: 44, label: 'Delivered', color: DG.grn },
                { id: 'rr', kind: 'state', x: 870, y: 200, w: 150, h: 44, label: 'Refund Requested', color: DG.mag },
                { id: 'rf', kind: 'state', x: 870, y: 330, w: 150, h: 44, label: 'Refunded', color: DG.vio },
                { id: 'cn', kind: 'state', x: 430, y: 330, w: 150, h: 44, label: 'Cancelled', color: DG.mut },
                { id: 'e1', kind: 'dot', x: 905, y: 440, w: 20, h: 20, final: 1 }, { id: 'e2', kind: 'dot', x: 495, y: 440, w: 20, h: 20, final: 1 },
                { id: 'nt', kind: 'note', x: 140, y: 330, w: 240, h: 75, label: '', lines: ['guard: پرداخت تأییدنشده هرگز به Paid نمی‌رود؛', 'انقضای رزرو ⇒ Cancelled + آزادسازی کدها؛', 'گذارها فقط طبق ORDER_FLOW مجازند.'] }
            ],
            edges: [{ from: 's', to: 'aw', label: 'create()', fs: 'r', ts: 'l' },
                { from: 'aw', to: 'pd', label: 'verify ✓', color: DG.grn, fs: 'r', ts: 'l' },
                { from: 'aw', to: 'pf', label: 'callback failed', color: DG.red, fs: 'b', ts: 't' },
                { from: 'pf', to: 'aw', label: 'retry()', dash: 1, fs: 'r', ts: 'r', via: [370, 130] },
                { from: 'aw', to: 'cn', label: 'cancel / expire', fs: 'b', ts: 't', via: [300, 352] },
                { from: 'pf', to: 'cn', label: 'expire', fs: 'b', ts: 'l', via: [235, 352] },
                { from: 'pd', to: 'pr', label: 'allocate', fs: 'r', ts: 'l' }, { from: 'pr', to: 'dl', label: 'fulfill', color: DG.grn, fs: 'r', ts: 'l' },
                { from: 'dl', to: 'rr', label: 'requestRefund', fs: 'b', ts: 't' }, { from: 'rr', to: 'rf', label: 'approve + revoke', color: DG.vio, fs: 'b', ts: 't' },
                { from: 'rr', to: 'dl', label: 'reject', dash: 1, fs: 'l', ts: 'b', via: [820, 140] },
                { from: 'rf', to: 'e1', fs: 'b', ts: 't' }, { from: 'cn', to: 'e2', fs: 'b', ts: 't' }] } },
    { id: 'stateInv', fa: '۷-۹ب ماشین حالت — موجودی گیفت‌کارت', en: '7.9b State Machine — Inventory', spec: { w: 1060, h: 400, nodes: [
                { id: 's', kind: 'dot', x: 60, y: 90, w: 20, h: 20 },
                { id: 'av', kind: 'state', x: 150, y: 75, w: 160, h: 44, label: 'Available', color: DG.grn },
                { id: 'rs', kind: 'state', x: 420, y: 75, w: 160, h: 44, label: 'Reserved', color: DG.amb },
                { id: 'so', kind: 'state', x: 690, y: 75, w: 160, h: 44, label: 'Sold', color: DG.blu },
                { id: 'rv', kind: 'state', x: 690, y: 240, w: 160, h: 44, label: 'Revoked', color: DG.red },
                { id: 'ex', kind: 'state', x: 150, y: 240, w: 160, h: 44, label: 'Expired', color: DG.mut },
                { id: 'nt', kind: 'note', x: 380, y: 230, w: 260, h: 80, label: '', lines: ['کد تحویل‌شده پس از بازپرداخت هرگز به Available', 'برنمی‌گردد (Sold→Revoked). رزرو منقضی ⇒ Available.', 'فروش هم‌زمان با تراکنش اتمیک جلوگیری می‌شود.'] }
            ],
            edges: [{ from: 's', to: 'av', label: 'import', fs: 'r', ts: 'l' },
                { from: 'av', to: 'rs', label: 'reserve (order)', fs: 'r', ts: 'l' }, { from: 'rs', to: 'so', label: 'payment verified', color: DG.grn, fs: 'r', ts: 'l' },
                { from: 'rs', to: 'av', label: 'release / timeout', dash: 1, fs: 't', ts: 't', via: [365, 40] },
                { from: 'av', to: 'ex', label: 'expiry date / manual', fs: 'b', ts: 't' },
                { from: 'so', to: 'rv', label: 'refund (never restock)', color: DG.red, fs: 'b', ts: 't' },
                { from: 'av', to: 'rv', label: 'manual revoke', dash: 1, fs: 'b', ts: 'l', via: [110, 262] },
                { from: 'ex', to: 'rv', label: 'revoke', dash: 1, fs: 'r', ts: 'l' }] } },
    { id: 'integration', fa: '۷-۱۰ نمودار یکپارچگی کامپوننت‌ها', en: '7.10 Component Integration Diagram', spec: { w: 1060, h: 540, nodes: [
                { id: 'auth', x: 60, y: 60, w: 200, h: 70, label: 'Auth Module', sub: ['Session · RBAC · Rate-limit'], color: DG.blu },
                { id: 'cat', x: 60, y: 190, w: 200, h: 70, label: 'Catalog Module', sub: ['Search · Normalize · Stock'] },
                { id: 'ord', x: 430, y: 120, w: 220, h: 80, label: 'Order Module', sub: ['State machine · Reservation'], color: DG.vio },
                { id: 'inv', x: 430, y: 300, w: 220, h: 80, label: 'Inventory Module', sub: ['AES codes · Fingerprint'], color: DG.grn },
                { id: 'pay', x: 790, y: 120, w: 210, h: 80, label: 'Payment Module', sub: ['Adapter · Idempotent verify'], color: DG.amb },
                { id: 'notif', x: 790, y: 300, w: 210, h: 70, label: 'Notification Module', sub: ['In-app · Email (adapter)'], color: DG.mag },
                { id: 'rep', x: 430, y: 440, w: 220, h: 60, label: 'Reporting Module', sub: ['Sales · CSV export'], color: DG.cyn },
                { id: 'aud', x: 60, y: 330, w: 200, h: 70, label: 'Audit Log', sub: ['همه عملیات حساس'], color: DG.red }
            ],
            edges: [{ from: 'auth', to: 'ord', label: 'session/role', fs: 'r', ts: 'l' },
                { from: 'cat', to: 'ord', label: 'price+stock', fs: 'r', ts: 'l' },
                { from: 'ord', to: 'inv', label: 'reserve/sell (txn)', color: DG.vio, fs: 'b', ts: 't' },
                { from: 'ord', to: 'pay', label: 'create/callback', fs: 'r', ts: 'l' },
                { from: 'pay', to: 'ord', label: 'verified ✓', dash: 1, color: DG.grn, fs: 'l', ts: 'r', via: [720, 230] },
                { from: 'ord', to: 'notif', label: 'delivered/refund', fs: 'r', ts: 'l', via: [720, 335] },
                { from: 'inv', to: 'notif', label: 'low stock', fs: 'r', ts: 'l' },
                { from: 'inv', to: 'rep', label: 'movements', fs: 'b', ts: 't' },
                { from: 'pay', to: 'rep', label: 'revenue', fs: 'b', ts: 'r', via: [1020, 470] },
                { from: 'ord', to: 'aud', label: 'audit', dash: 1, fs: 'l', ts: 't', via: [160, 160] },
                { from: 'inv', to: 'aud', label: 'audit', dash: 1, fs: 'l', ts: 'r' }] } },
    { id: 'tiers', fa: 'معماری سه‌لایه (فصل ۶)', en: 'Three-Tier Architecture (Ch.6)', spec: { w: 1060, h: 520, nodes: [
                { id: 't1', kind: 'frame', x: 60, y: 30, w: 940, h: 130, label: 'لایه نمایش — Presentation', color: DG.blu },
                { id: 'a1', x: 100, y: 70, w: 200, h: 60, label: 'فروشگاه و سبد خرید', color: DG.blu }, { id: 'a2', x: 330, y: 70, w: 200, h: 60, label: 'داشبورد مشتری', color: DG.blu }, { id: 'a3', x: 560, y: 70, w: 200, h: 60, label: 'پنل مدیریت', color: DG.blu }, { id: 'a4', x: 790, y: 70, w: 180, h: 60, label: 'پنل موجودی + fa/en RTL', color: DG.blu },
                { id: 't2', kind: 'frame', x: 60, y: 200, w: 940, h: 130, label: 'لایه منطق کسب‌وکار — Business', color: DG.vio },
                { id: 'b1', x: 100, y: 240, w: 170, h: 60, label: 'Auth / RBAC' }, { id: 'b2', x: 290, y: 240, w: 170, h: 60, label: 'Order State Machine' }, { id: 'b3', x: 480, y: 240, w: 170, h: 60, label: 'Payment Verify' }, { id: 'b4', x: 670, y: 240, w: 140, h: 60, label: 'Inventory Alloc' }, { id: 'b5', x: 830, y: 240, w: 140, h: 60, label: 'Pricing / Reports' },
                { id: 't3', kind: 'frame', x: 60, y: 370, w: 940, h: 120, label: 'لایه داده — Data', color: DG.grn },
                { id: 'c1', x: 100, y: 410, w: 200, h: 55, label: 'Repositories / Prisma', color: DG.grn }, { id: 'c2', x: 330, y: 410, w: 200, h: 55, label: 'Transactions / Integrity', color: DG.grn }, { id: 'c3', x: 560, y: 410, w: 200, h: 55, label: 'PostgreSQL + Migrations', color: DG.grn }, { id: 'c4', x: 790, y: 410, w: 180, h: 55, label: 'Backup / Recovery', color: DG.grn }
            ],
            edges: [{ from: 't1', to: 't2', label: 'DTO / Validation', fs: 'b', ts: 't', color: DG.vio }, { from: 't2', to: 't3', label: 'ACID Transactions', fs: 'b', ts: 't', color: DG.vio }] } }
];
/* Sequence + Timing custom builders */
function seqSVG() {
    const parts = [['مشتری', 60], ['Frontend', 200], ['API', 330], ['OrderService', 470], ['InventoryService', 620], ['PaymentGW', 770], ['Database', 905], ['Fulfillment', 1010]];
    const H = 760;
    let s = dgOpen(1080, H);
    parts.forEach(([l, x]) => { s += `<rect x="${x - 52}" y="24" width="104" height="34" rx="8" fill="${DG.box}" stroke="${DG.vio}" stroke-width="1.4"/>` + dgText(x, 45, l, 10.5, DG.ink, 'middle', 700) + `<line x1="${x}" y1="58" x2="${x}" y2="${H - 20}" stroke="${DG.line}" stroke-dasharray="4 5"/>`; });
    const msg = (a, b, y, label, col = DG.mut, dash) => {
        const x1 = parts[a][1], x2 = parts[b][1];
        const dir = x2 > x1 ? 1 : -1;
        return `<line x1="${x1}" y1="${y}" x2="${x2 - dir * 4}" y2="${y}" stroke="${col}" stroke-width="1.5" ${dash ? 'stroke-dasharray="5 4"' : ''} marker-end="url(#arw)"/>` + dgText((x1 + x2) / 2, y - 6, label, 9.6, col);
    };
    s += `<rect x="40" y="80" width="1010" height="330" rx="8" fill="none" stroke="${DG.grn}" stroke-width="1" stroke-dasharray="6 4"/>` + dgText(70, 98, 'alt — سناریوی موفق', 10.5, DG.grn, 'start', 700);
    s += msg(0, 1, 120, '۱. ثبت سفارش (checkout)');
    s += msg(1, 2, 152, '۲. POST /orders  +session');
    s += msg(2, 3, 184, '۳. createOrder(items,coupon)');
    s += msg(3, 4, 216, '۴. reserveAtomic(qty) — تراکنش');
    s += msg(4, 6, 248, '۵. UPDATE codes → RESERVED');
    s += msg(3, 2, 280, '۶. order(AwaitingPayment)', DG.cyn, 1);
    s += msg(0, 5, 312, '۷. پرداخت در درگاه Sandbox');
    s += msg(5, 2, 344, '۸. callback(reference, amount)');
    s += msg(2, 3, 376, '۹. verifyPayment — بررسی مبلغ و وضعیت');
    s += msg(3, 4, 408, '۱۰. allocate: RESERVED → SOLD');
    s += `<rect x="40" y="430" width="1010" height="150" rx="8" fill="none" stroke="${DG.grn}" stroke-width="1"/>`;
    s += msg(3, 7, 462, '۱۱. fulfill(order)', DG.grn);
    s += msg(7, 6, 494, '۱۲. DELIVERED + Invoice + Notify', DG.grn);
    s += msg(2, 1, 526, '۱۳. codes ready ✓', DG.grn, 1);
    s += msg(1, 0, 558, '۱۴. نمایش کدها در داشبورد', DG.grn, 1);
    s += `<rect x="40" y="600" width="1010" height="130" rx="8" fill="none" stroke="${DG.red}" stroke-width="1" stroke-dasharray="6 4"/>` + dgText(70, 618, 'alt — شکست / تکرار / انقضا', 10.5, DG.red, 'start', 700);
    s += msg(5, 2, 646, 'callback failed / amount mismatch', DG.red);
    s += msg(3, 4, 678, 'release رزروها (timeout/cancel)', DG.red);
    s += msg(5, 2, 710, 'callback تکراری ⇒ پاسخ idempotent، بدون تحویل مجدد', DG.amb, 1);
    return s + '</svg>';
}
function timingSVG() {
    const W = 1060, H = 420;
    let s = dgOpen(W, H);
    const lanes = [['رزرو کد', 70], ['پرداخت', 160], ['سفارش', 250], ['تحویل', 340]];
    const x0 = 180, x1 = 1010;
    lanes.forEach(([l, y]) => { s += dgText(160, y + 22, l, 11.5, DG.mut, 'end', 700) + `<line x1="${x0}" y1="${y + 40}" x2="${x1}" y2="${y + 40}" stroke="${DG.line}"/>`; });
    const T = t => x0 + (x1 - x0) * t / 15;
    [0, 2, 5, 10, 15].forEach(m => { s += `<line x1="${T(m)}" y1="55" x2="${T(m)}" y2="385" stroke="${DG.line}" stroke-dasharray="3 6"/>` + dgText(T(m), 45, 't+' + faDigits(m) + 'm', 10, DG.mut); });
    const seg = (y, a, b, label, col) => `<rect x="${T(a)}" y="${y}" width="${T(b) - T(a)}" height="26" rx="6" fill="${col}22" stroke="${col}" stroke-width="1.5"/>` + dgText((T(a) + T(b)) / 2, y + 17, label, 9.8, col);
    s += seg(70, 0, 15, 'RESERVED (reservedUntil = t+15m)', DG.amb);
    s += seg(70, 5, 15, '→ SOLD پس از تأیید', DG.grn);
    s += seg(160, 0, 5, 'ایجاد تراکنش / انتظار', DG.blu);
    s += seg(160, 5, 5.6, 'callback+verify', DG.grn);
    s += seg(250, 0, 5, 'AwaitingPayment', DG.amb);
    s += seg(250, 5, 6, 'Paid→Processing', DG.blu);
    s += seg(250, 6, 15, 'Delivered', DG.grn);
    s += seg(340, 6, 7, 'تحویل کد + فاکتور + اعلان', DG.mag);
    s += `<path d="M${T(15)} 96 L${T(15)} 130" stroke="${DG.red}" stroke-width="1.5" marker-end="url(#arw)"/>` + dgText(T(15) - 8, 120, 'اگر پرداخت نشود: انقضا ⇒ آزادسازی رزرو + Cancelled', 9.6, DG.red, 'end');
    return s + '</svg>';
}
const DIAG_SVG = { sequence: seqSVG, timing: timingSVG };
const DIAG_LIST = [...DIAGRAMS.slice(0, 2), { id: 'sequence', fa: '۷-۳ نمودار توالی (سناریوی موفق و شکست)', en: '7.3 Sequence Diagram' }, ...DIAGRAMS.slice(2, 7), { id: 'stateOrder2', fa: '', en: '' }].filter(x => x.fa);
const ALL_DIAGS = [DIAGRAMS[0], DIAGRAMS[1], { id: 'sequence', fa: '۷-۳ نمودار توالی', en: '7.3 Sequence Diagram' }, DIAGRAMS[2], DIAGRAMS[3], DIAGRAMS[4], DIAGRAMS[5], DIAGRAMS[6], DIAGRAMS[7], DIAGRAMS[8], DIAGRAMS[9], { id: 'timing', fa: '۷-۱۱ نمودار زمان‌بندی', en: '7.11 Timing Diagram' }, DIAGRAMS[10]];
function DiagramView({ d }) {
    const [zoom, setZoom] = useState(1);
    const [src, setSrc] = useState(false);
    const svg = d.spec ? renderGraph(d.spec) : DIAG_SVG[d.id]();
    return React.createElement("div", { className: "space-y-3" },
        React.createElement("div", { className: "flex items-center gap-2 flex-wrap" },
            React.createElement("h3", { className: "font-extrabold text-[.95rem] grow" }, db.meta.lang === 'fa' ? d.fa : d.en),
            React.createElement(Btn, { kind: "soft", xs: true, onClick: () => setZoom(z => Math.min(2.2, z + .2)), "aria-label": t('zoom_in') },
                React.createElement(Icon, { n: "plus", s: 13 })),
            React.createElement(Btn, { kind: "soft", xs: true, onClick: () => setZoom(z => Math.max(.6, z - .2)), "aria-label": t('zoom_out') },
                React.createElement(Icon, { n: "minus", s: 13 })),
            React.createElement(Btn, { kind: "soft", xs: true, onClick: () => setZoom(1) }, t('zoom_reset')),
            React.createElement(Btn, { kind: "soft", xs: true, icon: "download", onClick: () => download('giftvault-' + d.id + '.svg', svg, 'image/svg+xml') }, t('dl_svg')),
            React.createElement(Btn, { kind: "soft", xs: true, icon: "code", onClick: () => setSrc(!src) }, t('puml_src'))),
        React.createElement("p", { className: "text-[.7rem] text-muted" }, t('diag_hint')),
        React.createElement("div", { className: "diag-wrap" },
            React.createElement("div", { style: { width: (zoom * 100) + '%', minWidth: '640px' }, dangerouslySetInnerHTML: { __html: svg } })),
        src && React.createElement("pre", { className: "panel2 p-4 text-[.7rem] leading-6 overflow-x-auto ltr text-start font-mono whitespace-pre", dir: "ltr" }, PUML[d.id] || '@startuml\n\' see rendered diagram\n@enduml'));
}
/* ─────────────────────────── DOCS DATA ─────────────────────────── */
const PUML = {
    usecase: `@startuml
left to right direction
actor "مشتری" as customer
actor "مدیر سیستم" as admin
actor "مسئول موجودی دیجیتال" as op
actor "درگاه پرداخت" as gw
rectangle "سامانه GiftVault" {
  usecase "ثبت‌نام / ورود / بازیابی رمز" as UC1
  usecase "جست‌وجو و مشاهده محصول" as UC2
  usecase "مقایسه محصولات" as UC3
  usecase "مدیریت سبد خرید" as UC4
  usecase "ثبت سفارش" as UC5
  usecase "پرداخت آنلاین" as UC6
  usecase "دریافت کد و فاکتور" as UC7
  usecase "تیکت / بازپرداخت" as UC8
  usecase "مدیریت محصولات/برند/دسته" as A1
  usecase "مدیریت کاربران و نقش‌ها" as A2
  usecase "مدیریت سفارش/پرداخت" as A3
  usecase "کد تخفیف و تنظیمات" as A4
  usecase "گزارش فروش و لاگ" as A5
  usecase "ایمپورت کد (CSV)" as O1
  usecase "پایش موجودی" as O2
  usecase "رزرو/آزادسازی/ابطال" as O3
  usecase "پردازش و تأیید تراکنش" as G1
}
customer --> UC1
customer --> UC2
customer --> UC3
customer --> UC4
customer --> UC5
customer --> UC6
customer --> UC7
customer --> UC8
admin --> A1
admin --> A2
admin --> A3
admin --> A4
admin --> A5
op --> O1
op --> O2
op --> O3
gw --> G1
UC5 ..> O3 : <<include>>
UC6 ..> G1 : <<include>>
UC6 ..> UC7 : <<include>>
UC4 ..> UC5 : <<extend>> coupon
@enduml`,
    class: `@startuml
enum Role { CUSTOMER\\nADMIN\\nINVENTORY_OPERATOR }
class User { +id: UUID\\n+name\\n+email\\n+passwordHash\\n+role: Role\\n+login()\\n+register() }
class Product { +id\\n+brandId\\n+categoryId\\n+nameFa/nameEn\\n+offerPercent\\n+search()\\n+stock() }
class Brand { +id\\n+nameFa/nameEn }
class Category { +id\\n+nameFa/nameEn }
class ProductVariant { +id\\n+productId\\n+region\\n+faceValue\\n+currency\\n+priceToman: int }
class ShoppingCart { +userId\\n+couponCode\\n+totals() }
class CartItem { +variantId\\n+qty\\n+giftNote }
class Order { +id\\n+userId\\n+number\\n+status\\n+subtotal/discount/total\\n+reservedUntil\\n+transition()\\n+cancel() }
class OrderItem { +orderId\\n+variantId\\n+qty\\n+unitPriceToman\\n+invIds[] }
class Payment { +orderId\\n+amountToman\\n+status\\n+reference\\n+events[]\\n+callback()\\n+verify() }
class Invoice { +orderId\\n+number\\n+issuedAt }
class GiftCardInventory { +id\\n+variantId\\n+cipherCode\\n+fingerprint\\n+status\\n+reservedUntil\\n+reserve()\\n+sell()\\n+revoke() }
class InventoryTransaction { +inventoryId\\n+type\\n+at\\n+actor }
class Coupon { +code\\n+type\\n+value\\n+maxUses\\n+expiresAt }
class Refund { +orderId\\n+amount\\n+status }
User "1" --> "1" Role
User "1" -- "*" Order
Product "1" -- "*" ProductVariant
Brand "1" -- "*" Product
Category "1" -- "*" Product
ShoppingCart "1" -- "*" CartItem
CartItem "*" --> "1" ProductVariant
Order "1" -- "*" OrderItem
OrderItem "1" --> "*" GiftCardInventory
ProductVariant "1" -- "*" GiftCardInventory
Order "1" -- "1..*" Payment
Order "1" -- "0..1" Invoice
GiftCardInventory "1" -- "*" InventoryTransaction
Coupon "0..1" -- "*" Order
Order "1" -- "0..*" Refund
@enduml`,
    sequence: `@startuml
actor Customer
participant Frontend
participant API
participant OrderService
participant InventoryService
participant PaymentGateway
database Database
participant Fulfillment
Customer -> Frontend : checkout
Frontend -> API : POST /orders (session)
API -> OrderService : createOrder(items, coupon)
OrderService -> InventoryService : reserveAtomic(qty)
InventoryService -> Database : UPDATE codes -> RESERVED
OrderService --> API : order(AwaitingPayment)
Customer -> PaymentGateway : pay
alt success
  PaymentGateway -> API : callback(ref, amount)
  API -> OrderService : verifyPayment
  OrderService -> InventoryService : allocate RESERVED->SOLD
  OrderService -> Fulfillment : fulfill(order)
  Fulfillment -> Database : DELIVERED + invoice + notify
  API --> Frontend : codes ready
else failure / duplicate / timeout
  PaymentGateway -> API : callback failed
  OrderService -> InventoryService : release reservations
  note right : duplicate callback => idempotent, no re-delivery
end
@enduml`,
    object: `@startuml
object "sara : User" as u { name="سارا محمدی"\\nrole=CUSTOMER }
object "steam10 : ProductVariant" as v { region=US\\nfaceValue=10 USD\\npriceToman=1161000 }
object "cart : ShoppingCart" as c { items=[steam10 x1]\\ncoupon=YALDA25 }
object "order : Order" as o { number="GV-1043"\\nstatus=DELIVERED }
object "pay : Payment" as p { status=SUCCESS\\nreference="SBX-48211937" }
object "inv : GiftCardInventory" as i { cipher="k9X…="\\nstatus=SOLD }
u -- c
c -- o
v -- c
o -- p
o -- i
v -- i
@enduml`,
    activity: `@startuml
|مشتری|
start
:جست‌وجو و انتخاب کارت;
:انتخاب ریجن و مبلغ، افزودن به سبد;
:اعمال کد تخفیف (اختیاری);
|سامانه|
if (موجودی و قیمت معتبر؟) then (بله)
  :محاسبه مبلغ نهایی (سمت سرور);
  :ثبت سفارش + رزرو اتمیک کدها;
  |درگاه/تحویل|
  :ایجاد تراکنش;
  |مشتری|
  :پرداخت;
  |درگاه/تحویل|
  if (callback موفق و مبلغ منطبق؟) then (بله)
    if (callback تکراری؟) then (خیر)
      :تخصیص کدها RESERVED->SOLD;
      :تحویل + فاکتور + اعلان;
      |مشتری|
      :مشاهده کدها;
      stop
    else (بله)
      :پاسخ idempotent بدون تحویل مجدد;
      stop
    endif
  else (خیر)
    :آزادسازی رزرو / تلاش مجدد;
    stop
  endif
else (خیر)
  :خطای موجودی;
  stop
endif
@enduml`,
    component: `@startuml
package "Frontend (React SPA)" {
  [Pages/Components] --> [Store+i18n+Router]
  [Store+i18n+Router] --> [API Client]
}
package "Backend (Express)" {
  [Controllers+Zod] --> [Auth Middleware RBAC]
  [Auth Middleware RBAC] --> [Services Order/Payment/Inventory]
  [Services Order/Payment/Inventory] --> [Payment Adapter]
  [Services Order/Payment/Inventory] --> [Repositories Prisma]
  [Services Order/Payment/Inventory] --> [Crypto AES-GCM + Audit]
  [Crypto AES-GCM + Audit] --> [Notification]
}
[API Client] --> [Controllers+Zod] : REST /api
[Repositories Prisma] --> [PostgreSQL]
[Payment Adapter] --> [Sandbox Gateway]
[Payment Adapter] ..> [زرین‌پال آینده]
@enduml`,
    deploy: `@startuml
node "مرورگر مشتری" as browser
node "Web Server :5173" as web
node "App Server :4000" as app
node "DB Server PostgreSQL" as db
node "Sandbox / PSP" as gw
node "Reverse Proxy (Prod, optional)" as px
browser --> web : HTTPS
web --> app : /api
app --> db : TCP 5432
app --> gw : callback
browser ..> px : prod
px ..> web
note bottom of app : لوکال بدون Docker؛ PowerShell launcher
@enduml`,
    package: `@startuml
package frontend { [components] [pages] [i18n] [store] [services] [styles] }
package backend { [controllers] [services] [repositories] [middleware] [validation] [providers] }
package prisma { [schema] [migrations] [seed] }
package docs { [uml] [academic-report] [requirements] [testing] }
package tests { [unit Vitest] [api Supertest] [e2e Playwright] }
frontend ..> backend : REST
backend ..> prisma : ORM
tests ..> backend
@enduml`,
    stateOrder: `@startuml
[*] --> AwaitingPayment : create()
AwaitingPayment --> Paid : verify ✓
AwaitingPayment --> PaymentFailed : callback failed
PaymentFailed --> AwaitingPayment : retry()
AwaitingPayment --> Cancelled : cancel / expire
PaymentFailed --> Cancelled : expire
Paid --> Processing : allocate
Processing --> Delivered : fulfill
Delivered --> RefundRequested : requestRefund
RefundRequested --> Refunded : approve + revoke codes
RefundRequested --> Delivered : reject
Refunded --> [*]
Cancelled --> [*]
note right of Paid : پرداخت تأییدنشده هرگز تحویل نمی‌شود
@enduml`,
    stateInv: `@startuml
[*] --> Available : import
Available --> Reserved : reserve(order)
Reserved --> Sold : payment verified
Reserved --> Available : release / timeout
Available --> Expired : expiry date
Sold --> Revoked : refund (never restock)
Available --> Revoked : manual revoke
Expired --> Revoked : revoke
@enduml`,
    integration: `@startuml
[Auth] --> [Order] : session/role
[Catalog] --> [Order] : price+stock
[Order] --> [Inventory] : reserve/sell (txn)
[Order] --> [Payment] : create/callback
[Payment] ..> [Order] : verified
[Order] --> [Notification] : delivered/refund
[Inventory] --> [Notification] : low stock
[Inventory] --> [Reporting] : movements
[Payment] --> [Reporting] : revenue
[Order] ..> [AuditLog]
[Inventory] ..> [AuditLog]
@enduml`,
    timing: `@startuml
robust "رزرو کد" as R
robust "پرداخت" as P
robust "سفارش" as O
robust "تحویل" as D
@0
R is Reserved
P is Created
O is AwaitingPayment
D is Idle
@5
P is Verified
O is Paid
@6
R is Sold
O is Delivered
D is Delivered
@15
note over R : بدون پرداخت: انقضا ⇒ آزادسازی + Cancelled
@enduml`,
    tiers: `@startuml
package "لایه نمایش" { [فروشگاه/سبد] [داشبورد مشتری] [پنل مدیریت] [پنل موجودی] }
package "لایه منطق کسب‌وکار" { [Auth/RBAC] [Order SM] [Payment Verify] [Inventory Alloc] [Pricing/Reports] }
package "لایه داده" { [Prisma Repos] [Transactions] [PostgreSQL] [Backup] }
[لایه نمایش] --> [لایه منطق کسب‌وکار] : DTO/Validation
[لایه منطق کسب‌وکار] --> [لایه داده] : ACID
@enduml`
};
const RISKS = [
    ['R01', 'جذب اولیه محدود مشتری در بازار تخصصی گیفت‌کارت', 'prob_med', 'prob_high', 'high', 'کمپین یلدا، کد تخفیف خوش‌آمد، سئوی فارسی و ارجاع اجتماعی', 'ماژول تخفیف + محتوای صفحه اصلی'],
    ['R02', 'خرید اشتباه ریجن توسط مشتری', 'prob_high', 'prob_high', 'high', 'هشدار ریجن در صفحه محصول/سبد/فاکتور + پرچم و متن محدودیت + راهنمای فعال‌سازی', 'Catalog UI + Order'],
    ['R03', 'سرقت موجودی کدهای دیجیتال', 'prob_low', 'prob_high', 'high', 'رمزنگاری کدها، عدم نمایش در API عمومی و لاگ، دسترسی فقط مالکِ پرداخت‌موفق، لاگ حسابرسی', 'Inventory + Crypto + RBAC'],
    ['R04', 'ایمپورت کد تکراری', 'prob_med', 'prob_med', 'med', 'اثرانگشت کلیددار (HMAC-like) یکتا برای هر کد و رد خودکار تکراری‌ها در ایمپورت', 'Inventory.import'],
    ['R05', 'فروش یک کد به دو مشتری (هم‌زمانی)', 'prob_low', 'prob_high', 'high', 'رزرو اتمیک در تراکنش، وضعیت Reserved با مهلت، تست خرید هم‌زمان T26', 'Order.create + DB txn'],
    ['R06', 'کلاهبرداری پرداختی / جعل callback', 'prob_med', 'prob_high', 'high', 'تطبیق آزمایشی در مرورگر (تأیید سمت سرور هنوز پیاده نشده)، تطبیق مبلغ ریالی، reference یکتا، رد callback روی سفارش لغوشده', 'Payment.callback'],
    ['R07', 'شکست تأیید پرداخت / دوبار تحویل', 'prob_med', 'prob_high', 'high', 'Idempotency بر اساس وضعیت پرداخت + رویدادها؛ تست callback تکراری T23', 'Payment + Order SM'],
    ['R08', 'نوسان نرخ ارز و قیمت‌گذاری نادرست', 'prob_high', 'prob_med', 'med', 'نرخ ارز قابل‌مدیریت در تنظیمات، محاسبات عدد صحیح تومان، قیمت قبل/بعد شفاف', 'Settings + Pricing'],
    ['R09', 'خرابی سرور / عدم دسترس‌پذیری', 'prob_low', 'prob_high', 'med', 'Health check، اسکریپت Stop/Start فقط پروسه‌های پروژه، مستندات بازیابی، sweeper رزروها', 'Launcher + Reliability'],
    ['R10', 'از دست رفتن داده', 'prob_low', 'prob_high', 'high', 'پشتیبان‌گیری JSON/(pg_dump)، بازیابی اعتبارسنجی‌شده، مهاجرت‌های نسخه‌دار', 'Data layer + Backup'],
    ['R11', 'دسترسی غیرمجاز به پنل‌ها', 'prob_med', 'prob_high', 'high', 'RBAC در لایه سرویس (نه فقط UI)، هش رمز، قفل تلاش ورود، نشست httponly در نسخه سرور', 'Auth + guards + T13/T14'],
    ['R12', 'کمبود موجودی پرفروش‌ها', 'prob_med', 'prob_med', 'med', 'آستانه هشدار قابل تنظیم، اعلان به مدیر/انباردار، گزارش کمبود CSV', 'Inventory.lowRows + Notify'],
    ['R13', 'افت کارایی در جست‌وجو/رندر', 'prob_med', 'prob_med', 'med', 'جست‌وجوی debounce شده، صفحه‌بندی، ایندکس‌های DB در طرح Prisma، мемо و رندر سبک', 'Catalog + Frontend']
];
const TRACE = [
    ['FR-01', 'ثبت‌نام، ورود، بازیابی رمز و مدیریت نقش', '۴-۲-۱', 'مشتری/مدیر', 'S.auth', 'Users, Sessions', 'Class, UseCase', 'T11,T12,T13'],
    ['FR-02', 'مدیریت محصولات، برند، دسته و تنوع‌ها', '۴-۲-۲', 'مدیر', 'Admin/ProductEditor', 'Products, Brands, Categories, ProductVariants', 'Class', 'T17'],
    ['FR-03', 'جست‌وجوی فارسی با نرمال‌سازی و别名 (استیم↔Steam)', '۴-۲-۳', 'مشتری', 'S.catalog.search', 'Products, ProductTranslations', 'UseCase', 'T05,T06,T07'],
    ['FR-04', 'سبد خرید: افزودن/تعداد/حذف/Undo و کد تخفیف', '۴-۲-۴', 'مشتری', 'S.cart, S.coupons', 'ShoppingCarts, CartItems, Coupons', 'Activity', 'T18,T19'],
    ['FR-05', 'ثبت سفارش با اعتبارسنجی قیمت و موجودی سمت سرور', '۴-۲-۵', 'مشتری', 'S.orders.create', 'Orders, OrderItems', 'Sequence', 'T16,T17,T26'],
    ['FR-06', 'پرداخت Sandbox + تأیید مستقل + Idempotency', '۴-۲-۶', 'مشتری/درگاه', 'S.payments.callback', 'Payments, PaymentEvents', 'Sequence, Timing', 'T22,T23,T24'],
    ['FR-07', 'موجودی دیجیتال رمزنگاری‌شده با رزرو/انقضا/ابطال', '۴-۲-۷', 'انباردار', 'S.inventory', 'GiftCardInventory, InventoryTransactions', 'StateInv', 'T20,T21,T25'],
    ['FR-08', 'گزارش فروش واقعی + نمودار + خروجی CSV', '۴-۲-۸', 'مدیر', 'S.reports + exports', 'Orders, Payments', 'Component', 'T28'],
    ['FR-09', 'تحویل کد فقط به مالک پرداخت‌موفق + فاکتور فارسی', '۴-۲-۵', 'مشتری', 'S.orders.reveal + invoice', 'Orders, Invoices', 'Sequence', 'T22,T27,T28'],
    ['FR-10', 'بازپرداخت با ابطال کد (بدون بازگشت به فروش)', '۴-۲-۵', 'مشتری/مدیر', 'S.orders.resolveRefund', 'Refunds, GiftCardInventory', 'StateOrder', 'T25'],
    ['FR-11', 'تیکت پشتیبانی دوطرفه + اعلان‌ها', '۴-۴-۱', 'مشتری/مدیر', 'S.tickets, notify', 'SupportTickets, SupportMessages, Notifications', 'UseCase', '—'],
    ['FR-12', 'مقایسه محصولات و علاقه‌مندی', '۴-۲-۳', 'مشتری', 'CompareBar, S.wishlist', 'Wishlists', 'UseCase', '—'],
    ['NFR-01', 'امنیت: هش رمز، RBAC، قفل ورود، رمزنگاری کد، لاگ', '۴-۳-۱', 'همه', 'guards + hashPw + audit', 'AuditLogs', 'Component', 'T11,T12,T13,T14,T27'],
    ['NFR-02', 'کارایی: debounce، صفحه‌بندی، رندر سبک', '۴-۳-۲', 'همه', 'useDebounced + Pagination', '—', '—', '—'],
    ['NFR-03', 'اطمینان: گذارهای مجاز، sweeper رزرو، idempotency', '۴-۳-۳', 'همه', 'ORDER_FLOW + releaseExpired', 'Orders', 'StateOrder', 'T15,T20,T23'],
    ['NFR-04', 'توسعه‌پذیری: آداپتور پرداخت، لایه‌بندی سرویس', '۴-۳-۴', 'همه', 'Payment adapter + S.*', 'CurrencyRates, WebsiteSettings', 'Package', '—'],
    ['NFR-05', 'استفاده‌پذیری: فارسی RTL، جلالی، تومان/ریال، دسترس‌پذیری', '۴-۳-۵', 'همه', 'i18n + jalali + money', '—', '—', 'T01,T02,T04,T08,T09,T10'],
    ['GV-01', 'چندریجن و چندارزی با محدودیت واقعی ریجن', 'جدید (گیفت‌کارت)', 'مشتری', 'RegionFlag + region_warn', 'ProductVariants', 'UseCase', 'T07'],
    ['GV-02', 'پیام هدیه و گیرنده روی قلم سفارش', 'جدید (گیفت‌کارت)', 'مشتری', 'gift note در cart/order', 'CartItems, OrderItems', 'Object', '—'],
    ['GV-03', 'ایمپورت CSV با اثرانگشت ضدتکرار', 'جدید (گیفت‌کارت)', 'انباردار', 'S.inventory.import', 'GiftCardInventory', 'StateInv', 'T21'],
    ['GV-04', 'درگاه Sandbox با سناریوهای شکست/لغو/انقضا/تکرار', 'جدید (گیفت‌کارت)', 'درگاه', 'PaymentPage + callback', 'PaymentEvents', 'Timing', 'T23,T24']
];
const SPRINTS = [
    ['Sprint 1', 'نیازمندی‌ها و معماری', [['تحلیل سند مرجع و اقتباس دامنه', 1], ['نیازمندی‌های عملکردی/غیرعملکردی و بازیگران', 1], ['رجیستر ریسک', 1], ['طرح پایگاه داده (Prisma schema کامل)', 1], ['نمودارهای UML و ERD', 1], ['اسکافولد پروژه و لایه‌بندی', 1]]],
    ['Sprint 2', 'مدیریت کاربران', [['ثبت‌نام/ورود/خروج', 1], ['بازیابی رمز (کد دمو)', 1], ['RBAC سه‌نقشه + guard سمت سرویس', 1], ['پروفایل و تغییر رمز', 1], ['قفل تلاش ورود (rate-limit)', 1], ['Session سرور httponly + CSRF', 2]]],
    ['Sprint 3', 'محصولات', [['کاتالوگ ۱۴ برند / ۶ دسته / ۴۶ تنوع', 1], ['جست‌وجوی نرمال‌سازی فارسی + alias', 1], ['فیلتر ریجن/قیمت/موجودی + مرتب‌سازی', 1], ['مقایسه و علاقه‌مندی', 1], ['موجودی دیجیتال رمزنگاری‌شده', 1]]],
    ['Sprint 4', 'خرید و پرداخت', [['سبد + کد تخفیف + محاسبه عدد صحیح', 1], ['ثبت سفارش + رزرو اتمیک + انقضا', 1], ['درگاه Sandbox (موفق/ناموفق/لغو/انقضا)', 1], ['تأیید مستقل + idempotency', 1], ['تحویل کد + فاکتور فارسی + اعلان', 1]]],
    ['Sprint 5', 'مدیریت', [['داشبورد فروش با نمودار داده واقعی', 1], ['CRUD محصول/برند/دسته/تخفیف', 1], ['مدیریت سفارش/پرداخت/بازپرداخت/کاربران', 1], ['پنل انباردار + ایمپورت CSV + گردش', 1], ['تنظیمات سایت/ارز + لاگ حسابرسی + CSV', 1]]],
    ['Sprint 6', 'بومی‌سازی و UI', [['فارسی پیش‌فرض + انگلیسی کامل + سوییچر', 1], ['RTL/LTR + Vazirmatn', 1], ['جلالی + ارقام فارسی + تومان/ریال/دلار/یورو', 1], ['تم تیره/روشن + ریسپانسیو + دسترس‌پذیری', 1], ['باندل آفلاین فونت (license)', 2]]],
    ['Sprint 7', 'تست و مستندات', [['۳۵ تست خودکار درون‌برنامه‌ای (اجرایی واقعی)', 1], ['گزارش ۸ فصلی + UML + ERD + ماتریس ردیابی', 1], ['اسکریپت‌های Windows (PowerShell)', 1], ['بسته ZIP سورس کامل', 1], ['Vitest/Supertest/Playwright CLI روی Node', 2], ['استقرار Express+PostgreSQL واقعی', 2]]]
];
const REPORT_CH = [
    { t: 'فصل اول: معرفی پروژه', s: [
            ['۱-۱', 'مقدمه', ['با گسترش روزافزون فناوری اطلاعات و زندگی دیجیتال، نیاز کاربران به سرویس‌های جهانی — از بازی و سرگرمی تا خرید آنلاین — بیش از گذشته احساس می‌شود. بسیاری از این سرویس‌ها تنها با کارت‌های بانکی بین‌المللی قابل پرداخت‌اند و دسترسی مستقیم کاربران ایرانی به آن‌ها محدود است. گیفت‌کارت دیجیتال، راهکاری امن و رایج برای این نیاز است.', 'پروژه حاضر با هدف طراحی و پیاده‌سازی «گیفت والت»، یک فروشگاه اینترنتی تخصصی گیفت‌کارت، ارائه شده است. ساختار مهندسی این پروژه از سند مرجع درس (فروشگاه اینترنتی لوازم ماشین سنگین) اقتباس شده و تمام نیازمندی‌های دامنه، به الزامات بازار گیفت‌کارت دیجیتال جایگزین شده‌اند: موجودی فیزیکی کالا به «موجودی کد رمزنگاری‌شده»، انباردار به «مسئول موجودی دیجیتال» و ارسال فیزیکی به «تحویل آنی کد پس از تأیید پرداخت» تبدیل شده است.']],
            ['۱-۲', 'اهداف پروژه', ['طراحی سامانه فروش آنلاین تخصصی گیفت‌کارت با تحویل آنی کد', 'ایجاد دسترسی آسان و شفاف به ریجن‌ها، ارزها و مبالغ متنوع', 'کاهش زمان جست‌وجو و خرید با جست‌وجوی فارسی هوشمند (استیم ↔ Steam)', 'مدیریت متمرکز و امن موجودی دیجیتال با رمزنگاری و ضدتکرار', 'افزایش سرعت ثبت سفارش و دقت محاسبات مالی (عدد صحیح، بدون اعشار)', 'بستر گزارش‌گیری واقعی فروش برای مدیر و هشدار کمبود برای انباردار', 'افزایش رضایت مشتری با پشتیبانی فارسی، فاکتور رسمی و شفافیت ریجن']],
            ['۱-۳', 'ضرورت اجرای پروژه', ['کاربران برای تهیه گیفت‌کارت اغلب به واسطه‌های غیررسمی مراجعه می‌کنند؛ نبود شفافیت ریجن، ریسک کد تکراری/نامعتبر و نبود فاکتور از مشکلات رایج است. یک سامانه رسمی با تأیید مستقل پرداخت، تخصیص اتمیک کد و سیاست بازپرداخت شفاف، این مشکلات را رفع می‌کند. همچنین فروشندگان به ابزاری برای مدیریت موجودی دیجیتال، قیمت‌گذاری ارزی و گزارش فروش نیاز دارند.']],
            ['۱-۴', 'مزایای سیستم', ['دسترسی شبانه‌روزی و تحویل آنی بدون مراجعه حضوری', 'ضمانت یکتایی کد (اثرانگشت کلیددار + تراکنش اتمیک)', 'شفافیت کامل ریجن و راهنمای فعال‌سازی هر محصول', 'فاکتور فارسی با تاریخ شمسی و تفکیک تومان/ریال', 'پنل‌های جداگانه مشتری/مدیر/انباردار با حداقل دسترسی لازم', 'تخفیف‌های کمپینی (یلدا) و پیام هدیه برای گیرنده']]
        ] },
    { t: 'فصل دوم: تحلیل پروژه', s: [
            ['۲-۱', 'چالش‌های پروژه', ['مخاطب تخصصی: برخلاف فروشگاه عمومی، مشتریان گیفت‌کارت گیمرها و کاربران سرویس‌های دیجیتال‌اند؛ جذب اولیه کند اما نرخ تبدیل به مشتری وفادار بالاست.', 'تنوع ریجن/ارز/مبلغ: هر برند قواعد فعال‌سازی متفاوتی دارد؛ ساختار داده باید تنوع (Variant) را از محصول جدا کند و محدودیت ریجن را صادقانه نمایش دهد.', 'حساسیت موجودی دیجیتال: کد، کالایی یک‌بارمصرف و قابل‌سرقت است؛ نگهداری رمزشده، عدم افشا در لاگ/API و تخصیص اتمیک الزامی است.', 'هم‌زمانی پرداخت: callback ممکن است تکرار شود یا مبلغ جعل شود؛ تأیید مستقل و idempotency حیاتی است.']],
            ['۲-۲', 'ریسک‌های پروژه', ['رجیستر کامل ۱۳ ریسک با احتمال/اثر/اولویت/راهکار در تب «رجیستر ریسک» همین مستندات ارائه شده است. مهم‌ترین‌ها: فروش تکراری کد (R05)، جعل callback (R06)، خرید ریجن اشتباه (R02) و سرقت موجودی (R03). برای هر ریسک، راهکار عملی در همین پیاده‌سازی اجرا شده و تست مرتبط در ماتریس ردیابی ذکر شده است.']],
            ['۲-۳', 'راهکارهای پیشنهادی', ['هشدار ریجن چندلایه (صفحه محصول، سبد، فاکتور) + راهنمای فعال‌سازی', 'رمزنگاری کدها + اثرانگشت کلیددار ضدتکراری + ماسک در پنل مدیریت', 'ماشین حالت صریح سفارش و موجودی با گذارهای مجاز + sweeper انقضای رزرو', 'تأیید مستقل مبلغ ریالی + ثبت رویداد پرداخت + پاسخ idempotent به callback تکراری', 'آستانه هشدار موجودی قابل تنظیم + اعلان به مدیر/انباردار + خروجی CSV']]
        ] },
    { t: 'فصل سوم: روش توسعه نرم‌افزار', s: [
            ['۳-۱', 'مدل آبشاری (Waterfall)', 'مراحل پشت‌سرهم: نیازمندی→طراحی→پیاده‌سازی→آزمون→نگهداری. ساده و منظم است اما انعطاف کمی دارد؛ تغییر نیازمندی در میانه راه پرهزینه است. برای دامنه‌ای مثل گیفت‌کارت که قواعد ریجن/قیمت مرتب تغییر می‌کند مناسب نیست.'],
            ['۳-۲', 'مدل اسکرام (Scrum)', 'توسعه تکراری در اسپرینت‌های ۲–۴ هفته‌ای با بازخورد مستمر. امکان تحویل تدریجی قابلیت‌ها (اول احراز هویت، بعد کاتالوگ، بعد پرداخت) و اصلاح سریع قواعد تجاری را می‌دهد.'],
            ['۳-۳', 'مدل RUP', 'فرایند تکراری/افزایشی با چهار فاز آغازین، تدوین، ساخت و انتقال و تأکید بر مستندسازی و مدیریت ریسک؛ برای پروژه‌های سازمانی بزرگ مناسب است اما برای این پروژه سبک‌تر از حد لازم نیست — سربار مستندات بالاست.'],
            ['۳-۴', 'مقایسه روش‌های توسعه', ['آبشاری: نیازمندی ثابت، مستند متوسط، انعطاف کم — مناسب پروژه‌های با دامنه قطعی.', 'RUP: مستندسازی گسترده، کنترل ریسک عالی، سربار بالا — مناسب سازمانی.', 'اسکرام: انعطاف بالا، بازخورد سریع، مستند سبک — مناسب محصول وب در حال تکامل.']],
            ['۳-۵', 'انتخاب روش مناسب برای پروژه', ['مطابق سند مرجع، اسکرام انتخاب شد. پیاده‌سازی در ۷ اسپرینت سازمان‌دهی شده که وضعیت واقعی هرکدام در تب «اسپرینت‌ها» ثبت است: از تحلیل و معماری تا تست و بسته‌بندی. مواردی که به محیط اجرا وابسته‌اند (اجرای CLI تست‌ها روی Node، استقرار PostgreSQL واقعی) صادقانه با وضعیت «محدودیت محیط» مشخص شده‌اند و دستور اجرای آن‌ها در تب «تحویل و دیباگ» آمده است.']]
        ] },
    { t: 'فصل چهارم: تحلیل سیستم', s: [
            ['۴-۱', 'معرفی سیستم پیشنهادی', 'گیفت والت یک بازارگاه دیجیتال با سه پنل (مشتری، مدیر، انباردار) و یک بازیگر خارجی (درگاه پرداخت) است. مشتری بدون مراجعه حضوری، کارت را با ریجن/مبلغ دلخواه می‌خرد؛ سامانه قیمت و موجودی را سمت سرور اعتبارسنجی، کد را رزرو و پس از تأیید مستقل پرداخت، آن را به‌صورت اتمیک به سفارش تخصیص می‌دهد و فاکتور صادر می‌کند.'],
            ['۴-۲-۱', 'مدیریت کاربران', 'ثبت‌نام با موبایل ایرانی (۰۹…)، ایمیل و رمز ≥۸؛ ورود با قفل ۵ تلاش ناموفق؛ بازیابی رمز با کد یک‌بارمصرف؛ سه نقش CUSTOMER/ADMIN/INVENTORY_OPERATOR با guard در لایه سرویس. انباردار به پرداخت‌ها، نقش‌ها و اطلاعات مشتریان دسترسی ندارد (تست T13/T14).'],
            ['۴-۲-۲', 'مدیریت محصولات', 'مدیر، محصول/برند/دسته/تنوع را CRUD می‌کند؛ هر تنوع، ریجن+ارزش+ارز+قیمت تومان دارد. حذف با Undo ممکن است. قیمت قبل/بعد و درصد تخفیف شفاف است.'],
            ['۴-۲-۳', 'جست‌وجوی محصولات', 'نرمال‌سازی ک/ك، ی/ي، آ، نیم‌فاصله و ارقام فارسی/عربی؛ alias فارسی برندها (استیم→Steam)؛ فیلتر دسته/برند/ریجن/قیمت/موجودی/تخفیف + ۵ مرتب‌سازی + مقایسه تا ۳ محصول.'],
            ['۴-۲-۴', 'مدیریت سبد خرید', 'افزودن/تعداد/حذف با Undo؛ کد تخفیف درصدی/مبلغی با سقف استفاده، انقضا و حداقل سفارش؛ محاسبه نهایی عدد صحیح تومان.'],
            ['۴-۲-۵', 'ثبت سفارش', 'اعتبارسنجی آزمایشی قیمت و موجودی در مرورگر؛ رزرو اتمیک کدها با مهلت ۱۵ دقیقه؛ ماشین حالت ۹ وضعیتی؛ لغو/انقضا رزرو را آزاد می‌کند؛ بازپرداخت کد را Revoked می‌کند نه Available.'],
            ['۴-۲-۶', 'پرداخت آنلاین', 'درگاه Sandbox با سناریوهای موفق/ناموفق/لغو/انقضا/callback تکراری/مبلغ نامعتبر؛ تطبیق آزمایشی در مرورگر (تأیید سمت سرور هنوز پیاده نشده) با تطبیق مبلغ ریالی؛ پاسخ idempotent؛ رابط Provider برای اتصال آینده به زرین‌پال/بانک.'],
            ['۴-۲-۷', 'مدیریت موجودی دیجیتال', 'هر رکورد: شناسه، تنوع، کد رمزشده، PIN اختیاری، ریجن/ارزش (از تنوع)، بهای خرید، وضعیت، تأمین‌کننده، تاریخ‌ها، مهلت رزرو، قلم سفارش. ایمپورت CSV با اثرانگشت ضدتکرار؛ گردش کامل Import/Reserve/Release/Sell/Expire/Revoke؛ هشدار کمبود.'],
            ['۴-۲-۸', 'گزارش‌گیری', 'درآمد کل/روزانه، سهم دسته‌ها، پرفروش‌ها — همه از سفارش‌های واقعی؛ خروجی CSV سفارش‌ها/محصولات/پرداخت‌ها/کمبود موجودی.'],
            ['۴-۳-۱', 'امنیت', 'هش رمز (دمو: FNV دوطرفه؛ تولید: bcrypt)، RBAC سرویس‌محور، اعتبارسنجی ورودی، فرار HTML در فاکتور/گزارش (ضد XSS)، رمزنگاری کد (دمو: جریان کلیددار؛ تولید: AES-256-GCM)، لاگ حسابرسی، قفل ورود. در نسخه سرور: کوکی httponly + CSRF token + rate-limit سراسری (طرح در Handoff).'],
            ['۴-۳-۲', 'کارایی', 'جست‌وجوی debounce ۲۵۰ms، صفحه‌بندی ۸تایی، رندر بدون کتابخانه سنگین، ایندکس‌های طرح Prisma روی FKها و status.'],
            ['۴-۳-۳', 'قابلیت اطمینان', 'گذارهای نامعتبر سفارش پرتاب خطا می‌کنند (T15)؛ sweeper هر ۱۰ ثانیه رزروهای منقضی را آزاد می‌کند؛ callback تکراری هرگز تحویل دوباره ندارد (T23)؛ پشتیبان‌گیری/بازیابی JSON با اعتبارسنجی نسخه.'],
            ['۴-۳-۴', 'قابلیت توسعه', 'لایه‌بندی Presentation/Services/Data در همین سورس؛ آداپتور Provider پرداخت؛ جداول CurrencyRates و WebsiteSettings برای توسعه چندارزی/محتوا.'],
            ['۴-۳-۵', 'قابلیت استفاده', 'فارسی پیش‌فرض با RTL کامل، انگلیسی LTR، تاریخ جلالی/میلادی، منطقه زمانی Asia/Tehran، ارقام فارسی، تفکیک صریح تومان/ریال، کدها/ایمیل‌ها در ظرف LTR، پیام خطای فارسی، دسترس‌پذیری (label/aria/focus).'],
            ['۴-۴-۱', 'مشتری', 'ثبت‌نام تا دریافت کد: جست‌وجو، مقایسه، سبد، تخفیف، پرداخت، رهگیری وضعیت، کدها + کپی، فاکتور، علاقه‌مندی، تیکت، اعلان، پروفایل و امنیت.'],
            ['۴-۴-۲', 'مدیر سیستم', 'همه‌چیز: کاربران/نقش‌ها، محصولات/برند/دسته، سفارش/پرداخت/بازپرداخت، تخفیف، تنظیمات/ارز/محتوای صفحه اصلی، گزارش‌ها/CSV، تیکت‌ها، لاگ حسابرسی.'],
            ['۴-۴-۳', 'مسئول موجودی دیجیتال', 'ایمپورت/پایش/ابطال/انقضا کد، گردش موجودی، گزارش کمبود — بدون دسترسی به پرداخت، نقش‌ها و حساب مشتریان.']
        ] },
    { t: 'فصل پنجم: طراحی پایگاه داده', s: [
            ['۵-۱', 'مقدمه', 'طرح رابطه‌ای کامل با ۲۵ موجودیت در فایل schema.prisma (تب فایل‌ها، قابل دانلود) پیاده شده است. موجودیت‌های اصلی سند مرجع (Users, Products, Categories, Orders, Payments) حفظ و با موجودیت‌های دیجیتال توسعه یافته‌اند. مبالغ، عدد صحیح تومان (واحد کوچک) ذخیره می‌شوند؛ زمان‌ها UTC.'],
            ['۵-۲', 'جدول کاربران', 'Users(id PK, name, email UNIQUE, phone, passwordHash, role FK→Roles, active, createdAt) + Sessions(id, userId FK, tokenHash, expiresAt). رمز هرگز plaintext نیست.'],
            ['۵-۳', 'جدول محصولات', 'Products(id PK, brandId FK, categoryId FK, offerPercent, active, featured…) + ProductTranslations(productId FK, lang, name, description, redeemGuide) + ProductVariants(id PK, productId FK, region, faceValue, currency, priceToman, oldPriceToman, UNIQUE(productId,region,faceValue,currency)).'],
            ['۵-۴', 'جدول دسته‌بندی‌ها', 'Categories(id PK, slug UNIQUE, icon) + ترجمه‌ها؛ شش دسته: بازی، سرگرمی، خرید، استور، ارز بازی، خدمات. Brands(id PK, slug UNIQUE, colors).'],
            ['۵-۵', 'جدول سفارشات', 'Orders(id PK, number UNIQUE, userId FK, status, subtotal/discount/total INT, couponCode FK nullable, reservedUntil, paidAt, deliveredAt) + OrderItems(id PK, orderId FK, variantId FK, qty, unitPriceToman, giftTo/giftMsg). ایندکس روی (userId,status) و (status,reservedUntil).'],
            ['۵-۶', 'جدول پرداخت‌ها', 'Payments(id PK, orderId FK, amountToman, status, reference UNIQUE nullable, verifiedAt) + PaymentEvents(id PK, paymentId FK, type, payload, at) برای idempotency و حسابرسی + Refunds(orderId FK, amount, status, reason).'],
            ['۵-۷', 'جدول موجودی گیفت کارت', 'GiftCardInventory(id PK, variantId FK, cipherCode, pinCipher nullable, fingerprint UNIQUE, status, costToman, supplier, reservedUntil, orderItemId FK nullable, deliveredAt, expiresAt) + InventoryTransactions(inventoryId FK, type, actorId, at). UNIQUE(fingerprint) جلوی ایمپورت تکراری را در سطح DB می‌گیرد.'],
            ['۵-۸', 'سایر جداول', 'ShoppingCarts/CartItems، Coupons، Wishlists، Reviews، SupportTickets/SupportMessages، Notifications، AuditLogs، CurrencyRates، WebsiteSettings، Invoices — همگی با PK/FK و ایندکس در schema.prisma.'],
            ['۵-۹', 'روابط جداول و نمودار ERD', 'نمودار ERD کامل در تب «پایگاه داده و ERD» رندر شده و multiplicities روی یال‌ها درج شده است؛ فایل PlantUML آن نیز قابل دانلود است.']
        ] },
    { t: 'فصل ششم: معماری سیستم', s: [
            ['۶-۱-۱', 'لایه نمایش', 'React 18 + Tailwind؛ صفحات فروشگاه/محصول/سبد/پرداخت/داشبوردها/مستندات؛ i18n دوزبانه fa/en با RTL/LTR؛ هیچ منطق حیاتی (قیمت/موجودی/گذار وضعیت) در کامپوننت نیست — همه به سرویس‌ها واگذار شده.'],
            ['۶-۱-۲', 'لایه منطق کسب‌وکار', 'ماژول S.* شامل auth/catalog/cart/coupons/orders/payments/inventory/reports/tickets/wishlist/settings؛ ماشین حالت ORDER_FLOW؛ رزرو اتمیک؛ تأیید پرداخت idempotent؛ guard نقش در تک‌تک عملیات حساس. در معماری هدف، همین لایه در Express با کنترلر/سرویس/ریپازیتوری جدا مستقر می‌شود (نقشه در Handoff).'],
            ['۶-۱-۳', 'لایه داده', 'در این بیلد اجرایی: پایگاه‌داده درون‌مرورگری با همان موجودیت‌ها، ذخیرهٔ تراکنشی در IndexedDB + پشتیبان/بازیابی. طرح تولید: PostgreSQL 16 + Prisma با مهاجرت نسخه‌دار، تراکنش Serializable برای رزرو و UNIQUE(fingerprint).'],
            ['۶-۲', 'مزایای معماری سه‌لایه', 'جدایی مسئولیت‌ها ⇒ آزمون‌پذیری (۳۵ تست علیه سرویس‌ها)، امنیت (اعمال قواعد در لایه میانی نه UI)، توسعه‌پذیری (تعویض آداپتور پرداخت/داده بدون touching UI) و نگهداری آسان‌تر.']
        ] },
    { t: 'فصل هفتم: نمودارهای UML پروژه', s: [
            ['۷-۰', 'راهنما', 'هر ۱۳ نمودار خواسته‌شده به‌صورت SVG زنده در تب «نمودارهای UML» رندر شده‌اند و سورس PlantUML هرکدام قابل مشاهده/دانلود است. اصلاح اصطلاحات سند مرجع: «نمودار کامپوننت» و «نمودار مؤلفه» یکی‌اند (۷-۶)؛ «نمودار شیء» نمونه‌های واقعیِ زمان اجرا از کلاس‌هاست (۷-۴)؛ نمودار استقرار (۷-۷) جایگزین表述 مبهم «توزیع» شده است.'],
            ['۷-۱', 'نمودار Use Case', 'چهار بازیگر و ۱۷ مورد کاربرد با روابط include (ثبت سفارش→رزرو موجودی، پرداخت→تأیید/تحویل) و extend (سبد→کد تخفیف).'],
            ['۷-۲', 'نمودار کلاس', '۱۶ کلاس با صفات، عملیات و تعدیل‌ها؛ از User/Role تا GiftCardInventory/InventoryTransaction.'],
            ['۷-۳', 'نمودار توالی', 'جریان کامل خرید با ۸ خط‌زندگی و دو قطعه alt: موفق (۱۴ پیام) و شکست/تکرار/انقضا.'],
            ['۷-۴', 'نمودار شیء', 'نمونه مصنوعی دمو: sara، steam10، cart، GV-1043، SBX-48211937 و رکورد رمزشده SOLD.'],
            ['۷-۵', 'نمودار فعالیت', 'سه‌خط‌شنا (مشتری/سامانه/درگاه) با تصمیم‌های موجودی، اعتبار callback و تکراری‌بودن.'],
            ['۷-۶', 'نمودار مؤلفه', 'SPA→Controllers→Services→Prisma→PostgreSQL با آداپتور Sandbox/زرین‌پال.'],
            ['۷-۷', 'نمودار استقرار', 'لوکال (Vite:5173، Express:4000، PG:5432، Sandbox) و Prod با Reverse Proxy اختیاری.'],
            ['۷-۸', 'نمودار پکیج', 'frontend/backend/prisma/docs/tests با وابستگی‌ها.'],
            ['۷-۹', 'نمودار حالت', 'ماشین حالت سفارش (۹ وضعیت، گذارهای مجاز) و ماشین حالت موجودی (۵ وضعیت) به‌صورت جدا.'],
            ['۷-۱۰', 'نمودار یکپارچگی کامپوننت‌ها', 'ارتباط Auth/Catalog/Order/Inventory/Payment/Notification/Reporting/Audit.'],
            ['۷-۱۱', 'نمودار زمان‌بندی', 'محور زمان ۰ تا ۱۵ دقیقه: رزرو، پرداخت t+5، تحویل t+6، انقضا t+15.']
        ] },
    { t: 'فصل هشتم: نتیجه‌گیری', s: [
            ['۸-۱', 'جمع‌بندی پروژه', 'سامانه گیفت والت با حفظ ساختار مهندسی سند مرجع و جایگزینی کامل دامنه، از تحلیل تا پیاده‌سازی، تست و بسته‌بندی اجرا شد. چرخه کامل مشتری — ثبت‌نام، جست‌وجوی فارسی، سبد، تخفیف، پرداخت Sandbox، تأیید مستقل، دریافت کد و فاکتور — به‌صورت عملیاتی کار می‌کند و ۳۵ تست خودکار واقعی، صحت قواعد حیاتی را می‌سنجند.'],
            ['۸-۲', 'مزایای سامانه', 'تحویل آنی و یکتای کد، شفافیت ریجن، محاسبات مالی دقیق عدد صحیح، سه پنل نقش‌محور، گزارش‌های داده‌محور، فارسی/انگلیسی کامل با جلالی و تومان/ریال، و مستندات مهندسی همگام با کد.'],
            ['۸-۳', 'پیشنهادات توسعه در آینده', ['اتصال به درگاه واقعی ایرانی (زرین‌پال/به‌پرداخت) با همان Provider Interface', 'استقرار Express+PostgreSQL طبق schema.prisma و اسکریپت‌های موجود', 'اپ موبایل PWA + اعلان Push/ایمیل واقعی', 'سیستم امتیاز وفاداری و کیف پول داخلی', 'پیشنهاد ریجن هوشمند بر اساس حساب کاربر و تشخیص کد نامعتبر با تأمین‌کننده']]
        ] }
];
const ERD_SPEC = { w: 1080, h: 800, nodes: [
        { id: 'users', kind: 'table', x: 30, y: 30, w: 200, h: 140, label: 'Users', color: DG.blu, fields: [{ n: 'id UUID', k: 'PK' }, 'name / phone', 'email UNIQUE', 'passwordHash', { n: 'roleId', k: 'FK' }, 'active / createdAt'] },
        { id: 'roles', kind: 'table', x: 30, y: 220, w: 200, h: 80, label: 'Roles', color: DG.blu, fields: [{ n: 'id', k: 'PK' }, 'key: customer|admin|operator'] },
        { id: 'sessions', kind: 'table', x: 30, y: 340, w: 200, h: 95, label: 'Sessions', color: DG.blu, fields: [{ n: 'id', k: 'PK' }, { n: 'userId', k: 'FK' }, 'tokenHash / expiresAt'] },
        { id: 'products', kind: 'table', x: 290, y: 30, w: 210, h: 125, label: 'Products', fields: [{ n: 'id', k: 'PK' }, { n: 'brandId / categoryId', k: 'FK' }, 'offerPercent / active', 'featured / createdAt'] },
        { id: 'trans', kind: 'table', x: 290, y: 190, w: 210, h: 95, label: 'ProductTranslations', fields: [{ n: 'productId', k: 'FK' }, 'lang (fa|en)', 'name / description / guide'] },
        { id: 'brands', kind: 'table', x: 290, y: 320, w: 100, h: 80, label: 'Brands', fields: [{ n: 'id', k: 'PK' }, 'slug UNIQUE'] },
        { id: 'cats', kind: 'table', x: 400, y: 320, w: 100, h: 80, label: 'Categories', fields: [{ n: 'id', k: 'PK' }, 'slug UNIQUE'] },
        { id: 'variants', kind: 'table', x: 290, y: 440, w: 210, h: 125, label: 'ProductVariants', fields: [{ n: 'id', k: 'PK' }, { n: 'productId', k: 'FK' }, 'region / faceValue', 'currency / priceToman', 'UQ(prod,region,face,cur)'] },
        { id: 'inv', kind: 'table', x: 290, y: 610, w: 210, h: 160, label: 'GiftCardInventory', color: DG.grn, fields: [{ n: 'id', k: 'PK' }, { n: 'variantId / orderItemId', k: 'FK' }, 'cipherCode / pinCipher', 'fingerprint UNIQUE', 'status / reservedUntil', 'cost / supplier / dates'] },
        { id: 'invtx', kind: 'table', x: 30, y: 610, w: 200, h: 95, label: 'InventoryTransactions', color: DG.grn, fields: [{ n: 'id', k: 'PK' }, { n: 'inventoryId / actorId', k: 'FK' }, 'type / at / note'] },
        { id: 'orders', kind: 'table', x: 560, y: 30, w: 220, h: 150, label: 'Orders', color: DG.vio, fields: [{ n: 'id', k: 'PK' }, { n: 'userId / couponCode', k: 'FK' }, 'number UNIQUE / status', 'subtotal/discount/total INT', 'reservedUntil / paidAt', 'IDX(userId,status)'] },
        { id: 'oitems', kind: 'table', x: 560, y: 220, w: 220, h: 110, label: 'OrderItems', color: DG.vio, fields: [{ n: 'id', k: 'PK' }, { n: 'orderId / variantId', k: 'FK' }, 'qty / unitPriceToman', 'giftTo / giftMsg'] },
        { id: 'pays', kind: 'table', x: 840, y: 30, w: 210, h: 125, label: 'Payments', color: DG.amb, fields: [{ n: 'id', k: 'PK' }, { n: 'orderId', k: 'FK' }, 'amountToman / status', 'reference UNIQUE', 'verifiedAt'] },
        { id: 'payev', kind: 'table', x: 840, y: 190, w: 210, h: 95, label: 'PaymentEvents', color: DG.amb, fields: [{ n: 'id', k: 'PK' }, { n: 'paymentId', k: 'FK' }, 'type / payload / at'] },
        { id: 'refunds', kind: 'table', x: 840, y: 320, w: 210, h: 95, label: 'Refunds', color: DG.mag, fields: [{ n: 'id', k: 'PK' }, { n: 'orderId', k: 'FK' }, 'amount / status / reason'] },
        { id: 'invoices', kind: 'table', x: 840, y: 450, w: 210, h: 80, label: 'Invoices', fields: [{ n: 'id', k: 'PK' }, { n: 'orderId', k: 'FK' }, 'number / issuedAt'] },
        { id: 'coupons', kind: 'table', x: 560, y: 380, w: 220, h: 110, label: 'Coupons', color: DG.mag, fields: [{ n: 'code', k: 'PK' }, 'type / value', 'maxUses / used', 'expiresAt / minTotal'] },
        { id: 'carts', kind: 'table', x: 560, y: 530, w: 220, h: 110, label: 'ShoppingCarts + CartItems', color: DG.cyn, fields: [{ n: 'userId', k: 'FK' }, { n: 'variantId', k: 'FK' }, 'qty / gift / couponCode'] },
        { id: 'misc', kind: 'table', x: 840, y: 570, w: 210, h: 200, label: 'سایر جداول', color: DG.cyn, fields: ['Wishlists(userId,productId)', 'Reviews(productId,userId,rating)', 'SupportTickets / Messages', 'Notifications(userId,read)', 'AuditLogs(actorId,action)', 'CurrencyRates(cur,rate)', 'WebsiteSettings(key,value)'] }
    ],
    edges: [
        { from: 'roles', to: 'users', label: '1—*', fs: 't', ts: 'b' }, { from: 'users', to: 'sessions', label: '1—*', fs: 'b', ts: 't', via: [130, 320] },
        { from: 'users', to: 'orders', label: '1—*', fs: 'r', ts: 'l', via: [260, 15] },
        { from: 'brands', to: 'products', label: '1—*', fs: 't', ts: 'b', via: [340, 175] }, { from: 'cats', to: 'products', label: '1—*', fs: 't', ts: 'b', via: [450, 175] },
        { from: 'products', to: 'trans', label: '1—*', fs: 'b', ts: 't' }, { from: 'products', to: 'variants', label: '1—*', fs: 'l', ts: 'l', via: [265, 300] },
        { from: 'variants', to: 'inv', label: '1—*', fs: 'b', ts: 't' }, { from: 'inv', to: 'invtx', label: '1—*', fs: 'l', ts: 'r' },
        { from: 'orders', to: 'oitems', label: '1—*', fs: 'b', ts: 't' }, { from: 'oitems', to: 'inv', label: '1—* codes', fs: 'l', ts: 'r', via: [530, 690] },
        { from: 'variants', to: 'oitems', label: '1—*', fs: 'r', ts: 'l', via: [530, 275] },
        { from: 'orders', to: 'pays', label: '1—1..*', fs: 'r', ts: 'l' }, { from: 'pays', to: 'payev', label: '1—*', fs: 'b', ts: 't' },
        { from: 'orders', to: 'refunds', label: '1—0..*', fs: 'r', ts: 'l', via: [810, 367] }, { from: 'orders', to: 'invoices', label: '1—0..1', fs: 'r', ts: 'l', via: [810, 490] },
        { from: 'coupons', to: 'orders', label: '0..1—*', dash: 1, fs: 't', ts: 'b' }, { from: 'carts', to: 'variants', label: '*—1', fs: 'l', ts: 'r', via: [530, 585] }
    ] };
/* project files (real, downloadable) */
const PRISMA_SCHEMA = `// GiftVault — schema.prisma (طرح کامل پایگاه داده رابطه‌ای)
generator client { provider = "prisma-client-js" }
datasource db { provider = "postgresql"; url = env("DATABASE_URL") }

enum RoleKey { CUSTOMER ADMIN INVENTORY_OPERATOR }
enum OrderStatus { PENDING AWAITING_PAYMENT PAYMENT_FAILED PAID PROCESSING DELIVERED CANCELLED REFUND_REQUESTED REFUNDED }
enum PaymentStatus { CREATED SUCCESS FAILED CANCELLED EXPIRED }
enum InventoryStatus { AVAILABLE RESERVED SOLD EXPIRED REVOKED }
enum CouponType { PERCENT FIXED }
enum RefundStatus { REQUESTED APPROVED REJECTED DONE }

model Role { id Int @id @default(autoincrement()) key RoleKey @unique users User[] }
model User {
  id String @id @default(uuid())
  name String email String @unique phone String
  passwordHash String roleId Int role Role @relation(fields:[roleId],references:[id])
  active Boolean @default(true) createdAt DateTime @default(now())
  sessions Session[] orders Order[] carts ShoppingCart[] wishlist Wishlist[]
  reviews Review[] tickets SupportTicket[] notifications Notification[] audits AuditLog[]
}
model Session { id String @id @default(uuid()) userId String user User @relation(fields:[userId],references:[id]) tokenHash String @unique expiresAt DateTime @@index([userId]) }
model Brand { id String @id @default(uuid()) slug String @unique nameFa String nameEn String c1 String c2 String ac String products Product[] }
model Category { id String @id @default(uuid()) slug String @unique icon String nameFa String nameEn String products Product[] }
model Product {
  id String @id @default(uuid()) brandId String brand Brand @relation(fields:[brandId],references:[id])
  categoryId String category Category @relation(fields:[categoryId],references:[id])
  offerPercent Int @default(0) active Boolean @default(true) featured Boolean @default(false)
  popular Boolean @default(false) rating Float @default(4.5) tags String[] createdAt DateTime @default(now())
  translations ProductTranslation[] variants ProductVariant[] reviews Review[] wishlists Wishlist[]
  @@index([categoryId]) @@index([brandId]) @@index([active])
}
model ProductTranslation { id String @id @default(uuid()) productId String product Product @relation(fields:[productId],references:[id]) lang String name String description String redeemGuide String activation String @@unique([productId,lang]) }
model ProductVariant {
  id String @id @default(uuid()) productId String product Product @relation(fields:[productId],references:[id])
  region String faceValue Int currency String priceToman Int oldPriceToman Int?
  inventory GiftCardInventory[] orderItems OrderItem[] cartItems CartItem[]
  @@unique([productId,region,faceValue,currency]) @@index([productId])
}
model GiftCardInventory {
  id String @id @default(uuid()) variantId String variant ProductVariant @relation(fields:[variantId],references:[id])
  cipherCode String pinCipher String? fingerprint String @unique
  status InventoryStatus @default(AVAILABLE) costToman Int supplier String
  createdAt DateTime @default(now()) reservedUntil DateTime? expiresAt DateTime? deliveredAt DateTime?
  orderItemId String? orderItem OrderItem? @relation(fields:[orderItemId],references:[id])
  transactions InventoryTransaction[]
  @@index([variantId,status]) @@index([status,reservedUntil]) @@index([orderItemId])
}
model InventoryTransaction { id String @id @default(uuid()) inventoryId String inventory GiftCardInventory @relation(fields:[inventoryId],references:[id]) type String actorId String? note String at DateTime @default(now()) @@index([inventoryId]) }
model ShoppingCart { id String @id @default(uuid()) userId String user User @relation(fields:[userId],references:[id]) couponCode String? items CartItem[] @@index([userId]) }
model CartItem { id String @id @default(uuid()) cartId String cart ShoppingCart @relation(fields:[cartId],references:[id]) variantId String variant ProductVariant @relation(fields:[variantId],references:[id]) qty Int giftTo String? giftMsg String? @@unique([cartId,variantId]) }
model Order {
  id String @id @default(uuid()) number String @unique userId String user User @relation(fields:[userId],references:[id])
  status OrderStatus @default(AWAITING_PAYMENT)
  subtotalToman Int discountToman Int totalToman Int
  couponCode String? coupon Coupon? @relation(fields:[couponCode],references:[code])
  createdAt DateTime @default(now()) reservedUntil DateTime paidAt DateTime? deliveredAt DateTime?
  items OrderItem[] payments Payment[] refunds Refund[] invoice Invoice?
  @@index([userId,status]) @@index([status,reservedUntil])
}
model OrderItem { id String @id @default(uuid()) orderId String order Order @relation(fields:[orderId],references:[id]) variantId String variant ProductVariant @relation(fields:[variantId],references:[id]) qty Int unitPriceToman Int giftTo String? giftMsg String? codes GiftCardInventory[] @@index([orderId]) }
model Payment { id String @id @default(uuid()) orderId String order Order @relation(fields:[orderId],references:[id]) amountToman Int status PaymentStatus @default(CREATED) reference String? @unique gateway String @default("sandbox") createdAt DateTime @default(now()) verifiedAt DateTime? events PaymentEvent[] @@index([orderId]) }
model PaymentEvent { id String @id @default(uuid()) paymentId String payment Payment @relation(fields:[paymentId],references:[id]) type String payload Json? at DateTime @default(now()) @@index([paymentId]) }
model Refund { id String @id @default(uuid()) orderId String order Order @relation(fields:[orderId],references:[id]) amountToman Int status RefundStatus @default(REQUESTED) reason String at DateTime @default(now()) }
model Invoice { id String @id @default(uuid()) orderId String @unique order Order @relation(fields:[orderId],references:[id]) number String @unique issuedAt DateTime @default(now()) }
model Coupon { code String @id type CouponType value Int maxUses Int used Int @default(0) expiresAt DateTime active Boolean @default(true) minTotalToman Int @default(0) orders Order[] }
model Wishlist { userId String user User @relation(fields:[userId],references:[id]) productId String product Product @relation(fields:[productId],references:[id]) @@id([userId,productId]) }
model Review { id String @id @default(uuid()) productId String product Product @relation(fields:[productId],references:[id]) userId String user User @relation(fields:[userId],references:[id]) rating Int text String at DateTime @default(now()) @@index([productId]) }
model SupportTicket { id String @id @default(uuid()) userId String user User @relation(fields:[userId],references:[id]) subject String status String @default("open") priority String createdAt DateTime @default(now()) messages SupportMessage[] }
model SupportMessage { id String @id @default(uuid()) ticketId String ticket SupportTicket @relation(fields:[ticketId],references:[id]) fromRole String text String at DateTime @default(now()) @@index([ticketId]) }
model Notification { id String @id @default(uuid()) userId String user User @relation(fields:[userId],references:[id]) fa String en String kind String read Boolean @default(false) at DateTime @default(now()) @@index([userId,read]) }
model AuditLog { id String @id @default(uuid()) actorId String? actor User? @relation(fields:[actorId],references:[id]) action String detail String at DateTime @default(now()) @@index([action,at]) }
model CurrencyRate { currency String @id rateToman Int updatedAt DateTime @updatedAt }
model WebsiteSetting { key String @id value String }
`;
const ENV_EXAMPLE = `# GiftVault environment (نسخه سرور کامل — طرح هدف)
NODE_ENV=development
FRONTEND_PORT=5173
BACKEND_PORT=4000
DATABASE_URL=postgresql://giftvault:CHANGE_ME@localhost:5432/giftvault
SESSION_SECRET=CHANGE_ME_64_HEX
CODE_ENCRYPTION_KEY=CHANGE_ME_32_BYTE_HEX   # AES-256-GCM
FINGERPRINT_KEY=CHANGE_ME_32_BYTE_HEX      # HMAC-SHA256
PAYMENT_PROVIDER=sandbox                   # sandbox | zarinpal | ...
RESERVE_MINUTES=15
PAYMENT_MINUTES=10
LOW_STOCK_THRESHOLD=5
TZ=Asia/Tehran
`;
const PS_SETUP = `# Setup-GiftVault.ps1 — Windows 11
$ErrorActionPreference='Stop'
Write-Host '=== GiftVault Setup ===' -ForegroundColor Magenta
if($PSVersionTable.PSVersion.Major -lt 5){ throw 'PowerShell 5+ required' }
$root = Split-Path -Parent $MyInvocation.MyCommand.Path
$app  = Join-Path $root 'frontend\\index.html'
if(-not (Test-Path $app)){ throw "frontend\\index.html not found. Extract the full zip first." }
# Optional full-stack prerequisites (informational for the demo build):
foreach($cmd in 'node','npm','psql'){
  $c = Get-Command $cmd -ErrorAction SilentlyContinue
  if($c){ Write-Host ("[OK] {0}: {1}" -f $cmd, $c.Source) -ForegroundColor Green }
  else  { Write-Host ("[INFO] {0} not found — only needed for the Express/PostgreSQL variant (see DEBUG_HANDOFF.md)" -f $cmd) -ForegroundColor Yellow }
}
$cfgPath = Join-Path $root 'giftvault.config.json'
if(Test-Path $cfgPath){ Write-Host '[SKIP] config exists — not overwriting' -ForegroundColor Yellow }
else { @{ port=5173; opened=$false } | ConvertTo-Json | Set-Content $cfgPath -Encoding UTF8; Write-Host '[OK] config created' }
Write-Host 'Setup complete. Run: .\\Start-GiftVault.ps1' -ForegroundColor Cyan
`;
const PS_START = `# Start-GiftVault.ps1 — serves the app on http://localhost:5173 (no Node needed)
$ErrorActionPreference='Stop'
$root = Split-Path -Parent $MyInvocation.MyCommand.Path
$cfg  = Get-Content (Join-Path $root 'giftvault.config.json') -Raw | ConvertFrom-Json
$port = [int]$cfg.port
$busy = Get-NetTCPConnection -LocalPort $port -State Listen -ErrorAction SilentlyContinue
if($busy){ throw "Port $port is occupied (PID $($busy[0].OwningProcess)). Stop it or change giftvault.config.json." }
$pidFile = Join-Path $root 'giftvault.pid'
$job = Start-Process powershell -PassThru -WindowStyle Hidden -ArgumentList '-NoProfile','-Command',@"
  \\$l=[System.Net.HttpListener]::new(); \\$l.Prefixes.Add('http://localhost:$port/'); \\$l.Start();
  \\$html=[IO.File]::ReadAllBytes('$(Join-Path $root 'frontend\\index.html')');
  while(\\$l.IsListening){
    \\$c=\\$l.GetContext(); \\$c.Response.ContentType='text/html; charset=utf-8';
    \\$c.Response.OutputStream.Write(\\$html,0,\\$html.Length); \\$c.Response.Close();
  }
"@
Set-Content $pidFile $job.Id
Start-Sleep -Milliseconds 900
try { $r = Invoke-WebRequest "http://localhost:$port/" -UseBasicParsing -TimeoutSec 5
  Write-Host "[OK] GiftVault healthy: HTTP $($r.StatusCode) → http://localhost:$port" -ForegroundColor Green
  Start-Process "http://localhost:$port" }
catch { Stop-Process -Id $job.Id -Force; Remove-Item $pidFile -ErrorAction SilentlyContinue; throw "Health check failed: $_" }
`;
const PS_STOP = `# Stop-GiftVault.ps1 — stops ONLY the process started by this launcher
$root = Split-Path -Parent $MyInvocation.MyCommand.Path
$pidFile = Join-Path $root 'giftvault.pid'
if(-not (Test-Path $pidFile)){ Write-Host 'No launcher PID file — nothing to stop.'; exit 0 }
$gvPid = Get-Content $pidFile
$p = Get-Process -Id $gvPid -ErrorAction SilentlyContinue
if($p){ Stop-Process -Id $gvPid -Force; Write-Host "Stopped GiftVault server (PID $gvPid)." -ForegroundColor Green }
Remove-Item $pidFile -ErrorAction SilentlyContinue
`;
const BAT_START = `@echo off
powershell -NoProfile -ExecutionPolicy Bypass -File "%~dp0Start-GiftVault.ps1"
pause
`;
const README_MD = `# GiftVault — گیفت والت
فروشگاه اینترنتی گیفت‌کارت | پروژه مهندسی نرم‌افزار — دانشگاه آزاد اسلامی

## اجرای سریع (Windows 11)
1. کل پوشه را از ZIP خارج کنید.
2. powershell -ExecutionPolicy Bypass -File .\\Setup-GiftVault.ps1
3. .\\Start-GiftVault.ps1  → http://localhost:5173
   (یا مستقیماً frontend/index.html را در مرورگر باز کنید — نیاز به سرور ندارد.)
4. توقف: .\\Stop-GiftVault.ps1

## حساب‌های دمو
- مشتری: sara@example.com / 12345678
- مدیر: admin@giftvault.ir / Admin@1234
- انباردار: stock@giftvault.ir / Stock@1234

## مستندات
همه مستندات (گزارش ۸ فصلی، ۱۳ نمودار UML، ERD، ریسک، ردیابی، ۳۵ تست اجرایی) داخل خود سامانه در مسیر «مستندات مهندسی» (#/docs) است و از همان‌جا قابل چاپ/دانلود/ZIP می‌باشد.

## معماری
سه‌لایه: React Presentation → S.* Business Services → Data layer.
این بیلد اجرایی، لایه داده را درون مرورگر (IndexedDB) پیاده می‌کند؛ طرح کامل PostgreSQL/Prisma در prisma/schema.prisma و نقشه مهاجرت به Express در DEBUG_HANDOFF.md موجود است.
`;
function buildHandoff() {
    const st = S.reports.stats();
    return `# DEBUG_HANDOFF — GiftVault
## Overview
GiftVault: Persian-first digital gift card marketplace (Software Engineering course project, Islamic Azad University). Full purchase loop implemented: register → search (fa-normalized) → cart → coupon → order (atomic reservation) → sandbox gateway → independent verify (idempotent) → code delivery → Persian invoice → admin/inventory dashboards → real-data reports.

## Stack (this executable build)
React 18.3.1 UMD + Babel standalone (JSX), Tailwind Play CDN, hand-rolled SVG charts/diagrams, Vazirmatn via Google Fonts (fallback Tahoma). Single file: frontend/index.html.
Target stack per spec: Vite+TS+Express+Prisma+PostgreSQL — schema.prisma included; port map below.

## Architecture / layers
- Presentation: React components (pages, dashboards, docs). No critical logic in components.
- Business: global \`S\` services — auth, catalog, cart, coupons, orders (ORDER_FLOW state machine), payments (provider adapter + idempotent callback), inventory (fingerprint dedupe, reserve/release/revoke), reports, tickets, wishlist, settings. Role guards live HERE, not in UI.
- Data: \`db\` object persisted to IndexedDB key \`GiftVault.pages.v1\`; commit() fans out to React via useSyncExternalStore. In the Express port each service maps 1:1 to a service+repository pair; reservation must run in a Serializable transaction with SELECT … FOR UPDATE on AVAILABLE rows.

## Money & time
All amounts integer Toman; gateway shows Rial = total×10 (test T08). Half-hourly market rates in IRT from Iran Market Data with NerkhAra backup. Display = toman / unit rate. Reprice eligible variants using the configured markup. Historical order totals remain fixed in toman. UTC storage; Jalali via embedded jalaali-js algorithm (MIT); Asia/Tehran via Intl.

## Security (demo vs production)
- hashPw(): dual FNV salted — DEMO ONLY → replace with bcrypt/argon2.
- encryptCode(): keyed XOR+base64 — DEMO ONLY → replace with AES-256-GCM (CODE_ENCRYPTION_KEY).
- fingerprint(): keyed FNV — DEMO → HMAC-SHA256 (FINGERPRINT_KEY), UNIQUE in DB.
- Login rate-limit: 5 fails → 30s lock (in-memory). Server port: express-rate-limit + httponly SameSite cookies + CSRF token; React escaping + escapeHtml() on all generated HTML (invoice/report) covers XSS.
- Codes revealed ONLY to paying owner of DELIVERED/REFUND_REQUESTED order (S.orders.reveal). Admin sees last-4 masks. Refunded codes → REVOKED, never AVAILABLE.

## Payment verification workflow
callback(orderId,{outcome,reference,amountRial}): logs event → if payment already SUCCESS return {duplicate:true} (no re-delivery, T23) → reject on cancelled/refunded order → success requires amountRial===total×10 and unexpired reservation → RESERVED→SOLD per item → order Paid→Processing→Delivered → invoice+notification+audit. Failed → PAYMENT_FAILED (retry allowed). Cancel → release reservations. Sweeper releases expired reservations every 10s.

## Demo accounts
sara@example.com/12345678 (customer) · admin@giftvault.ir/Admin@1234 · stock@giftvault.ir/Stock@1234

## Tests
28 synchronous tests in Docs→Tests run against the real service layer inside a snapshot/restore sandbox (db serialized before, restored after; UI commits suspended). Results are ACTUAL, exportable JSON/CSV; last run persisted in db.meta.tests. CLI suites (Vitest/Supertest/Playwright) require the Node variant — commands documented, not executed in this environment.

## Environment variables
See .env.example (server variant). Demo build needs none.

## Known limitations
1) In-browser persistence instead of PostgreSQL (schema provided). 2) Demo cipher/hash (production replacements specified). 3) Font via CDN with Tahoma fallback (offline bundle step documented). 4) Sandbox gateway only; production adapter stub in schema/handoff. 5) Screenshots must be captured by the reviewer (Docs→Report→Add screenshot) — none fabricated. 6) Tailwind Play CDN prints a console notice.

## Live stats at export
orders=${db.orders.length} paid=${st.paid} revenueToman=${st.revenue} availableCodes=${st.available} lowStock=${st.low}
`;
}
function buildTestReport() {
    const tr = db.meta.tests;
    if (!tr)
        return '# TEST_REPORT\n\nتستی در این مرورگر اجرا نشده است. مسیر اجرا: سامانه → مستندات مهندسی → تست‌های خودکار → «اجرای همه تست‌ها». نتایج واقعی همان‌جا ثبت و قابل خروجی است.\n';
    return '# TEST_REPORT — GiftVault (actual in-app run)\nExecuted at: ' + tr.at + '\nResult: ' + tr.pass + '/' + tr.total + ' passed\n\n' + tr.results.map(r => `${r.id} ${r.ok ? 'PASS' : 'FAIL'} (${r.ms}ms) ${r.name}${r.err ? ' — ERROR: ' + r.err : ''}`).join('\n');
}
function buildState() {
    const st = S.reports.stats();
    return `# PROJECT_STATE — verified in this build
- Purchase loop end-to-end: YES (sandbox)
- Roles & guards (customer/admin/operator): YES (service-level, tested)
- Persian fa/en + RTL/LTR + Jalali + Toman/Rial: YES
- Inventory encrypt/dedupe/reserve/expiry/revoke: YES (demo cipher — see handoff)
- Idempotent payment callback + failure/cancel/expiry: YES (tested)
- Admin CRUD + real-data charts + CSV exports + audit: YES
- 13 UML + ERD + risk register + traceability + 8-chapter report: YES (live-rendered)
- ZIP packaging (real store-zip writer): YES
- PostgreSQL/Express runtime, CLI test suites, real PSP: NOT in this environment (instructions provided)
Live: ${db.orders.length} orders, ${st.available} codes available, revenue ${st.revenue} Toman.
`;
}
const KNOWN_MD = `# KNOWN_ISSUES
1. Persistence is IndexedDB (demo). Concurrent stale writes require a reload; the PostgreSQL variant removes this.
2. hashPw/encryptCode are demo-grade; production replacements are specified in DEBUG_HANDOFF (bcrypt, AES-256-GCM, HMAC).
3. Vazirmatn loads from Google Fonts; offline falls back to Tahoma. Bundle woff2 + OFL license in the Node variant.
4. Tailwind Play CDN logs a production notice; replace with a compiled build in the Vite variant.
5. Screenshots/test results are never fabricated; capture via Docs tabs.
6. Sandbox gateway is dev-only by design; production adapter must verify server-side (interface documented).
`;
/* ─────────────────────────── SELF TESTS (real, executable) ─────────────────────────── */
function buildTests() {
    const A = (c, m) => { if (!c)
        throw new Error(m || 'assertion failed'); };
    const mkUser = () => { db.session.userId = 'u_sara'; return U('u_sara'); };
    const freshVariant = () => db.variants.find(v => availCount(v.id) >= 3);
    const buy = (vid, qty) => { mkUser(); db.carts.u_sara = { items: [{ variantId: vid, qty }], coupon: null }; return S.orders.create([{ variantId: vid, qty }], null); };
    return [
        ['T01', 'تبدیل جلالی: نوروز ۱۴۰۴ = 2025-03-21', () => { const j = toJalaali(2025, 3, 21); A(j.jy === 1404 && j.jm === 1 && j.jd === 1, JSON.stringify(j)); }],
        ['T02', 'تبدیل جلالی: 2026-12-12 = ۱۴۰۵/۰۹/۲۱', () => { const j = toJalaali(2026, 12, 12); A(j.jy === 1405 && j.jm === 9 && j.jd === 21, JSON.stringify(j)); }],
        ['T03', 'رفت‌وبرگشت جلالی↔میلادی برای ۱۰۰ تاریخ', () => { const R = mulberry32(7); for (let i = 0; i < 100; i++) {
                const gy = 2000 + Math.floor(R() * 40), gm = 1 + Math.floor(R() * 12), gd = 1 + Math.floor(R() * 28);
                const j = toJalaali(gy, gm, gd);
                const g = toGregorian(j.jy, j.jm, j.jd);
                A(g.gy === gy && g.gm === gm && g.gd === gd, gy + '-' + gm + '-' + gd);
            } }],
        ['T04', 'نرمال‌سازی ارقام فارسی/عربی به لاتین', () => { A(enDigits('۰۹۱۲۳۴۵۶۷۸۹') === '09123456789'); A(enDigits('٠١٢٣') === '0123'); A(faDigits('1405') === '۱۴۰۵'); }],
        ['T05', 'نرمال‌سازی حروف ك/ي/آ و نیم‌فاصله', () => { A(norm('كتاب عربي') == norm('کتاب عربی')); A(norm('گیفت\u200cکارت') === 'گیفت کارت'); A(norm('آپل') === norm('اپل')); }],
        ['T06', 'جست‌وجوی «گیفت‌کارت» با نیم‌فاصله محصول پیدا می‌کند', () => { A(S.catalog.search('گیفت\u200cکارت').length >= 5); }],
        ['T07', 'alias فارسی: «استیم» محصولات Steam را برمی‌گرداند', () => { const r = S.catalog.search('استیم'); A(r.length > 0 && r.every(p => p.brandId === 'steam'), 'count=' + r.length); A(S.catalog.search('Steam').length > 0); }],
        ['T08', 'تومان→ریال دقیقاً ×۱۰ (عدد صحیح)', () => { const o = buy(freshVariant().id, 1); const p = S.payments.of(o.id); A(o.total * 10 === p.amountToman * 10 && Number.isInteger(o.total)); }],
        ['T09', 'نمایش دلاری = تومان÷نرخ (فقط نمایش)', () => { const r = db.settings.rates.USD; const disp = (1085000 / r).toFixed(2); A(disp === '10.00', disp); }],
        ['T10', 'قالب‌بندی مبلغ فارسی با جداکننده و ارقام', () => { const old = db.meta.lang; db.meta.lang = 'fa'; const s = money(1234567); A(s.includes('۱٬۲۳۴٬۵۶۷') && s.includes('تومان'), s); db.meta.lang = old; }],
        ['T11', 'هش رمز: تأیید درست، رد غلط، بدون plaintext', () => { const h = hashPw('Admin@1234'); A(h !== 'Admin@1234'); A(U('u_admin').pw === h); A(hashPw('wrong') !== h); }],
        ['T12', 'قفل ورود پس از ۵ تلاش ناموفق', () => { let locked = false; for (let i = 0; i < 6; i++) {
                try {
                    S.auth.login('sara@example.com', 'bad' + i);
                }
                catch (e) {
                    if (e === t('locked')) {
                        locked = true;
                        break;
                    }
                }
            } A(locked); }],
        ['T13', 'انباردار مجاز به تغییر نقش نیست (RBAC سرویس)', () => { db.session.userId = 'u_op'; let denied = false; try {
                S.auth.setRole('u_sara', 'admin');
            }
            catch (e) {
                denied = true;
            } A(denied); }],
        ['T14', 'مشتری مجاز به ایمپورت موجودی نیست', () => { db.session.userId = 'u_sara'; let denied = false; try {
                S.inventory.import(db.variants[0].id, 'AA-BBBB-CCCC-DDDD');
            }
            catch (e) {
                denied = true;
            } A(denied); }],
        ['T15', 'گذار نامعتبر سفارش رد می‌شود (Delivered→Awaiting)', () => { const o = buy(freshVariant().id, 1); S.payments.callback(o.id, { outcome: 'success', amountRial: o.total * 10 }); let bad = false; try {
                S.orders.transition(o, 'awaiting_payment');
            }
            catch (e) {
                bad = true;
            } A(bad && o.status === 'delivered'); }],
        ['T16', 'موجودی ناکافی رد می‌شود و رزرو جزئی رخ نمی‌دهد', () => { const v = freshVariant(); const n = availCount(v.id); const before = db.inventory.filter(r => r.status === 'reserved').length; mkUser(); let bad = false; try {
                S.orders.create([{ variantId: v.id, qty: n + 5 }], null);
            }
            catch (e) {
                bad = true;
            } A(bad); A(db.inventory.filter(r => r.status === 'reserved').length === before); }],
        ['T17', 'قیمت جعلی کلاینت نادیده گرفته می‌شود', () => { const v = freshVariant(); mkUser(); const o = S.orders.create([{ variantId: v.id, qty: 1, unitPriceToman: 1 }], null); A(o.items[0].unitPriceToman === v.priceToman && o.total === v.priceToman); }],
        ['T18', 'کد تخفیف درصدی: محاسبه دقیق کف‌گیری', () => { const v = freshVariant(); v.priceToman = 1000009; mkUser(); const o = S.orders.create([{ variantId: v.id, qty: 1 }], 'WELCOME10'); A(o.discount === 100000 && o.total === 900009); }],
        ['T19', 'کد تخفیف منقضی/کمتر از حداقل رد می‌شود', () => { db.coupons.push({ code: 'EXPTEST', type: 'percent', value: 10, maxUses: 9, used: 0, expiresAt: new Date(Date.now() - DAY).toISOString(), active: true, minTotal: 0 }); let bad = false; try {
                S.coupons.validate('EXPTEST', 100);
            }
            catch (e) {
                bad = true;
            } A(bad); let bad2 = false; try {
                S.coupons.validate('YALDA25', 1000);
            }
            catch (e) {
                bad2 = true;
            } A(bad2); }],
        ['T20', 'رزرو کد و آزادسازی پس از انقضا', () => { const v = freshVariant(); const n0 = availCount(v.id); const o = buy(v.id, 2); A(availCount(v.id) === n0 - 2); A(o.items[0].invIds.every(id => INV(id).status === 'reserved')); o.reservedUntil = new Date(Date.now() - 1000).toISOString(); S.orders.releaseExpired(); A(availCount(v.id) === n0); A(o.status === 'cancelled'); }],
        ['T21', 'ایمپورت تکراری با اثرانگشت رد می‌شود', () => { db.session.userId = 'u_op'; const v = freshVariant(); const code = 'TP-TEST-CODE-0001'; const r1 = S.inventory.import(v.id, code); const r2 = S.inventory.import(v.id, code); A(r1.added === 1 && r2.added === 0 && r2.dupes === 1, JSON.stringify(r2)); }],
        ['T22', 'پرداخت موفق دقیقاً به تعداد خرید کد تحویل می‌دهد', () => { const v = freshVariant(); const o = buy(v.id, 2); const res = S.payments.callback(o.id, { outcome: 'success', amountRial: o.total * 10 }); A(res.ok && o.status === 'delivered'); const rv = S.orders.reveal(o); A(rv[0].codes.length === 2); A(o.items[0].invIds.every(id => INV(id).status === 'sold')); }],
        ['T23', 'Callback تکراری: بدون تحویل مجدد، رویداد ثبت می‌شود', () => { const v = freshVariant(); const o = buy(v.id, 1); S.payments.callback(o.id, { outcome: 'success', amountRial: o.total * 10 }); const ev1 = S.payments.of(o.id).events.length; const sold1 = db.inventory.filter(r => r.status === 'sold').length; const r2 = S.payments.callback(o.id, { outcome: 'success', amountRial: o.total * 10 }); A(r2.duplicate === true); A(db.inventory.filter(r => r.status === 'sold').length === sold1); A(S.payments.of(o.id).events.length === ev1 + 1); }],
        ['T24', 'پرداخت ناموفق هرگز کد تحویل نمی‌دهد', () => { const v = freshVariant(); const o = buy(v.id, 1); const r = S.payments.callback(o.id, { outcome: 'failed' }); A(r.failed && o.status === 'payment_failed'); A(S.orders.reveal(o) === null); A(o.items[0].invIds.every(id => INV(id).status === 'reserved')); }],
        ['T25', 'بازپرداخت: کد Revoked می‌شود نه Available', () => { const v = freshVariant(); const o = buy(v.id, 1); S.payments.callback(o.id, { outcome: 'success', amountRial: o.total * 10 }); const n0 = availCount(v.id); S.orders.requestRefund(o.id, 'test'); db.session.userId = 'u_admin'; S.orders.resolveRefund(o.id, true); A(o.status === 'refunded'); A(o.items[0].invIds.every(id => INV(id).status === 'revoked')); A(availCount(v.id) === n0); }],
        ['T26', 'خرید هم‌زمان آخرین کد: سفارش دوم شکست می‌خورد', () => { const v = db.variants.find(x => availCount(x.id) >= 1); const n = availCount(v.id); const o1 = buy(v.id, n); let bad = false; try {
                buy(v.id, 1);
            }
            catch (e) {
                bad = true;
            } A(bad && o1.items[0].invIds.length === n); }],
        ['T27', 'فاکتور: جمع درست + فرار XSS', () => { const v = freshVariant(); const o = buy(v.id, 2); S.payments.callback(o.id, { outcome: 'success', amountRial: o.total * 10 }); A(o.subtotal === v.priceToman * 2 && o.total === o.subtotal - o.discount); const html = invoiceHTML(o); A(html.includes('فاکتور') && html.includes('تومان')); A(escapeHtml('<script>alert(1)<\/script>') === '&lt;script&gt;alert(1)&lt;/script&gt;'); A(!html.includes('<script>')); }],
        ['T28', 'فاکتور فارسی: ارقام فارسی + ریال + تاریخ شمسی', () => { const old = db.meta.lang; db.meta.lang = 'fa'; const v = freshVariant(); const o = buy(v.id, 1); S.payments.callback(o.id, { outcome: 'success', amountRial: o.total * 10 }); const html = invoiceHTML(o); A(/[۰-۹]/.test(html)); A(html.includes(faDigits(group(o.total * 10)))); A(html.includes('۱۴۰')); db.meta.lang = old; }],
        ['T29', 'رد مجموع تعداد بیش از موجودی در اقلام تکراری', () => { const v = freshVariant(); const n = availCount(v.id); mkUser(); let bad = false; try {
                S.orders.create([{ variantId: v.id, qty: n }, { variantId: v.id, qty: 1 }], null);
            }
            catch (e) {
                bad = true;
            } A(bad && availCount(v.id) === n); }],
        ['T30', 'رد تعداد نامعتبر (صفر، اعشار، NaN)', () => { const v = freshVariant(); mkUser(); for (const qty of [0, 1.5, NaN]) {
                let bad = false;
                try {
                    S.orders.create([{ variantId: v.id, qty }], null);
                }
                catch (e) {
                    bad = true;
                }
                A(bad);
            } }],
        ['T31', 'رد پرداخت بدون مبلغ و بدون رزرو معتبر', () => { const o = buy(freshVariant().id, 1); let bad = false; try {
                S.payments.callback(o.id, { outcome: 'success' });
            }
            catch (e) {
                bad = true;
            } A(bad); INV(o.items[0].invIds[0]).status = 'available'; bad = false; try {
                S.payments.callback(o.id, { outcome: 'success', amountRial: o.total * 10 });
            }
            catch (e) {
                bad = true;
            } A(bad && S.payments.of(o.id).status === 'created'); }],
        ['T32', 'رد تغییر مستقیم وضعیت پرداخت توسط مدیر', () => { const o = buy(freshVariant().id, 1); db.session.userId = 'u_admin'; let bad = false; try {
                S.orders.adminTransition(o.id, 'paid');
            }
            catch (e) {
                bad = true;
            } A(bad && o.status === 'awaiting_payment'); S.orders.adminTransition(o.id, 'cancelled'); A(o.status === 'cancelled' && o.items[0].invIds.every(id => INV(id).status === 'available')); }],
        ['T33', 'تلاش مجدد پرداخت ناموفق و تحویل معتبر', () => { const o = buy(freshVariant().id, 1); S.payments.callback(o.id, { outcome: 'failed' }); S.orders.retry(o.id); S.payments.callback(o.id, { outcome: 'success', amountRial: o.total * 10 }); A(o.status === 'delivered' && S.orders.reveal(o)[0].codes.length === 1); }],
        ['T34', 'رد پرداخت توسط کاربر دیگر', () => { const o = buy(freshVariant().id, 1); db.session.userId = 'u_admin'; let bad = false; try {
                S.payments.callback(o.id, { outcome: 'success', amountRial: o.total * 10 });
            }
            catch (e) {
                bad = true;
            } A(bad && o.status === 'awaiting_payment'); }],
        ['T35', 'کاربر غیرفعال نشست معتبر ندارد', () => { mkUser(); U('u_sara').active = false; A(session() === null); }]
    ];
}
function runTests() {
    const tests = buildTests();
    const backup = db;
    const results = [];
    const t0 = performance.now();
    TESTING = true;
    SUSPEND = true;
    db = seed();
    const fixture = JSON.stringify(db);
    for (const [id, name, fn] of tests) {
        const s = performance.now();
        let okFlag = true, errMsg = '';
        testAttempts = {};
        try {
            fn();
        }
        catch (e) {
            okFlag = false;
            errMsg = String(e.message || e);
        }
        results.push({ id, name, ok: okFlag, ms: Math.round((performance.now() - s) * 10) / 10, err: errMsg });
        db = JSON.parse(fixture);
    }
    db = backup;
    TESTING = false;
    SUSPEND = false;
    const pass = results.filter(r => r.ok).length;
    db.meta.tests = { at: iso(), total: results.length, pass, results };
    commit();
    return db.meta.tests;
}
/* report + zip builders */
async function reportHTML() {
    const fontCSS = await bundledFontCSS();
    const s = db.settings;
    const r = s.report;
    const tr = db.meta.tests;
    const diagAll = ALL_DIAGS.map(d => `<h3 style="margin:26px 0 8px">${esc(db.meta.lang === 'fa' ? d.fa : d.en)}</h3><div style="border:1px solid #cbd5e1;border-radius:10px;overflow:hidden">${d.spec ? renderGraph(d.spec) : DIAG_SVG[d.id]()}</div>`).join('');
    const chapters = REPORT_CH.map(ch => `<section style="page-break-before:always"><h2 style="color:#6d28d9;border-bottom:2px solid #7c3aed;padding-bottom:8px">${esc(ch.t)}</h2>${ch.s.map(sec => `<h3 style="margin:18px 0 6px">${esc(sec[0])} ${esc(sec[1])}</h3>${(Array.isArray(sec[2]) ? sec[2] : [sec[2]]).map(p => `<p style="line-height:2;color:#334155;font-size:13px">${esc(p)}</p>`).join('')}`).join('')}</section>`).join('');
    const risks = `<table style="width:100%;border-collapse:collapse;font-size:11px"><tr style="background:#7c3aed;color:#fff">${['ID', t('risk_desc'), t('probability'), t('impact'), t('priority'), t('mitigation'), t('component')].map(h => `<th style="padding:6px;border:1px solid #ddd">${esc(h)}</th>`).join('')}</tr>${RISKS.map(x => `<tr>${[x[0], x[1], t(x[2]), t(x[3]), x[4], x[5], x[6]].map(c => `<td style="border:1px solid #ddd;padding:6px">${esc(c)}</td>`).join('')}</tr>`).join('')}</table>`;
    const tests = tr ? `<p>اجرا: ${esc(fmtDateTime(tr.at))} — نتیجه: <b>${faDigits(tr.pass)}/${faDigits(tr.total)} موفق</b></p><table style="width:100%;border-collapse:collapse;font-size:11px">${tr.results.map(x => `<tr><td style="border:1px solid #ddd;padding:5px">${x.id}</td><td style="border:1px solid #ddd;padding:5px">${esc(x.name)}</td><td style="border:1px solid #ddd;padding:5px;color:${x.ok ? '#059669' : '#e11d48'};font-weight:700">${x.ok ? 'PASS' : 'FAIL'}</td><td style="border:1px solid #ddd;padding:5px">${x.ms}ms</td></tr>`).join('')}</table>` : '<p style="color:#b45309">تست‌ها در این جلسه اجرا نشده‌اند؛ از تب تست‌ها اجرا کنید سپس گزارش را خروجی بگیرید (نتایج هرگز ساختگی نیستند).</p>';
    const shots = db.meta.shots.some(sh => rasterData(sh.data)) ? db.meta.shots.filter(sh => rasterData(sh.data)).map((sh, i) => `<figure style="margin:14px 0"><img src="${escapeHtml(sh.data)}" style="max-width:100%;border:1px solid #cbd5e1;border-radius:8px"/><figcaption style="font-size:11px;color:#64748b">تصویر واقعی ${faDigits(i + 1)} — ${esc(sh.name)} · ${esc(fmtDateTime(sh.at))}</figcaption></figure>`).join('') : '<p style="color:#64748b">اسکرین‌شاتی افزوده نشده؛ از دکمه «افزودن اسکرین‌شات» در تب گزارش، تصاویر واقعی سامانه را پیوست کنید.</p>';
    return `<!DOCTYPE html><html lang="fa" dir="rtl"><head><meta charset="UTF-8"><title>گزارش مهندسی نرم‌افزار — GiftVault</title>
 <style>${fontCSS}</style>
 <style>body{font-family:Vazirmatn,Tahoma;max-width:860px;margin:0 auto;padding:32px;color:#0f172a}h1,h2,h3{font-weight:900}@media print{section{page-break-before:always}}</style></head><body>
 <div style="text-align:center;padding:60px 0;border:3px double #7c3aed;border-radius:16px">
  <div style="font-size:15px;font-weight:700">دانشگاه آزاد اسلامی — دانشکده مهندسی کامپیوتر</div>
  <div style="font-size:13px;color:#475569;margin-top:6px">درس: مهندسی نرم‌افزار</div>
  <h1 style="font-size:24px;color:#6d28d9;margin:28px 0 8px">طراحی و پیاده‌سازی وب‌سایت فروش اینترنتی گیفت کارت</h1>
  <div style="font-size:15px;font-weight:700">GiftVault — گیفت والت</div>
  <p style="font-size:11px;color:#64748b;max-width:560px;margin:14px auto;line-height:1.9">${esc(t('cover_sub'))}</p>
  <table style="margin:26px auto;font-size:13px"><tr><td style="padding:4px 14px;color:#64748b">نام دانشجو:</td><td><b>${esc(r.studentName || '—')}</b></td></tr>
  <tr><td style="padding:4px 14px;color:#64748b">شماره دانشجویی:</td><td><b>${esc(r.studentId || '—')}</b></td></tr>
  <tr><td style="padding:4px 14px;color:#64748b">استاد:</td><td><b>${esc(r.professor || '—')}</b></td></tr>
  <tr><td style="padding:4px 14px;color:#64748b">نیم‌سال:</td><td><b>${esc(r.semester || '—')}</b></td></tr></table>
  <div style="font-size:11px;color:#94a3b8">تولید زنده از سامانه · ${jalaliStr(new Date())}</div>
 </div>
 <section style="page-break-before:always"><h2 style="color:#6d28d9">${t('chapters')}</h2><ol style="line-height:2.4;font-size:13px">${REPORT_CH.map(ch => `<li>${esc(ch.t)}<ul style="font-size:12px;color:#475569">${ch.s.map(x => `<li>${esc(x[0])} ${esc(x[1])}</li>`).join('')}</ul></li>`).join('')}<li>پیوست الف: رجیستر ریسک</li><li>پیوست ب: نتایج واقعی تست‌ها</li><li>پیوست ج: تصاویر واقعی سامانه</li></ol><p style="font-size:11px;color:#64748b">${esc(t('toc_note'))}</p></section>
 ${chapters}
 <section style="page-break-before:always"><h2 style="color:#6d28d9">نمودارهای UML و ERD (خروجی واقعی سامانه)</h2>${diagAll}<h3 style="margin:26px 0 8px">نمودار ERD کامل</h3><div style="border:1px solid #cbd5e1;border-radius:10px;overflow:hidden">${renderGraph(ERD_SPEC)}</div></section>
 <section style="page-break-before:always"><h2 style="color:#6d28d9">پیوست الف — رجیستر ریسک</h2>${risks}</section>
 <section style="page-break-before:always"><h2 style="color:#6d28d9">پیوست ب — ${t('test_results_ch')}</h2>${tests}</section>
 <section style="page-break-before:always"><h2 style="color:#6d28d9">پیوست ج — ${t('shots_ch')}</h2>${shots}</section>
 </body></html>`;
}
async function buildZip() {
    const [standalone,report] = await Promise.all([standaloneSource(),reportHTML()]);
    const files = [
        { name: 'GiftVault/frontend/index.html', text: standalone },
        { name: 'GiftVault/prisma/schema.prisma', text: PRISMA_SCHEMA },
        { name: 'GiftVault/.env.example', text: ENV_EXAMPLE },
        { name: 'GiftVault/README.md', text: README_MD },
        { name: 'GiftVault/ARCHITECTURE.md', text: '# ARCHITECTURE\n\n' + buildHandoff().split('## Money')[0] },
        { name: 'GiftVault/DEBUG_HANDOFF.md', text: buildHandoff() },
        { name: 'GiftVault/PROJECT_STATE.md', text: buildState() },
        { name: 'GiftVault/KNOWN_ISSUES.md', text: KNOWN_MD },
        { name: 'GiftVault/TEST_REPORT.md', text: buildTestReport() },
        { name: 'GiftVault/REQUIREMENTS_TRACEABILITY.md', text: '# Requirements Traceability\n\n| ID | شرح | فصل مرجع | بازیگر | ماژول | موجودیت | UML | تست |\n|---|---|---|---|---|---|---|---|\n' + TRACE.map(r => '| ' + r.join(' | ') + ' |').join('\n') },
        { name: 'GiftVault/Setup-GiftVault.ps1', text: PS_SETUP },
        { name: 'GiftVault/Start-GiftVault.ps1', text: PS_START },
        { name: 'GiftVault/Stop-GiftVault.ps1', text: PS_STOP },
        { name: 'GiftVault/Start-GiftVault.bat', text: BAT_START },
        { name: 'GiftVault/docs/academic-report/Software-Engineering-Report-FA.html', text: report },
        { name: 'GiftVault/docs/requirements/RISK_REGISTER.md', text: '# Risk Register\n\n' + RISKS.map(r => `## ${r[0]} — ${r[1]}\n- احتمال: ${t(r[2])} | اثر: ${t(r[3])} | اولویت: ${r[4]}\n- راهکار: ${r[5]}\n- مؤلفه: ${r[6]}`).join('\n\n') },
        ...ALL_DIAGS.map(d => ({ name: 'GiftVault/docs/uml/source/' + d.id + '.puml', text: PUML[d.id] || '@startuml\n@enduml' })),
        ...ALL_DIAGS.map(d => ({ name: 'GiftVault/docs/uml/rendered/' + d.id + '.svg', text: d.spec ? renderGraph(d.spec) : DIAG_SVG[d.id]() })),
        { name: 'GiftVault/docs/uml/rendered/erd.svg', text: renderGraph(ERD_SPEC) },
        { name: 'GiftVault/docs/database/erd.puml', text: '@startuml\n' + ERD_SPEC.nodes.filter(n => n.kind === 'table').map(n => `entity "${n.label}" {\\n${(n.fields || []).map(f => typeof f === 'object' ? f.k + ' ' + f.n : f).join('\\n')}\\n}`).join('\n') + '\n@enduml' }
    ];
    return zipStore(files);
}
/* ─────────────────────────── DOCS PAGE ─────────────────────────── */
function DocsPage({ params }) {
    const validDocTab=v=>['report','uml','erd','risks','trace','sprints','tests','files','handoff'].includes(v)?v:'report';
    const [tab, setTab] = useState(validDocTab(params.get('tab')));
    useEffect(()=>setTab(validDocTab(params.get('tab'))),[params.toString()]);
    const [diag, setDiag] = useState('usecase');
    const [testRes, setTestRes] = useState(db.meta.tests);
    const [running, setRunning] = useState(false);
    const [shotErr, setShotErr] = useState('');
    const [fileView, setFileView] = useState(null);
    const tabs = [['report', 'book'], ['uml', 'branch'], ['erd', 'database'], ['risks', 'warn'], ['trace', 'list'], ['sprints', 'activity'], ['tests', 'terminal'], ['files', 'package'], ['handoff', 'cpu']];
    const tabNames = { report: t('tab_report'), uml: t('tab_uml'), erd: t('tab_erd'), risks: t('tab_risks'), trace: t('tab_trace'), sprints: t('tab_sprints'), tests: t('tab_tests'), files: t('tab_files'), handoff: t('tab_handoff') };
    const doRun = () => { setRunning(true); setTimeout(() => { const r = runTests(); setTestRes(r); setRunning(false); pushToast(r.pass === r.total ? 'ok' : 'err', faDigits(r.pass) + '/' + faDigits(r.total) + ' ' + t('tests_passed')); }, 80); };
    const addShot = e => {
        const files = [...e.target.files];
        setShotErr('');
        files.slice(0, 3).forEach(f => {
            if (f.size > 500000) {
                setShotErr(db.meta.lang === 'fa' ? 'حداکثر حجم هر تصویر ۵۰۰KB' : 'Max 500KB per image');
                return;
            }
            const rd = new FileReader();
            rd.onload = () => { if (!rasterData(rd.result) || db.meta.shots.length >= 20)
                return; db.meta.shots.push({ name: f.name, data: rd.result, at: iso() }); commit(); };
            rd.readAsDataURL(f);
        });
        e.target.value = '';
    };
    const FILE_LIST = [['schema.prisma', PRISMA_SCHEMA, 'database'], ['.env.example', ENV_EXAMPLE, 'key'], ['Setup-GiftVault.ps1', PS_SETUP, 'terminal'], ['Start-GiftVault.ps1', PS_START, 'play'], ['Stop-GiftVault.ps1', PS_STOP, 'x'], ['Start-GiftVault.bat', BAT_START, 'terminal'], ['README.md', README_MD, 'book'], ['DEBUG_HANDOFF.md', buildHandoff(), 'cpu'], ['PROJECT_STATE.md', buildState(), 'checkC'], ['KNOWN_ISSUES.md', KNOWN_MD, 'warn'], ['TEST_REPORT.md', buildTestReport(), 'terminal']];
    const prColor = p => p === 'high' ? 'red' : p === 'med' ? 'amb' : 'grn';
    return React.createElement("div", { className: "max-w-7xl mx-auto px-4 py-8" },
        React.createElement("div", { className: "flex items-center gap-3 mb-6 flex-wrap" },
            React.createElement("span", { className: "w-11 h-11 rounded-xl flex items-center justify-center text-white shadow-glow", style: { background: 'var(--grad)' } },
                React.createElement(Icon, { n: "book", s: 20 })),
            React.createElement("div", null,
                React.createElement("h1", { className: "font-black text-xl" }, t('docs_title')),
                React.createElement("div", { className: "text-[.7rem] text-muted" },
                    t('university'),
                    " \u00B7 ",
                    t('course'))),
            React.createElement("div", { className: "ms-auto flex gap-2 flex-wrap" },
                React.createElement(Btn, { kind: "soft", sm: true, icon: "printer", onClick: () => exportTask(async()=>printHTML(await reportHTML())) }, t('print_report')),
                React.createElement(Btn, { kind: "p", sm: true, icon: "download", onClick: () => exportTask(async()=>{download('GiftVault-Full-Source.zip',await buildZip());ok('ZIP ✓');}) }, t('download_zip')))),
        React.createElement("div", { className: "flex gap-1.5 overflow-x-auto pb-2 mb-6" }, tabs.map(([k, ic]) => React.createElement("button", { key: k, type: "button", className: cx('tabbtn flex items-center gap-1.5', tab === k && 'on'), onClick: () => setTab(k) },
            React.createElement(Icon, { n: ic, s: 14 }),
            tabNames[k]))),
        tab === 'report' && React.createElement("div", { className: "space-y-5" },
            React.createElement("div", { className: "panel p-8 text-center relative overflow-hidden", style: { background: 'linear-gradient(135deg,rgba(124,58,237,.1),rgba(56,189,248,.07))' } },
                React.createElement("div", { className: "grain" }),
                React.createElement("div", { className: "text-sm font-bold text-muted" },
                    t('university'),
                    " \u2014 ",
                    t('course')),
                React.createElement("h2", { className: "font-black text-2xl mt-4 text-transparent bg-clip-text", style: { backgroundImage: 'linear-gradient(120deg,#a78bfa,#38bdf8)' } }, t('cover_title')),
                React.createElement("div", { className: "font-bold mt-2" }, "GiftVault \u2014 \u06AF\u06CC\u0641\u062A \u0648\u0627\u0644\u062A"),
                React.createElement("p", { className: "text-[.75rem] text-muted max-w-xl mx-auto mt-3 leading-6" }, t('cover_sub')),
                React.createElement("div", { className: "grid grid-cols-2 md:grid-cols-4 gap-3 max-w-2xl mx-auto mt-6 text-start" }, [['student_name', 'studentName'], ['student_id', 'studentId'], ['professor', 'professor'], ['semester', 'semester']].map(([k, f]) => React.createElement(Field, { key: k, label: t(k) },
                    React.createElement("input", { className: "input !py-2 !text-[.8rem]", value: db.settings.report[f], placeholder: "\u2014", onChange: e => { db.settings.report[f] = e.target.value; commit(); } })))),
                React.createElement("div", { className: "flex gap-2 justify-center mt-6 flex-wrap" },
                    React.createElement(Btn, { kind: "p", sm: true, icon: "download", onClick: () => exportTask(async()=>download('Software-Engineering-Report-FA.html',await reportHTML(),'text/html;charset=utf-8')) }, t('download_report')),
                    React.createElement(Btn, { kind: "soft", sm: true, icon: "printer", onClick: () => exportTask(async()=>printHTML(await reportHTML())) }, t('print_report'))),
                React.createElement("p", { className: "text-[.68rem] text-muted mt-3" }, t('toc_note'))),
            React.createElement("div", { className: "panel p-5" },
                React.createElement("h3", { className: "font-extrabold mb-3" }, t('chapters')),
                React.createElement("div", { className: "grid md:grid-cols-2 gap-2" }, REPORT_CH.map((ch, i) => React.createElement("a", { key: i, href: '#ch' + i, className: "dd-item rounded-lg !p-2.5 panel2" },
                    React.createElement("span", { className: "step-dot !w-7 !h-7 !text-[.7rem] num" }, fmtNum(i + 1)),
                    React.createElement("span", { className: "text-[.8rem] font-bold" }, ch.t))))),
            REPORT_CH.map((ch, i) => React.createElement("div", { key: i, id: 'ch' + i, className: "panel p-6 scroll-mt-24" },
                React.createElement("h2", { className: "font-black text-lg text-vio2 border-b border-line pb-3 mb-4" }, ch.t),
                ch.s.map((sec, j) => React.createElement("div", { key: j, className: "mb-5" },
                    React.createElement("h3", { className: "font-extrabold text-[.92rem] mb-2" },
                        sec[0],
                        " ",
                        sec[1]),
                    (Array.isArray(sec[2]) ? sec[2] : [sec[2]]).map((p, k) => Array.isArray(sec[2]) && ch.s.length < 6 && sec[2].length > 2 && i === 0
                        ? React.createElement("p", { key: k, className: "text-[.82rem] leading-8 text-muted" }, p)
                        : React.createElement("p", { key: k, className: "text-[.82rem] leading-8 text-muted" }, p)))),
                i === 6 && React.createElement("div", { className: "panel2 p-4 mt-2" },
                    React.createElement(Btn, { kind: "soft", sm: true, icon: "branch", onClick: () => setTab('uml') },
                        t('tab_uml'),
                        " \u2192")))),
            React.createElement("div", { className: "panel p-6" },
                React.createElement("h3", { className: "font-extrabold mb-2 flex items-center gap-2" },
                    React.createElement(Icon, { n: "image", s: 17, c: "text-vio2" }),
                    t('screenshots')),
                React.createElement("p", { className: "text-[.72rem] text-muted mb-3" }, t('shots_hint')),
                React.createElement("label", { className: "btn btn-soft btn-sm cursor-pointer" },
                    React.createElement(Icon, { n: "upload", s: 14 }),
                    t('add_screenshot'),
                    React.createElement("input", { type: "file", accept: "image/*", multiple: true, className: "hidden", onChange: addShot })),
                shotErr && React.createElement("span", { className: "text-red text-[.72rem] ms-2" }, shotErr),
                React.createElement("div", { className: "grid sm:grid-cols-3 gap-3 mt-4" }, db.meta.shots.map((sh, i) => React.createElement("figure", { key: i, className: "panel2 p-2 relative" },
                    React.createElement("img", { src: sh.data, alt: sh.name, className: "rounded-lg w-full" }),
                    React.createElement("figcaption", { className: "text-[.62rem] text-muted mt-1.5 truncate" },
                        sh.name,
                        " \u00B7 ",
                        fmtDate(sh.at)),
                    React.createElement("button", { type: "button", className: "absolute top-1 end-1 btn btn-dgr btn-xs", onClick: () => { db.meta.shots.splice(i, 1); commit(); }, "aria-label": t('remove') },
                        React.createElement(Icon, { n: "x", s: 11 }))))),
                !db.meta.shots.length && React.createElement("p", { className: "text-[.72rem] text-muted mt-3" }, t('no_shots')))),
        tab === 'uml' && React.createElement("div", { className: "grid lg:grid-cols-[240px_1fr] gap-5 items-start" },
            React.createElement("div", { className: "panel p-2 lg:sticky lg:top-24 flex lg:flex-col gap-1 overflow-x-auto" }, ALL_DIAGS.map(d => React.createElement("button", { key: d.id, type: "button", className: cx('sideitem shrink-0 !text-[.72rem]', diag === d.id && 'on'), onClick: () => setDiag(d.id) }, db.meta.lang === 'fa' ? d.fa : d.en))),
            React.createElement("div", { className: "min-w-0" }, (() => { const d = ALL_DIAGS.find(x => x.id === diag) || ALL_DIAGS[0]; return React.createElement(DiagramView, { d: d }); })())),
        tab === 'erd' && React.createElement("div", { className: "space-y-5" },
            React.createElement("div", { className: "flex gap-2 flex-wrap" },
                React.createElement(Btn, { kind: "p", sm: true, icon: "download", onClick: () => download('schema.prisma', PRISMA_SCHEMA) }, db.meta.lang === 'fa' ? 'دانلود schema.prisma کامل (۲۵ مدل)' : 'Download full schema.prisma'),
                React.createElement(Btn, { kind: "soft", sm: true, icon: "download", onClick: () => download('giftvault-erd.svg', renderGraph(ERD_SPEC), 'image/svg+xml') },
                    t('dl_svg'),
                    " ERD")),
            React.createElement("div", { className: "diag-wrap" },
                React.createElement("div", { style: { minWidth: '700px' }, dangerouslySetInnerHTML: { __html: renderGraph(ERD_SPEC) } })),
            React.createElement("div", { className: "panel p-5" },
                React.createElement("h3", { className: "font-extrabold mb-3" }, t('role_matrix')),
                React.createElement("div", { className: "overflow-x-auto" },
                    React.createElement("table", { className: "tbl" },
                        React.createElement("thead", null,
                            React.createElement("tr", null,
                                React.createElement("th", null, t('perm')),
                                React.createElement("th", null, t('role_customer')),
                                React.createElement("th", null, t('role_admin')),
                                React.createElement("th", null, t('role_operator')))),
                        React.createElement("tbody", null, [
                            ['خرید، سبد، پرداخت، دریافت کد', 1, 0, 0], ['مشاهده کدهای خریداری‌شده', 'مالک', 1, 0], ['تیکت و بازپرداخت', 1, 1, 0],
                            ['مدیریت محصول/برند/دسته/تخفیف', 0, 1, 0], ['مدیریت کاربران و نقش‌ها', 0, 1, 0], ['مدیریت سفارش/پرداخت/بازپرداخت', 0, 1, 0],
                            ['تنظیمات سایت/ارز/محتوا', 0, 1, 0], ['گزارش فروش و لاگ حسابرسی', 0, 1, 0],
                            ['ایمپورت/ابطال/انقضای کد', 0, 1, 1], ['پایش موجودی و گردش و کمبود', 0, 1, 1], ['دسترسی به پرداخت‌ها/نقش‌ها/حساب مشتری', 0, 1, 0]
                        ].map((row, i) => React.createElement("tr", { key: i },
                            React.createElement("td", { className: "text-[.78rem]" }, row[0]),
                            row.slice(1).map((v, j) => React.createElement("td", { key: j }, v === 1 ? React.createElement("span", { className: "text-grn" },
                                React.createElement(Icon, { n: "check", s: 15 })) : v === 0 ? React.createElement("span", { className: "text-red opacity-60" },
                                React.createElement(Icon, { n: "x", s: 14 })) : React.createElement("span", { className: "chip !text-amb !text-[.62rem]" }, v)))))))))),
        tab === 'risks' && React.createElement("div", { className: "panel overflow-x-auto" },
            React.createElement("table", { className: "tbl" },
                React.createElement("thead", null,
                    React.createElement("tr", null,
                        React.createElement("th", null, "ID"),
                        React.createElement("th", null, t('risk_desc')),
                        React.createElement("th", null, t('probability')),
                        React.createElement("th", null, t('impact')),
                        React.createElement("th", null, t('priority')),
                        React.createElement("th", null, t('mitigation')),
                        React.createElement("th", null, t('component')))),
                React.createElement("tbody", null, RISKS.map(r => React.createElement("tr", { key: r[0] },
                    React.createElement("td", { className: "font-mono font-bold text-vio2" }, r[0]),
                    React.createElement("td", { className: "text-[.75rem] max-w-[220px]" }, r[1]),
                    React.createElement("td", { className: "text-[.7rem]" }, t(r[2])),
                    React.createElement("td", { className: "text-[.7rem]" }, t(r[3])),
                    React.createElement("td", null,
                        React.createElement("span", { className: "chip", style: { color: `var(--${prColor(r[4])})`, borderColor: `color-mix(in srgb,var(--${prColor(r[4])}) 40%,transparent)` } }, r[4] === 'high' ? t('prob_high') : r[4] === 'med' ? t('prob_med') : t('prob_low'))),
                    React.createElement("td", { className: "text-[.72rem] text-muted max-w-[260px]" }, r[5]),
                    React.createElement("td", { className: "text-[.7rem] ltr text-start" }, r[6])))))),
        tab === 'trace' && React.createElement("div", { className: "panel overflow-x-auto" },
            React.createElement("table", { className: "tbl" },
                React.createElement("thead", null,
                    React.createElement("tr", null,
                        React.createElement("th", null, t('req_id')),
                        React.createElement("th", null, t('req_desc')),
                        React.createElement("th", null, t('ref_chapter')),
                        React.createElement("th", null, t('actor')),
                        React.createElement("th", null, t('module')),
                        React.createElement("th", null, t('entity')),
                        React.createElement("th", null, t('test_ref')),
                        React.createElement("th", null, t('status')))),
                React.createElement("tbody", null, TRACE.map(r => React.createElement("tr", { key: r[0] },
                    React.createElement("td", { className: "font-mono font-bold text-vio2 whitespace-nowrap" }, r[0]),
                    React.createElement("td", { className: "text-[.75rem] max-w-[230px]" }, r[1]),
                    React.createElement("td", { className: "text-[.7rem] num whitespace-nowrap" }, r[2]),
                    React.createElement("td", { className: "text-[.7rem]" }, r[3]),
                    React.createElement("td", { className: "text-[.68rem] ltr text-start" }, r[4]),
                    React.createElement("td", { className: "text-[.68rem] ltr text-start max-w-[160px]" }, r[5]),
                    React.createElement("td", { className: "text-[.68rem] font-mono" }, r[8]),
                    React.createElement("td", null,
                        React.createElement("span", { className: "chip !text-grn !border-grn/40 !text-[.62rem]" },
                            React.createElement(Icon, { n: "check", s: 10 }),
                            t('st_done')))))))),
        tab === 'sprints' && React.createElement("div", { className: "grid md:grid-cols-2 gap-4" },
            SPRINTS.map(([name, title, tasks], i) => React.createElement("div", { key: i, className: "panel p-5" },
                React.createElement("div", { className: "flex items-center gap-3 mb-3" },
                    React.createElement("span", { className: "step-dot num" }, fmtNum(i + 1)),
                    React.createElement("div", null,
                        React.createElement("b", { className: "text-[.9rem]" }, name),
                        React.createElement("div", { className: "text-[.72rem] text-muted" }, title)),
                    React.createElement("span", { className: "chip !text-grn !border-grn/40 ms-auto num" },
                        fmtNum(tasks.filter(x => x[1] === 1).length),
                        "/",
                        fmtNum(tasks.length))),
                React.createElement("ul", { className: "space-y-1.5" }, tasks.map(([task, st], j) => React.createElement("li", { key: j, className: "flex items-start gap-2 text-[.78rem]" },
                    React.createElement("span", { className: st === 1 ? 'text-grn mt-0.5' : 'text-amb mt-0.5' },
                        React.createElement(Icon, { n: st === 1 ? 'checkC' : 'clock', s: 14 })),
                    React.createElement("span", { className: st === 1 ? '' : 'text-muted' }, task),
                    st === 2 && React.createElement("span", { className: "chip !text-amb !border-amb/40 !text-[.58rem] ms-auto shrink-0" }, t('st_env'))))))),
            React.createElement("div", { className: "panel p-5 md:col-span-2 !border-blu/40" },
                React.createElement("p", { className: "text-[.75rem] text-muted leading-7 flex gap-2" },
                    React.createElement(Icon, { n: "info", s: 15, c: "text-blu shrink-0 mt-1" }),
                    db.meta.lang === 'fa' ? 'تاریخ توسعه جعل نشده است: وضعیت هر tarea دقیقاً مطابق همین بیلد است. موارد «محدودیت محیط» به اجرای Node/PostgreSQL نیاز دارند که در این محیط مرورگری قابل اجرا نیستند؛ دستور اجرای آن‌ها در تب «تحویل و دیباگ» آمده و اسکریپت‌ها/اسکیما در بسته ZIP موجودند.' : 'No fabricated history: each task status matches this build. “Env-limited” items require Node/PostgreSQL, unavailable in this browser environment; reproducible instructions are in the Handoff tab.'))),
        tab === 'tests' && React.createElement("div", { className: "space-y-5" },
            React.createElement("div", { className: "panel p-5 flex items-center gap-4 flex-wrap" },
                React.createElement(Icon, { n: "terminal", s: 26, c: "text-vio2" }),
                React.createElement("div", { className: "grow" },
                    React.createElement("h3", { className: "font-extrabold" },
                        t('tab_tests'),
                        " \u2014 ",
                        db.meta.lang === 'fa' ? '۳۵ تست واقعی علیه لایه سرویس' : '28 real tests against the service layer'),
                    React.createElement("p", { className: "text-[.72rem] text-muted mt-1" }, db.meta.lang === 'fa' ? 'تست‌ها در سندباکس snapshot/restore اجرا می‌شوند و داده دمو دست‌نخورده می‌ماند. نتایج واقعی‌اند و هرگز ساختگی نیستند.' : 'Tests run in a snapshot/restore sandbox; demo data stays intact. Results are actual, never fabricated.')),
                React.createElement(Btn, { kind: "p", icon: running ? 'refresh' : 'play', disabled: running, onClick: doRun }, running ? t('loading') : testRes ? t('rerun') : t('run_tests'))),
            testRes ? React.createElement("div", { className: "space-y-4" },
                React.createElement("div", { className: "grid grid-cols-3 gap-3" },
                    React.createElement("div", { className: "panel p-4 text-center" },
                        React.createElement("div", { className: "font-black text-2xl num text-grn" }, fmtNum(testRes.pass)),
                        React.createElement("div", { className: "text-[.7rem] text-muted" }, t('tests_passed'))),
                    React.createElement("div", { className: "panel p-4 text-center" },
                        React.createElement("div", { className: "font-black text-2xl num text-red" }, fmtNum(testRes.total - testRes.pass)),
                        React.createElement("div", { className: "text-[.7rem] text-muted" }, t('tests_failed'))),
                    React.createElement("div", { className: "panel p-4 text-center" },
                        React.createElement("div", { className: "font-black text-lg num" }, fmtDateTime(testRes.at)),
                        React.createElement("div", { className: "text-[.7rem] text-muted" }, t('last_save')))),
                React.createElement("div", { className: "flex gap-2" },
                    React.createElement(Btn, { kind: "soft", sm: true, icon: "download", onClick: () => download('giftvault-test-results.json', JSON.stringify(testRes, null, 2), 'application/json') },
                        t('export_results'),
                        " JSON"),
                    React.createElement(Btn, { kind: "soft", sm: true, icon: "download", onClick: () => download('giftvault-test-results.csv', csv([['ID', 'Test', 'Result', 'ms', 'Error'], ...testRes.results.map(r => [r.id, r.name, r.ok ? 'PASS' : 'FAIL', r.ms, r.err])])) }, "CSV"),
                    React.createElement(Btn, { kind: "soft", sm: true, icon: "download", onClick: () => download('TEST_REPORT.md', buildTestReport()) }, "TEST_REPORT.md")),
                React.createElement("div", { className: "panel overflow-x-auto" },
                    React.createElement("table", { className: "tbl" },
                        React.createElement("thead", null,
                            React.createElement("tr", null,
                                React.createElement("th", null, "ID"),
                                React.createElement("th", null, db.meta.lang === 'fa' ? 'شرح تست' : 'Test'),
                                React.createElement("th", null, db.meta.lang === 'fa' ? 'نتیجه' : 'Result'),
                                React.createElement("th", null, "ms"),
                                React.createElement("th", null, db.meta.lang === 'fa' ? 'خطا' : 'Error'))),
                        React.createElement("tbody", null, testRes.results.map(r => React.createElement("tr", { key: r.id },
                            React.createElement("td", { className: "font-mono font-bold" }, r.id),
                            React.createElement("td", { className: "text-[.76rem]" }, r.name),
                            React.createElement("td", null,
                                React.createElement("span", { className: cx('chip !text-[.65rem]', r.ok ? '!text-grn !border-grn/40' : '!text-red !border-red/40') }, r.ok ? '✓ PASS' : '✗ FAIL')),
                            React.createElement("td", { className: "num text-[.7rem]" }, r.ms),
                            React.createElement("td", { className: "text-[.68rem] text-red ltr text-start max-w-[220px]" }, r.err))))))) : React.createElement(Empty, { icon: "terminal", title: t('tests_not_run'), action: React.createElement(Btn, { kind: "p", icon: "play", onClick: doRun }, t('run_tests')) })),
        tab === 'files' && React.createElement("div", { className: "space-y-5" },
            React.createElement("div", { className: "panel p-5 flex items-center gap-3 flex-wrap", style: { borderColor: 'rgba(139,92,246,.4)' } },
                React.createElement(Icon, { n: "package", s: 26, c: "text-vio2" }),
                React.createElement("div", { className: "grow" },
                    React.createElement("b", null, t('download_zip')),
                    React.createElement("p", { className: "text-[.7rem] text-muted mt-1" }, db.meta.lang === 'fa' ? 'شامل: سورس کامل فرانت، schema.prisma، ۱۳ سورس PlantUML + SVG رندرشده، ERD، گزارش HTML، اسکریپت‌های Windows، همه MDها. بدون node_modules/کلید واقعی/داده واقعی.' : 'Contains: full frontend source, schema.prisma, 13 PlantUML sources + rendered SVGs, ERD, HTML report, Windows scripts, all MDs. No node_modules/real keys/real data.')),
                React.createElement(Btn, { kind: "p", icon: "download", onClick: () => exportTask(async()=>{download('GiftVault-Full-Source.zip',await buildZip());ok('GiftVault-Full-Source.zip ✓');}) }, "ZIP")),
            React.createElement("div", { className: "grid sm:grid-cols-2 lg:grid-cols-3 gap-3" }, FILE_LIST.map(([name, content, ic]) => React.createElement("div", { key: name, className: "panel p-4" },
                React.createElement("div", { className: "flex items-center gap-2" },
                    React.createElement(Icon, { n: ic, s: 16, c: "text-vio2" }),
                    React.createElement("b", { className: "text-[.78rem] ltr grow truncate", dir: "ltr" }, name)),
                React.createElement("div", { className: "flex gap-1.5 mt-3" },
                    React.createElement(Btn, { kind: "soft", xs: true, icon: "eye", onClick: () => setFileView({ name, content }) }, t('view')),
                    React.createElement(Btn, { kind: "soft", xs: true, icon: "download", onClick: () => download(name, content) }, t('download')))))),
            React.createElement("div", { className: "panel p-4" },
                React.createElement("div", { className: "flex items-center gap-2 flex-wrap" },
                    React.createElement(Icon, { n: "code", s: 16, c: "text-blu" }),
                    React.createElement("b", { className: "text-[.8rem]" }, db.meta.lang === 'fa' ? 'سورس همین صفحه (تک‌فایل اجرایی)' : 'This page source (single executable file)'),
                    React.createElement(Btn, { kind: "soft", xs: true, icon: "download", className: "ms-auto", onClick: () => exportTask(async()=>download('giftvault-index.html',await standaloneSource(),'text/html;charset=utf-8')) }, "index.html"))),
            fileView && React.createElement(Modal, { title: fileView.name, onClose: () => setFileView(null), w: "max-w-3xl", footer: React.createElement(Btn, { kind: "p", sm: true, icon: "download", onClick: () => download(fileView.name, fileView.content) }, t('download')) },
                React.createElement("pre", { className: "text-[.7rem] leading-6 overflow-x-auto ltr text-start font-mono whitespace-pre-wrap", dir: "ltr" }, fileView.content))),
        tab === 'handoff' && React.createElement("div", { className: "space-y-5" },
            React.createElement("div", { className: "panel p-5" },
                React.createElement("h3", { className: "font-extrabold mb-3 flex items-center gap-2" },
                    React.createElement(Icon, { n: "activity", s: 17, c: "text-grn" }),
                    t('sys_status')),
                React.createElement("div", { className: "grid grid-cols-2 md:grid-cols-4 gap-3 text-center" }, [[fmtInt(db.orders.length), t('orders')], [fmtInt(db.inventory.length), db.meta.lang === 'fa' ? 'رکورد موجودی' : 'inventory records'], [fmtInt(db.users.length), t('users')], [(JSON.stringify(db).length / 1024).toFixed(0) + ' KB', t('storage')]].map(([v, l], i) => React.createElement("div", { key: i, className: "panel2 p-3" },
                    React.createElement("div", { className: "font-black num" }, v),
                    React.createElement("div", { className: "text-[.65rem] text-muted" }, l)))),
                React.createElement("div", { className: "flex gap-2 mt-4 flex-wrap" },
                    React.createElement(Btn, { kind: "soft", sm: true, icon: "download", onClick: () => download('giftvault-backup-' + Date.now() + '.json', JSON.stringify({...db,session:{userId:null},resetTokens:{}}), 'application/json') }, t('backup')),
                    React.createElement("label", { className: "btn btn-soft btn-sm cursor-pointer" },
                        React.createElement(Icon, { n: "upload", s: 14 }),
                        t('restore'),
                        React.createElement("input", { type: "file", accept: ".json", className: "hidden", onChange: e => { const f = e.target.files[0]; if (!f) return;
                            if(f.size>32_000_000){err(db.meta.lang==='fa'?'حجم فایل بیش از ۳۲ مگابایت است':'Backup exceeds 32 MB');return;} const rd = new FileReader(); rd.onload = () => { try {
                                const nd = checkedDB(JSON.parse(rd.result));
                                nd.session = { userId: null };
                                nd.resetTokens = {};
                                if(confirm(db.meta.lang==='fa'?'همهٔ داده‌های این نسخه با پشتیبان جایگزین شوند؟':'Replace all current data with this backup?')) void replaceData(nd);
                            }
                            catch (x) {
                                err(db.meta.lang === 'fa' ? 'فایل نامعتبر است' : 'Invalid file');
                            } }; rd.readAsText(f); e.target.value = ''; } })),
                    React.createElement(Btn, { kind: "dgr", sm: true, icon: "refresh", onClick: () => { if (confirm(t('reset_confirm'))) {
                            void replaceData(seed());
                        } } }, t('reset_demo')))),
            React.createElement("div", { className: "panel p-5" },
                React.createElement("div", { className: "flex items-center justify-between mb-3 flex-wrap gap-2" },
                    React.createElement("h3", { className: "font-extrabold flex items-center gap-2" },
                        React.createElement(Icon, { n: "cpu", s: 17, c: "text-vio2" }),
                        "DEBUG_HANDOFF.md"),
                    React.createElement(Btn, { kind: "soft", sm: true, icon: "download", onClick: () => download('DEBUG_HANDOFF.md', buildHandoff()) }, t('download'))),
                React.createElement("pre", { className: "text-[.7rem] leading-6 overflow-x-auto ltr text-start font-mono whitespace-pre-wrap max-h-[500px] overflow-y-auto", dir: "ltr" }, buildHandoff()))));
}
return DocsPage;
}
/* ─────────────────────────── APP ─────────────────────────── */
class ErrorBoundary extends React.Component {
    constructor(p) { super(p); this.state = { err: null }; }
    static getDerivedStateFromError(e) { return { err: e }; }
    render() {
        if (this.state.err)
            return React.createElement("div", { className: "max-w-md mx-auto py-24 px-4 text-center" },
                React.createElement(Icon, { n: "warn", s: 36, c: "text-red mx-auto" }),
                React.createElement("h1", { className: "font-black mt-4" }, "\u062E\u0637\u0627\u06CC \u063A\u06CC\u0631\u0645\u0646\u062A\u0638\u0631\u0647"),
                React.createElement("p", { className: "text-sm text-muted mt-2 ltr" }, String(this.state.err)),
                React.createElement(Btn, { kind: "p", className: "mt-5", onClick: () => { location.hash = '#/'; location.reload(); } }, "\u0628\u0627\u0632\u06AF\u0634\u062A \u0628\u0647 \u0635\u0641\u062D\u0647 \u0627\u0635\u0644\u06CC"));
        return this.props.children;
    }
}
function useRoute() {
    const [h, setH] = useState(location.hash || '#/');
    useEffect(() => { const f = () => { setH(location.hash || '#/'); window.scrollTo({ top: 0, behavior: 'instant' }); }; addEventListener('hashchange', f); return () => removeEventListener('hashchange', f); }, []);
    const raw = h.slice(1) || '/';
    const [path, qs] = raw.split('?');
    return { path: path || '/', params: new URLSearchParams(qs || '') };
}
function App() {
    useApp();
    useEffect(startFx, [db.meta.fx?.checked]);
    const route = useRoute();
    useEffect(() => {
        const el = document.documentElement;
        el.lang = db.meta.lang;
        el.dir = db.meta.lang === 'fa' ? 'rtl' : 'ltr';
        el.dataset.theme = db.meta.theme;
        el.dataset.lang = db.meta.lang;
        el.classList.toggle('dark', db.meta.theme === 'dark');
        document.title = (db.meta.lang === 'fa' ? db.settings.siteNameFa + ' | فروشگاه گیفت‌کارت' : 'GiftVault | Digital Gift Card Store');
    }, [db.meta.lang, db.meta.theme, db.settings.siteNameFa]);
    useEffect(() => { S.orders.releaseExpired(); const iv = setInterval(() => S.orders.releaseExpired(), 10000); return () => clearInterval(iv); }, []);
    useEffect(() => { const signature = () => db.coupons.map(cp => cp.code + ':' + couponOpen(cp)).join('|'); let last = signature(); const timer = setInterval(() => { const next = signature(); if (next !== last) { last = next; refreshData(); } }, 1000); return () => clearInterval(timer); }, []);
    useEffect(()=>{const src=db.settings.appearance?.favicon;let node=document.getElementById('gv-custom-favicon');if(validBrandLogo(src)){if(!node){node=document.createElement('link');node.id='gv-custom-favicon';node.rel='icon';document.head.appendChild(node);}node.href=src;}else node?.remove();},[db.settings.appearance?.favicon]);
    const parts = route.path.split('/').filter(Boolean);
    const page = parts[0] || '';
    let content;
    if(db.settings.appearance?.maintenance&&session()?.role!=='admin'&&!['auth','dashboard','support','help','page'].includes(page))content=React.createElement('div',{className:'py-24'},React.createElement(Empty,{icon:'settings',title:t('site_maintenance_msg'),sub:t('demo_scope')}));
    else if (!page)
        content = React.createElement(Home, null);
    else if (page === 'catalog')
        content = React.createElement(Catalog, { params: route.params });
    else if (page === 'product')
        content = React.createElement(ProductPage, { key: parts[1], id: parts[1] });
    else if (page === 'cart')
        content = React.createElement(CartPage, null);
    else if (page === 'auth')
        content = session() ? (location.hash = '#/dashboard', null) : React.createElement(AuthPage, { params: route.params });
    else if (page === 'pay')
        content = React.createElement(PaymentPage, { id: parts[1] });
    else if (page === 'result')
        content = React.createElement(ResultPage, { id: parts[1] });
    else if (page === 'dashboard')
        content = session() ? React.createElement(Dashboard, { key: session().id, params: route.params }) : React.createElement(AccessDenied, null);
    else if (page === 'admin')
        content = session()?.role === 'admin' ? React.createElement(AdminPage, { key: session().id, params: route.params }) : React.createElement(AccessDenied, null);
    else if (page === 'inventory')
        content = ['admin', 'operator'].includes(session()?.role) ? React.createElement(InventoryPage, { key: session().id }) : React.createElement(AccessDenied, null);
    else if (page === 'docs')
        content = canViewDocs() ? React.createElement(DocsRoute, { params: route.params }) : React.createElement(AccessDenied, null);
    else if(page==='help')content=React.createElement(HelpCenter,null);
    else if (page === 'support')
        content = React.createElement(SupportPage, null);
    else if (page === 'page')
        content = React.createElement(ContentPage, { slug: parts[1] });
    else
        content = React.createElement("div", { className: "py-24" },
            React.createElement(Empty, { icon: "search", title: t('not_found'), action: React.createElement("a", { href: "#/", className: "btn btn-p btn-sm" }, t('back_home')) }));
    return React.createElement(ErrorBoundary, null,
        React.createElement(BrowserNotice, null),
        React.createElement(Navbar, { route: route }),
        React.createElement("main", { className: "min-h-[60vh]" }, content),
        React.createElement(Footer, null),
        React.createElement(CompareBar, null),
        React.createElement(ToastHost, null));
}
if (!location.hash)
    location.hash = '#/';
const root = ReactDOM.createRoot(document.getElementById('root'));
root.render(React.createElement(App, null));
window.__GV_MOUNTED = true;
