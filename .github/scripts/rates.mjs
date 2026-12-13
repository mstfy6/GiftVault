import {writeFile} from 'node:fs/promises';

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

async function requestFx(source) {
    const controller = new AbortController();
    const timeout = setTimeout(()=>controller.abort(), 10000);
    try {
        const res = await fetch(FX_SOURCES[source].url, {signal: controller.signal, credentials:'omit', cache:'no-store', referrerPolicy:'no-referrer'});
        if (!res.ok) throw new Error('Rate feed unavailable');
        return readFx(await res.json(), source, Date.now());
    } finally { clearTimeout(timeout); }
}

const quotes = await requestFx(0).catch(e=>{ console.warn(e.message); return {}; });
if (FX_CORE.some(code=>!quotes[code])) {
    const backup = await requestFx(1);
    for (const code of FX_CORE) quotes[code] ??= backup[code];
}
if (!FX_CORE.every(code=>validQuote(quotes[code],Date.now()))) {
    throw new Error('Missing core rates. Keeping the last successful snapshot.');
}
await writeFile(process.argv[2], JSON.stringify({checked:Date.now(),quotes},null,2)+'\n');
console.log('Updated',Object.keys(quotes).length,'currencies');
