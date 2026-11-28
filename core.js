/* Over 2.5 DataGaffer Analyzer - core logic (calculations, decision engine, paste parser). No DOM. */
(function (root) {
  const DEF = { pace: 90, prob: 75, goals: 3, home: 1.2, away: 1, shots: 20, sot: 10, big: 5, box: 15, hRate: 75, hGoals: 3.5, hSot: 10, hN: 100 };
  const MET = ['goals', 'corners', 'shots', 'sot'];
  const num = v => (v === '' || v == null || isNaN(+v)) ? null : +v;
  const r = x => Math.round(x * 1e6) / 1e6;
  const tot = (d, k) => { const h = num(d[k + '_h']), a = num(d[k + '_a']); return h == null || a == null ? null : r(h + a); };
  function totals(d) {
    const t = {};
    for (const s of ['ft', 'h1', 'h2']) for (const m of MET) t[s + '_' + m] = tot(d, s + '_' + m);
    for (const m of ['pressure', 'bigchances', 'boxshots']) t['ms_' + m] = tot(d, 'ms_' + m);
    return t;
  }
  const poisson = l => (l == null || l < 0) ? null : 1 - Math.exp(-l) * (1 + l + l * l / 2);

  function analyze(d, th) {
    th = Object.assign({}, DEF, th); const T = totals(d);
    const N = [['Pace Score', num(d.pace), th.pace], ['DataGaffer Probability %', num(d.prob), th.prob],
      ['Total Projected Goals', T.ft_goals, th.goals], ['Home Projected Goals', num(d.ft_goals_h), th.home],
      ['Away Projected Goals', num(d.ft_goals_a), th.away], ['Total Shots', T.ft_shots, th.shots],
      ['Total SOT', T.ft_sot, th.sot], ['Big Chances', T.ms_bigchances, th.big], ['Box Shots', T.ms_boxshots, th.box],
      ['Historical Over 2.5 %', num(d.hRate), th.hRate], ['Historical Avg Goals', num(d.hGoals), th.hGoals],
      ['Historical Avg SOT', num(d.hSot), th.hSot], ['Historical Sample Size', num(d.hN), th.hN]];
    const C = N.map(([label, v, t]) => ({ label, value: v, rule: '≥ ' + t, status: v == null ? 'missing' : (r(v) >= r(t) ? 'pass' : 'fail') }));
    for (const [label, k] of [['Goals Grade', 'gGoals'], ['Pace Grade', 'gPace'], ['SOT Grade', 'gSot']]) {
      const v = d[k] || null; C.push({ label, value: v, rule: 'A or B', status: !v ? 'missing' : (v === 'A' || v === 'B' ? 'pass' : 'fail') });
    }
    const lu = d.lineup || null;
    C.push({ label: 'Lineup Confirmed', value: lu, rule: 'YES', status: !lu ? 'missing' : lu === 'YES' ? 'pass' : 'wait' });
    const count = s => C.filter(c => c.status === s).length;
    const p = poisson(T.ft_goals), odds = num(d.odds) > 1 ? num(d.odds) : null;
    const ev = (p == null || odds == null) ? null : p * odds - 1;
    const fail = count('fail'), pass = count('pass'), miss = count('missing') + count('wait');
    let decision;
    if (fail > 0 || (ev != null && ev <= 0)) decision = 'REJECT';
    else if (miss > 0 || ev == null) decision = 'WAIT';
    else decision = 'BET';
    const reasons = C.filter(c => c.status !== 'pass').map(c => c.status === 'fail' ? `${c.label}: ${c.value} fails ${c.rule}` : c.status === 'wait' ? `${c.label}: not confirmed (NO)` : `${c.label}: missing`);
    if (ev == null) reasons.push('Expected Value: needs total goals and odds > 1.00');
    else if (ev <= 0) reasons.push(`Expected Value ${(ev * 100).toFixed(1)}% is zero or negative`);
    return { totals: T, criteria: C, pass, fail, miss, poisson: p, ev, odds, decision, reasons };
  }

  /* ---------- DataGaffer paste parser ---------- */
  const LBL = [['shots on target', 'sot'], ['box shots', 'boxshots'], ['big chances', 'bigchances'], ['venue score', 'venue'], ['pace score', 'pace'],
    ['possession', 'possession'], ['efficiency', 'efficiency'], ['regression', 'regression'], ['probability', 'prob'], ['pressure', 'pressure'],
    ['corners', 'corners'], ['goals', 'goals'], ['shots', 'shots'], ['value', 'value'], ['venue', 'venue'], ['pace', 'pace'], ['sot', 'sot']];
  const LRE = new RegExp('\\b(' + LBL.map(x => x[0]).join('|') + ')\\b', 'g');
  const SECRE = /(full time|first half|second half|1st half|2nd half|\b[12]h\b|\bft\b|misc stats?|matchup scores?|projected stats?)/g;
  const SECMAP = s => /full time|\bft\b/.test(s) ? 'ft' : /first|1st|\b1h\b/.test(s) ? 'h1' : /second|2nd|\b2h\b/.test(s) ? 'h2' : /misc/.test(s) ? 'ms' : /matchup/.test(s) ? 'mu' : null;
  const SINGLE = ['pace', 'prob', 'value', 'venue', 'regression', 'efficiency'], MISC = ['possession', 'pressure', 'bigchances', 'boxshots'];
  const NUM = /-?\d+(?:\.\d+)?%?/g;

  function parse(text) {
    const out = new Map(), issues = [], tots = {}; let sec = null, pend = null, cols = null, tIdx = 0; const names = { h: [], a: [] };
    const put = (k, v) => { if (out.has(k) && out.get(k).value !== v) { out.get(k).conflict = true; issues.push(`Conflicting values for ${k}: left empty`); } else if (!out.has(k)) out.set(k, { key: k, value: v }); };
    const assign = (m, side, v) => {
      if (SINGLE.includes(m)) { if (side) return issues.push(`${m}: unexpected Home/Away`); put(m, v); return; }
      const s = MISC.includes(m) ? 'ms' : sec;
      if (!['ft', 'h1', 'h2', 'ms'].includes(s)) return issues.push(`"${m}" found without a Full Time / First Half / Second Half heading: skipped`);
      if (side === 't') tots[s + '_' + m] = v; else put(s + '_' + m + '_' + side, v);
    };
    const finish = () => {
      if (!pend) return; const { m, v, named } = pend; pend = null;
      if (SINGLE.includes(m)) { if (v.length === 1) assign(m, null, v[0]); else if (v.length) issues.push(`${m}: expected one value, got ${v.length}: skipped`); return; }
      const vals = ['h', 'a', 't'].map(s => named[s] != null ? named[s] : null);
      if (v.length) { if (named.h != null || named.a != null || named.t != null) return issues.push(`${m}: mixed layouts, skipped`); if (v.length > 3 || v.length < 2) return issues.push(`${m}: expected Home/Away(/Total), got ${v.length} values: skipped`); v.forEach((x, i) => vals[i] = x); }
      ['h', 'a', 't'].forEach((s, i) => { if (vals[i] != null) assign(m, s, vals[i]); });
    };
    const val = t => parseFloat(t);
    for (const raw of String(text || '').replace(/\[([^\]]*)\]\([^)]*\)/g, '$1').split(/\r?\n/)) {
      const low = raw.replace(/\t/g, ' ').trim().toLowerCase(); if (!low) continue;
      const sm = low.match(SECRE); const secHit = sm && SECMAP(sm.join(' '));
      let body = low.replace(SECRE, ' ').replace(/over\s*2\.5/g, ' ');
      if (secHit && !LRE.test(body) && !(body.match(NUM) || []).length) { finish(); cols = null; sec = secHit; LRE.lastIndex = 0; continue; }
      LRE.lastIndex = 0; if (secHit) { finish(); sec = secHit; }
      if (/\d,\d/.test(body)) { issues.push(`Ambiguous comma number, skipped: "${raw.trim()}"`); continue; }
      const nums = (body.match(NUM) || []).map(val), labs = [...body.matchAll(LRE)].map(x => LBL.find(l => l[0] === x[1])[1]);
      const rl = /^\s*(home|away|total)\b/.exec(body), side = rl ? rl[1][0] : null;
      if (labs.length >= 2 && !nums.length) { finish(); cols = labs; tIdx = 0; continue; }
      if (labs.length === 1 && !nums.length) { finish(); cols = null; pend = { m: labs[0], v: [], named: {} }; continue; }
      if (rl && cols && !labs.length) { if (nums.length === cols.length) cols.forEach((m, i) => assign(m, side, nums[i])); else issues.push(`Row "${raw.trim()}": ${nums.length} values for ${cols.length} columns, skipped`); continue; }
      if (cols && !rl && !labs.length && nums.length) {
        if (cols.every(m => SINGLE.includes(m))) { if (nums.length === cols.length) cols.forEach((m, i) => assign(m, null, nums[i])); else issues.push(`Score row "${raw.trim()}": ${nums.length} values for ${cols.length} columns, skipped`); continue; }
        if (nums.length !== cols.length) { tIdx++; issues.push(`Team row "${raw.trim()}": ${nums.length} values for ${cols.length} columns, skipped`); continue; }
        if (tIdx > 1) { issues.push(`Extra team row "${raw.trim()}" skipped`); continue; }
        const sd = tIdx++ === 0 ? 'h' : 'a', rr = raw.replace(/\t/g, ' ');
        const nm = raw.includes('\t') ? raw.split('\t')[0].trim() : rr.trim().replace(/(\s+-?\d[\d.]*%?)+$/, '');
        if (nm) names[sd].push(nm); cols.forEach((m, i) => assign(m, sd, nums[i])); continue;
      }
      if (rl && pend && !labs.length) { if (nums.length === 1) pend.named[side] = nums[0]; else issues.push(`Row "${raw.trim()}" unreadable`); continue; }
      if (labs.length === 1 && nums.length) { finish(); cols = null; pend = { m: labs[0], v: nums, named: {} }; finish(); continue; }
      if (!labs.length && nums.length && pend) { pend.v.push(...nums); continue; }
      if (nums.length) issues.push(`Could not read: "${raw.trim()}"`);
    }
    finish();
    for (const [s2, key] of [['h', 'home'], ['a', 'away']]) {
      const u = [...new Set(names[s2])];
      if (u.length === 1) out.set(key, { key, value: u[0], note: 'first team row = Home, second = Away' });
      else if (u.length > 1) issues.push(`${key} team name differs between sections (${u.join(' / ')}): enter manually`);
    }
    for (const [k, t] of Object.entries(tots)) {
      const h = out.get(k + '_h'), a = out.get(k + '_a');
      if (h && a && Math.abs(h.value + a.value - t) > 0.051) { h.warn = a.warn = `Home+Away ≠ Total (${t}) in paste`; issues.push(`${k}: Home + Away does not equal pasted Total ${t}: confirm manually`); }
    }
    if (out.has('prob') && out.get('prob').value <= 1) out.get('prob').warn = 'Looks like a fraction, not a %';
    return { items: [...out.values()].filter(x => !x.conflict), issues };
  }
  const api = { DEF, totals, poisson, analyze, parse, num };
  if (typeof module !== 'undefined') module.exports = api; else root.Core = api;
})(typeof self !== 'undefined' ? self : this);
