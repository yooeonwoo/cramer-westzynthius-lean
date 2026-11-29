# Westzynthius's Theorem (1931) on Large Prime Gaps (Lean 4)

A standalone, sorry-free Lean 4 (`v4.35.0-rc2`) formalization proving `CramerConjecture.cramer_conjecture.variants.westzynthius` from [`FormalConjectures/Wikipedia/CramerConjecture.lean`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/CramerConjecture.lean).

## Verification

```bash
lake build
lake env leanchecker Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```
