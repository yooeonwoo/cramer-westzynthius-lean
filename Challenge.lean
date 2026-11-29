module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/--
The prime gap: the difference between the `(n + 1)`-th and `n`-th prime.
-/
noncomputable def primeGap (n : ℕ) : ℕ := (n + 1).nth Nat.Prime - n.nth Nat.Prime

namespace CramerConjecture

/-- **Westzynthius's Theorem** (1931): for every real `M`, infinitely many indices `n`
satisfy `p_{n+1} - p_n ≥ M * log p_n`. -/
theorem cramer_conjecture.variants.westzynthius (M : ℝ) :
    ∃ᶠ n : ℕ in Filter.atTop,
      M * Real.log (Nat.nth Nat.Prime n : ℝ) ≤ (primeGap n : ℝ) := by
  sorry

end CramerConjecture
