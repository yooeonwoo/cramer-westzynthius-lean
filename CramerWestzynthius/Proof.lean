module

public import CramerWestzynthius.Defs
import Mathlib

open Finset Filter
open scoped Nat.Prime

namespace CramerConjecture

/-- If every prime factor of a nonzero `m` is `≤ w`, then `m` equals the product of
`p ^ m.factorization p` over all `p ∈ Nat.primesLE w`. -/
private lemma prod_primesLE_factorization_eq {w m : ℕ} (hm : m ≠ 0)
    (hsmooth : ∀ p ∈ m.primeFactors, p ≤ w) :
    ∏ p ∈ Nat.primesLE w, p ^ m.factorization p = m := by
  have hsub : m.primeFactors ⊆ Nat.primesLE w := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨hsmooth p hp, Nat.prime_of_mem_primeFactors hp⟩
  have heq : ∏ p ∈ Nat.primesLE w, p ^ m.factorization p =
      ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    refine (Finset.prod_subset hsub ?_).symm
    intro p _ hp_not
    have hzero : m.factorization p = 0 := by
      by_contra hne
      apply hp_not
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact hne
    simp [hzero]
  rw [heq, ← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hm]

/-- Euler product lower bound: `∏_{p ≤ w} (1 - 1/p)` can be made arbitrarily small. -/
private lemma exists_prod_one_sub_inv_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℕ, 2 ≤ w ∧ ∏ p ∈ Nat.primesLE w, (1 - (p : ℝ)⁻¹) < ε := by
  let w := max 2 ⌈Real.exp ε⁻¹⌉₊
  have hw2 : 2 ≤ w := le_max_left _ _
  refine ⟨w, hw2, ?_⟩
  let S := Nat.primesLE w
  have hpos_term : ∀ p ∈ S, (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    have hinv : (p : ℝ)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; linarith
    linarith
  have hprod_pos : 0 < ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := Finset.prod_pos hpos_term
  -- Bound each finite geometric series by (1 - p⁻¹)⁻¹
  have hgeom_le : ∀ p ∈ S, ∑ e ∈ range (w + 1), ((p : ℝ)⁻¹) ^ e ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    have hinv_pos : 0 ≤ (p : ℝ)⁻¹ := by positivity
    have hinv_lt : (p : ℝ)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
    rw [geom_sum_eq hinv_lt.ne]
    have hden_pos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
    have hnum_le : ((p : ℝ)⁻¹) ^ (w + 1) - 1 ≥ -1 := by
      have : 0 ≤ ((p : ℝ)⁻¹) ^ (w + 1) := by positivity
      linarith
    rw [show (((p : ℝ)⁻¹) ^ (w + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
        (1 - ((p : ℝ)⁻¹) ^ (w + 1)) / (1 - (p : ℝ)⁻¹) by
          rw [← neg_div_neg_eq]; ring_nf]
    rw [div_le_iff₀ hden_pos, inv_mul_cancel₀ hden_pos.ne']
    have : 0 ≤ ((p : ℝ)⁻¹) ^ (w + 1) := by positivity
    linarith
  have hprod_geom : ∏ p ∈ S, (∑ e ∈ range (w + 1), ((p : ℝ)⁻¹) ^ e) ≤
      (∏ p ∈ S, (1 - (p : ℝ)⁻¹))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun e _ => by positivity) hgeom_le
  -- Rewrite the product of sums as a sum over exponent tuples `S → Fin (w + 1)`
  have hexpand : ∏ p ∈ S, (∑ e ∈ range (w + 1), ((p : ℝ)⁻¹) ^ e) =
      ∑ f : S → Fin (w + 1), ∏ p : S, ((p.1 : ℝ)⁻¹) ^ (f p).1 := by
    have h1 : ∏ p ∈ S, (∑ e ∈ range (w + 1), ((p : ℝ)⁻¹) ^ e) =
        ∏ p : S, ∑ e : Fin (w + 1), ((p.1 : ℝ)⁻¹) ^ e.1 := by
      rw [← Finset.prod_coe_sort S (fun p => ∑ e ∈ range (w + 1), ((p : ℝ)⁻¹) ^ e)]
      refine Finset.prod_congr rfl fun p _ => ?_
      exact (Fin.sum_univ_eq_sum_range (fun e => ((p.1 : ℝ)⁻¹) ^ e) (w + 1)).symm
    rw [h1, Fintype.prod_sum]
  -- Embed `Icc 1 w` into `S → Fin (w + 1)` via prime factorizations
  have hfac_lt : ∀ m ∈ Icc 1 w, ∀ p : S, m.factorization p.1 < w + 1 := by
    intro m hm p
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmw : m ≤ w := (Finset.mem_Icc.mp hm).2
    have hp2 : 2 ≤ p.1 := Nat.two_le_of_mem_primesLE p.2
    have hdvd : p.1 ^ m.factorization p.1 ∣ m := Nat.ordProj_dvd m p.1
    have hle1 : 2 ^ m.factorization p.1 ≤ p.1 ^ m.factorization p.1 :=
      Nat.pow_le_pow_left hp2 _
    have hle2 : p.1 ^ m.factorization p.1 ≤ m := Nat.le_of_dvd (by omega) hdvd
    have hlt : m.factorization p.1 < 2 ^ m.factorization p.1 := Nat.lt_two_pow_self
    omega
  let φ : ℕ → (S → Fin (w + 1)) := fun m p =>
    ⟨min (m.factorization p.1) w, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hφ_prod : ∀ m ∈ Icc 1 w, ∏ p : S, p.1 ^ (φ m p).1 = m := by
    intro m hm
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    have hmw : m ≤ w := (Finset.mem_Icc.mp hm).2
    have hsmooth : ∀ q ∈ m.primeFactors, q ≤ w := fun q hq =>
      (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)).trans hmw
    have hmin : ∀ p : S, (φ m p).1 = m.factorization p.1 := fun p =>
      Nat.min_eq_left (Nat.lt_succ_iff.mp (hfac_lt m hm p))
    calc ∏ p : S, p.1 ^ (φ m p).1
        = ∏ p : S, p.1 ^ m.factorization p.1 := Finset.prod_congr rfl fun p _ => by rw [hmin p]
      _ = ∏ p ∈ S, p ^ m.factorization p := Finset.prod_coe_sort S (fun p => p ^ m.factorization p)
      _ = m := prod_primesLE_factorization_eq hm0 hsmooth
  have hφ_inj : Set.InjOn φ (Icc 1 w : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    rw [← hφ_prod m₁ hm₁, ← hφ_prod m₂ hm₂, heq]
  have hsum_le : ∑ m ∈ Icc 1 w, (m : ℝ)⁻¹ ≤
      ∑ f : S → Fin (w + 1), ∏ p : S, ((p.1 : ℝ)⁻¹) ^ (f p).1 := by
    have hmap : ∑ m ∈ Icc 1 w, (m : ℝ)⁻¹ =
        ∑ f ∈ (Icc 1 w).image φ, ∏ p : S, ((p.1 : ℝ)⁻¹) ^ (f p).1 := by
      rw [Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hprod_m : (m : ℝ) = ∏ p : S, (p.1 : ℝ) ^ (φ m p).1 := by
        exact_mod_cast (hφ_prod m hm).symm
      rw [hprod_m, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [inv_pow]
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun f _ _ => ?_
    exact Finset.prod_nonneg fun p _ => by positivity
  -- Compare with log (w + 1) via Mathlib's `log_add_one_le_harmonic`
  have hlog_le : Real.log ((w + 1 : ℕ) : ℝ) ≤ ∑ m ∈ Icc 1 w, (m : ℝ)⁻¹ := by
    have h1 := log_add_one_le_harmonic w
    have h2 : (harmonic w : ℝ) = ∑ m ∈ Icc 1 w, (m : ℝ)⁻¹ := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    linarith
  have hlog_gt : ε⁻¹ < Real.log ((w + 1 : ℕ) : ℝ) := by
    have hexp_lt : Real.exp ε⁻¹ < ((w + 1 : ℕ) : ℝ) := by
      have hceil : Real.exp ε⁻¹ ≤ (⌈Real.exp ε⁻¹⌉₊ : ℝ) := Nat.le_ceil _
      have hle_w : (⌈Real.exp ε⁻¹⌉₊ : ℝ) ≤ (w : ℝ) := by exact_mod_cast le_max_right 2 _
      push_cast
      linarith
    have := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rwa [Real.log_exp] at this
  have hinv_lt : ε⁻¹ < (∏ p ∈ S, (1 - (p : ℝ)⁻¹))⁻¹ :=
    lt_of_lt_of_le hlog_gt (hlog_le.trans (hsum_le.trans (hexpand ▸ hprod_geom)))
  exact (inv_lt_inv₀ hε hprod_pos).mp hinv_lt

/-- Greedy residue selection: given a finite set `U` and a finite set `Q` of positive integers,
there exists a residue assignment `r : ℕ → ℕ` such that at most `|U| * ∏_{p ∈ Q} (1 - 1/p)`
elements `j ∈ U` escape all congruences `p ∣ r p + j`. -/
private lemma exists_greedy_covering (U Q : Finset ℕ) (hQ : ∀ p ∈ Q, 1 ≤ p) :
    ∃ r : ℕ → ℕ,
      ((U.filter (fun j => ∀ p ∈ Q, ¬ (p ∣ (r p + j)))).card : ℝ) ≤
        (U.card : ℝ) * ∏ p ∈ Q, (1 - (p : ℝ)⁻¹) := by
  induction Q using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, by simp⟩
  | @insert p Q' hpQ' ih =>
    have hp1 : 1 ≤ p := hQ p (Finset.mem_insert_self p Q')
    have hQ' : ∀ q ∈ Q', 1 ≤ q := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    obtain ⟨r', hr'⟩ := ih hQ'
    let S := U.filter (fun j => ∀ q ∈ Q', ¬ (q ∣ (r' q + j)))
    -- Map each `j ∈ S` to its unique covering residue `g j ∈ range p`
    let g : ℕ → ℕ := fun j => (p - j % p) % p
    have hg_mem : ∀ j ∈ S, g j ∈ range p := fun j _ =>
      Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    have hg_dvd : ∀ j : ℕ, p ∣ (g j + j) := by
      intro j
      have hmod : j % p < p := Nat.mod_lt j (by omega)
      have hdiv : p * (j / p) + j % p = j := Nat.div_add_mod j p
      by_cases h0 : j % p = 0
      · have : g j = 0 := by simp [g, h0]
        rw [this, zero_add]
        exact Nat.dvd_of_mod_eq_zero h0
      · have hsub_lt : p - j % p < p := by omega
        have : g j = p - j % p := Nat.mod_eq_of_lt hsub_lt
        rw [this]
        refine ⟨j / p + 1, ?_⟩
        have hmul : p * (j / p + 1) = p * (j / p) + p := by ring
        omega
    have hsum_fib : ∑ c ∈ range p, (S.filter (fun j => g j = c)).card = S.card := by
      have h := Finset.card_eq_sum_card_fiberwise (f := g) (s := S) (t := range p) hg_mem
      exact h.symm
    have hex_c : ∃ c ∈ range p, S.card ≤ p * (S.filter (fun j => g j = c)).card := by
      by_contra hnone
      push Not at hnone
      have hlt : ∑ c ∈ range p, p * (S.filter (fun j => g j = c)).card <
          ∑ _c ∈ range p, S.card :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hnone
      rw [← Finset.mul_sum, hsum_fib, Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt
      omega
    obtain ⟨c₀, _, hc₀⟩ := hex_c
    let r := Function.update r' p c₀
    refine ⟨r, ?_⟩
    have hsub : U.filter (fun j => ∀ q ∈ insert p Q', ¬ (q ∣ (r q + j))) ⊆
        S.filter (fun j => g j ≠ c₀) := by
      intro j hj
      simp only [mem_filter] at hj
      have hjS : j ∈ S := by
        simp only [S, mem_filter]
        refine ⟨hj.1, fun q hq => ?_⟩
        have hqp : q ≠ p := fun h => hpQ' (h ▸ hq)
        have hreq : r q = r' q := Function.update_of_ne hqp c₀ r'
        simpa [hreq] using hj.2 q (Finset.mem_insert_of_mem hq)
      simp only [mem_filter]
      refine ⟨hjS, fun hgc => ?_⟩
      have hrp : r p = c₀ := Function.update_self p c₀ r'
      have hdvd : p ∣ (r p + j) := by rw [hrp, ← hgc]; exact hg_dvd j
      exact hj.2 p (Finset.mem_insert_self p Q') hdvd
    have hcard_le : (U.filter (fun j => ∀ q ∈ insert p Q', ¬ (q ∣ (r q + j)))).card ≤
        S.card - (S.filter (fun j => g j = c₀)).card := by
      have hpart : (S.filter (fun j => g j = c₀)).card + (S.filter (fun j => g j ≠ c₀)).card =
          S.card := by
        have h := Finset.sum_filter_add_sum_filter_not S (fun j => g j = c₀) (fun _ => (1 : ℕ))
        simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h
      have := Finset.card_le_card hsub
      omega
    have hle_S : (S.filter (fun j => g j = c₀)).card ≤ S.card :=
      Finset.card_filter_le _ _
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hstep_real : ((S.card - (S.filter (fun j => g j = c₀)).card : ℕ) : ℝ) ≤
        (S.card : ℝ) * (1 - (p : ℝ)⁻¹) := by
      rw [Nat.cast_sub hle_S]
      have hc₀_real : (S.card : ℝ) ≤ (p : ℝ) * ((S.filter (fun j => g j = c₀)).card : ℝ) := by
        exact_mod_cast hc₀
      have hdiv : (S.card : ℝ) * (p : ℝ)⁻¹ ≤ ((S.filter (fun j => g j = c₀)).card : ℝ) := by
        rw [← div_eq_mul_inv, div_le_iff₀ hp_pos]
        linarith
      linarith
    have h1sub_nonneg : 0 ≤ 1 - (p : ℝ)⁻¹ := by
      have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp1)
      linarith
    rw [Finset.prod_insert hpQ']
    calc ((U.filter (fun j => ∀ q ∈ insert p Q', ¬ (q ∣ (r q + j)))).card : ℝ)
        ≤ ((S.card - (S.filter (fun j => g j = c₀)).card : ℕ) : ℝ) := by exact_mod_cast hcard_le
      _ ≤ (S.card : ℝ) * (1 - (p : ℝ)⁻¹) := hstep_real
      _ ≤ ((U.card : ℝ) * ∏ q ∈ Q', (1 - (q : ℝ)⁻¹)) * (1 - (p : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right hr' h1sub_nonneg
      _ = (U.card : ℝ) * ((1 - (p : ℝ)⁻¹) * ∏ q ∈ Q', (1 - (q : ℝ)⁻¹)) := by ring

/-- Upper bound on the number of `w`-smooth integers in `[1, N]`. -/
private lemma card_smooth_le (w N : ℕ) :
    ((Icc 1 N).filter (fun j => ∀ p ∈ j.primeFactors, p ≤ w)).card ≤
      (Nat.log 2 N + 1) ^ (Nat.primesLE w).card := by
  let S := Nat.primesLE w
  let T := (Icc 1 N).filter (fun j => ∀ p ∈ j.primeFactors, p ≤ w)
  let B := Nat.log 2 N
  let φ : ℕ → (S → Fin (B + 1)) := fun j p =>
    ⟨min (j.factorization p.1) B, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hfac_le : ∀ j ∈ T, ∀ p : S, j.factorization p.1 ≤ B := by
    intro j hj p
    simp only [T, mem_filter, mem_Icc] at hj
    have hp2 : 2 ≤ p.1 := Nat.two_le_of_mem_primesLE p.2
    have hdvd : p.1 ^ j.factorization p.1 ∣ j := Nat.ordProj_dvd j p.1
    have hpow_le : 2 ^ j.factorization p.1 ≤ N :=
      (Nat.pow_le_pow_left hp2 _).trans ((Nat.le_of_dvd (by omega) hdvd).trans hj.1.2)
    exact Nat.le_log_of_pow_le (by norm_num) hpow_le
  have hφ_prod : ∀ j ∈ T, ∏ p : S, p.1 ^ (φ j p).1 = j := by
    intro j hj
    have hj' := Finset.mem_filter.mp hj
    have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj'.1).1; omega
    have hmin : ∀ p : S, (φ j p).1 = j.factorization p.1 := fun p =>
      Nat.min_eq_left (hfac_le j hj p)
    calc ∏ p : S, p.1 ^ (φ j p).1
        = ∏ p : S, p.1 ^ j.factorization p.1 := Finset.prod_congr rfl fun p _ => by rw [hmin p]
      _ = ∏ p ∈ S, p ^ j.factorization p := Finset.prod_coe_sort S (fun p => p ^ j.factorization p)
      _ = j := prod_primesLE_factorization_eq hj0 hj'.2
  have hinj : Set.InjOn φ (T : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [← hφ_prod j₁ hj₁, ← hφ_prod j₂ hj₂, heq]
  have hcard : T.card ≤ (Finset.univ : Finset (S → Fin (B + 1))).card :=
    Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_univ _) hinj
  simpa only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Finset.card_univ] using hcard

/-- Upper bound on the number of integers in `[1, K * z]` having a prime factor `> z / 10`. -/
private lemma card_large_prime_factor_le (K z : ℕ) (hz : 110 ≤ z) :
    ((Icc 1 (K * z)).filter (fun j => ∃ q ∈ j.primeFactors, z / 10 < q)).card ≤
      (11 * K) * Nat.primeCounting (K * z) := by
  let L := ((Icc 1 (K * z)).filter (fun j => ∃ q ∈ j.primeFactors, z / 10 < q))
  have hsub : L ⊆ (Icc 1 (11 * K) ×ˢ Nat.primesLE (K * z)).image (fun p => p.1 * p.2) := by
    intro j hj
    simp only [L, mem_filter, mem_Icc] at hj
    obtain ⟨q, hq_mem, hq_gt⟩ := hj.2
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd : q ∣ j := Nat.dvd_of_mem_primeFactors hq_mem
    have hq_le : q ≤ K * z := (Nat.le_of_dvd (by omega) hq_dvd).trans hj.1.2
    let m := j / q
    have hmq : m * q = j := Nat.div_mul_cancel hq_dvd
    have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq_prime.pos
    have hz_le : z ≤ 11 * (z / 10) := by omega
    have hmy_lt : m * (z / 10) < K * z := by
      have h1 : m * (z / 10) < m * q := Nat.mul_lt_mul_of_pos_left hq_gt (by omega)
      omega
    have hm_le : m ≤ 11 * K := by
      have h1 : m * z ≤ m * (11 * (z / 10)) := Nat.mul_le_mul_left m hz_le
      have h2 : m * (11 * (z / 10)) = 11 * (m * (z / 10)) := by ring
      have h3 : m * z < (11 * K) * z := by
        calc m * z ≤ 11 * (m * (z / 10)) := h2 ▸ h1
          _ < 11 * (K * z) := Nat.mul_lt_mul_of_pos_left hmy_lt (by norm_num)
          _ = (11 * K) * z := by ring
      exact (Nat.lt_of_mul_lt_mul_right h3).le
    refine Finset.mem_image.mpr ⟨(m, q), ?_, hmq⟩
    rw [Finset.mem_product, Finset.mem_Icc, Nat.mem_primesLE]
    exact ⟨⟨hm_pos, hm_le⟩, ⟨hq_le, hq_prime⟩⟩
  calc L.card
      ≤ ((Icc 1 (11 * K) ×ˢ Nat.primesLE (K * z)).image (fun p => p.1 * p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (Icc 1 (11 * K) ×ˢ Nat.primesLE (K * z)).card := Finset.card_image_le
    _ = (Icc 1 (11 * K)).card * (Nat.primesLE (K * z)).card := Finset.card_product _ _
    _ = (11 * K) * Nat.primeCounting (K * z) := by
        rw [Nat.card_Icc, Nat.primesLE_card_eq_primeCounting, Nat.add_sub_cancel]

/-- Asymptotic parameter choice: for fixed `K ≥ 1`, `w ≥ 2`, `N₀`, there exists a large `z`
satisfying all smooth-number and Chebyshev prime-counting bounds simultaneously. -/
private lemma exists_large_z (K w N₀ : ℕ) (hK : 1 ≤ K) :
    ∃ z : ℕ,
      110 ≤ z ∧
      w < z / 10 ∧
      Nat.nth Nat.Prime (N₀ + 1) ≤ z ∧
      ((Nat.log 2 (K * z) + 1 : ℕ) : ℝ) ^ (Nat.primesLE w).card ≤ (z : ℝ) / Real.log z ∧
      (Nat.primeCounting (K * z) : ℝ) ≤ (3 / 2 : ℝ) * (K : ℝ) * ((z : ℝ) / Real.log z) ∧
      (1 / 4 : ℝ) * ((z : ℝ) / Real.log z) ≤
        ((Nat.primeCounting z - Nat.primeCounting (z / 10) : ℕ) : ℝ) := by
  let d := (Nat.primesLE w).card
  have hlog4_lt : Real.log 4 < 1.39 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  -- Eventuality 1: basic size bounds
  have hev_size : ∀ᶠ z : ℕ in atTop,
      1000 ≤ z ∧ w < z / 10 ∧ Nat.nth Nat.Prime (N₀ + 1) ≤ z := by
    filter_upwards [eventually_ge_atTop (max (max 1000 (10 * (w + 1))) (Nat.nth Nat.Prime (N₀ + 1)))]
      with z hz
    have h1 : 1000 ≤ z := (le_max_left _ _).trans ((le_max_left _ _).trans hz)
    have h2 : 10 * (w + 1) ≤ z := (le_max_right _ _).trans ((le_max_left _ _).trans hz)
    have h3 : Nat.nth Nat.Prime (N₀ + 1) ≤ z := (le_max_right _ _).trans hz
    exact ⟨h1, by omega, h3⟩
  -- Eventuality 2: smooth number bound `(log_2(Kz) + 1)^d ≤ z / log z`
  have hev_smooth : ∀ᶠ z : ℕ in atTop,
      ((Nat.log 2 (K * z) + 1 : ℕ) : ℝ) ^ d ≤ (z : ℝ) / Real.log z := by
    have htend : Tendsto (fun x : ℝ => Real.log x ^ (d + 1) / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 (d + 1) one_ne_zero
    have hev_real : ∀ᶠ x : ℝ in atTop, Real.log x ^ (d + 1) / x < (1 / (3 : ℝ) ^ d) := by
      have hpos : (0 : ℝ) < 1 / (3 : ℝ) ^ d := by positivity
      exact (tendsto_order.mp htend).2 _ hpos
    have hev_nat := tendsto_natCast_atTop_atTop.eventually hev_real
    have hev_log : ∀ᶠ z : ℕ in atTop, 2 * Real.log (K : ℝ) + 1 ≤ Real.log (z : ℝ) := by
      have h1 : ∀ᶠ x : ℝ in atTop, 2 * Real.log (K : ℝ) + 1 ≤ Real.log x :=
        Real.tendsto_log_atTop.eventually_ge_atTop _
      exact tendsto_natCast_atTop_atTop.eventually h1
    filter_upwards [hev_nat, hev_log, eventually_ge_atTop 10] with z hz_rat hz_log hz10
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have hlog_le : ((Nat.log 2 (K * z) + 1 : ℕ) : ℝ) ≤ 3 * Real.log (z : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 (K * z)) ≤ ((K * z : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by positivity : K * z ≠ 0)
      have h1 : (Nat.log 2 (K * z) : ℝ) * Real.log 2 ≤ Real.log ((K * z : ℕ) : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hpow
      have h2 : Real.log ((K * z : ℕ) : ℝ) = Real.log (K : ℝ) + Real.log (z : ℝ) := by
        rw [Nat.cast_mul, Real.log_mul hK_pos.ne' hz_pos.ne']
      have h3 : (Nat.log 2 (K * z) : ℝ) ≤ 2 * (Real.log (K : ℝ) + Real.log (z : ℝ)) := by
        nlinarith [hlog2_gt, h1, h2]
      push_cast
      linarith
    have hpow_le : ((Nat.log 2 (K * z) + 1 : ℕ) : ℝ) ^ d ≤ (3 * Real.log (z : ℝ)) ^ d :=
      pow_le_pow_left₀ (by positivity) hlog_le d
    have h3d_pos : (0 : ℝ) < (3 : ℝ) ^ d := by positivity
    have hstep : (3 * Real.log (z : ℝ)) ^ d ≤ (z : ℝ) / Real.log (z : ℝ) := by
      rw [mul_pow, le_div_iff₀ hlogz_pos]
      have hlt : Real.log (z : ℝ) ^ (d + 1) < (z : ℝ) / (3 : ℝ) ^ d := by
        have h' : Real.log (z : ℝ) ^ (d + 1) / (z : ℝ) < 1 / (3 : ℝ) ^ d := hz_rat
        rw [div_lt_iff₀ hz_pos] at h'
        linarith [show 1 / (3 : ℝ) ^ d * (z : ℝ) = (z : ℝ) / (3 : ℝ) ^ d by ring]
      have hmul : (3 : ℝ) ^ d * Real.log (z : ℝ) ^ (d + 1) < (z : ℝ) := by
        rwa [lt_div_iff₀ h3d_pos, mul_comm] at hlt
      rw [pow_succ] at hmul
      linarith
    exact hpow_le.trans hstep
  -- Eventuality 3: Chebyshev upper bound on `π(K * z)`
  have hev_piKz : ∀ᶠ z : ℕ in atTop,
      (Nat.primeCounting (K * z) : ℝ) ≤ (3 / 2 : ℝ) * (K : ℝ) * ((z : ℝ) / Real.log z) := by
    have hcheb := Chebyshev.eventually_primeCounting_le (ε := 0.1) (by norm_num)
    have htendKz : Tendsto (fun z : ℕ => ((K * z : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop_atTop_of_monotone (fun a b hab => by exact_mod_cast Nat.mul_le_mul_left K hab) ?_
      intro b
      obtain ⟨n, hn⟩ := exists_nat_gt b
      refine ⟨n, ?_⟩
      have : (n : ℝ) ≤ ((K * n : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left n hK
      linarith
    filter_upwards [htendKz.eventually hcheb, eventually_ge_atTop 10] with z hz_cheb hz10
    have hfloor : ⌊((K * z : ℕ) : ℝ)⌋₊ = K * z := Nat.floor_natCast _
    rw [hfloor] at hz_cheb
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    have hlogKz_ge : Real.log (z : ℝ) ≤ Real.log ((K * z : ℕ) : ℝ) := by
      refine Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) ?_
      exact_mod_cast Nat.le_mul_of_pos_left z hK
    have hlogKz_pos : 0 < Real.log ((K * z : ℕ) : ℝ) := lt_of_lt_of_le hlogz_pos hlogKz_ge
    calc (Nat.primeCounting (K * z) : ℝ)
        ≤ (Real.log 4 + 0.1) * ((K * z : ℕ) : ℝ) / Real.log ((K * z : ℕ) : ℝ) := hz_cheb
      _ ≤ (3 / 2 : ℝ) * ((K * z : ℕ) : ℝ) / Real.log ((K * z : ℕ) : ℝ) := by
          gcongr; linarith [hlog4_lt]
      _ ≤ (3 / 2 : ℝ) * ((K * z : ℕ) : ℝ) / Real.log (z : ℝ) := by gcongr
      _ = (3 / 2 : ℝ) * (K : ℝ) * ((z : ℝ) / Real.log (z : ℝ)) := by push_cast; ring
  -- Eventuality 4: Chebyshev lower bound on `π(z) - π(z / 10)`
  have hev_diff : ∀ᶠ z : ℕ in atTop,
      (1 / 4 : ℝ) * ((z : ℝ) / Real.log z) ≤
        ((Nat.primeCounting z - Nat.primeCounting (z / 10) : ℕ) : ℝ) := by
    have hcheb := Chebyshev.eventually_primeCounting_le (ε := 0.01) (by norm_num)
    have htend10 : Tendsto (fun z : ℕ => ((z / 10 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop_atTop_of_monotone
        (fun a b hab => by exact_mod_cast Nat.div_le_div_right hab) ?_
      intro b
      obtain ⟨n, hn⟩ := exists_nat_gt b
      refine ⟨10 * n, ?_⟩
      have : (10 * n) / 10 = n := by omega
      rw [this]
      exact hn.le
    have hev_log_small : ∀ᶠ z : ℕ in atTop, Real.log ((z + 1 : ℕ) : ℝ) ≤ 0.09 * (z : ℝ) := by
      have htend : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hev_r : ∀ᶠ x : ℝ in atTop, Real.log x / x < (0.04 : ℝ) :=
        (tendsto_order.mp htend).2 _ (by norm_num)
      have htend_succ : Tendsto (fun z : ℕ => ((z + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      filter_upwards [htend_succ.eventually hev_r, eventually_ge_atTop 10] with z hz hz10
      have hz1_pos : (0 : ℝ) < ((z + 1 : ℕ) : ℝ) := by positivity
      have h1 : Real.log ((z + 1 : ℕ) : ℝ) < 0.04 * ((z + 1 : ℕ) : ℝ) :=
        (div_lt_iff₀ hz1_pos).mp hz
      have h2 : ((z + 1 : ℕ) : ℝ) ≤ 2 * (z : ℝ) := by
        exact_mod_cast (show z + 1 ≤ 2 * z by omega)
      linarith
    filter_upwards [htend10.eventually hcheb, hev_log_small, eventually_ge_atTop 1000] with
      z hz_cheb hz_log1 hz1000
    have hfloor : ⌊((z / 10 : ℕ) : ℝ)⌋₊ = z / 10 := Nat.floor_natCast _
    rw [hfloor] at hz_cheb
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    -- Lower bound on π(z)
    have hpi_low : 0.6 * ((z : ℝ) / Real.log (z : ℝ)) ≤ (Nat.primeCounting z : ℝ) := by
      have hge := Chebyshev.pi_ge z
      have hnum : 0.6 * (z : ℝ) ≤ (z : ℝ) * Real.log 2 - Real.log ((z + 1 : ℕ) : ℝ) := by
        have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
        nlinarith [hlog2_gt, hz_log1]
      calc 0.6 * ((z : ℝ) / Real.log (z : ℝ))
          = (0.6 * (z : ℝ)) / Real.log (z : ℝ) := by ring
        _ ≤ ((z : ℝ) * Real.log 2 - Real.log ((z + 1 : ℕ) : ℝ)) / Real.log (z : ℝ) := by gcongr
        _ ≤ (Nat.primeCounting z : ℝ) := by simpa [Nat.cast_add, Nat.cast_one] using hge
    -- Upper bound on π(z / 10)
    have hlog10_ge : (1 / 2 : ℝ) * Real.log (z : ℝ) ≤ Real.log ((z / 10 : ℕ) : ℝ) := by
      have hsq_nat : z ≤ (z / 10) ^ 2 := by
        have h1 : 99 ≤ z / 10 := by omega
        have h2 : 10 * (z / 10) + 9 ≥ z := by omega
        nlinarith
      have hsq : (z : ℝ) ≤ ((z / 10 : ℕ) : ℝ) ^ (2 : ℕ) := by exact_mod_cast hsq_nat
      have h1 := Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) hsq
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith
    have hlog10_pos : 0 < Real.log ((z / 10 : ℕ) : ℝ) := by linarith
    have hdiv10_le : ((z / 10 : ℕ) : ℝ) ≤ (z : ℝ) / 10 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
      exact_mod_cast (show (z / 10) * 10 ≤ z by omega)
    have hpi10_high : (Nat.primeCounting (z / 10) : ℝ) ≤ 0.28 * ((z : ℝ) / Real.log (z : ℝ)) := by
      calc (Nat.primeCounting (z / 10) : ℝ)
          ≤ (Real.log 4 + 0.01) * ((z / 10 : ℕ) : ℝ) / Real.log ((z / 10 : ℕ) : ℝ) := hz_cheb
        _ ≤ 1.4 * ((z : ℝ) / 10) / ((1 / 2 : ℝ) * Real.log (z : ℝ)) := by
            have hnum : (Real.log 4 + 0.01) * ((z / 10 : ℕ) : ℝ) ≤ 1.4 * ((z : ℝ) / 10) := by
              have h1 : Real.log 4 + 0.01 ≤ 1.4 := by linarith [hlog4_lt]
              exact mul_le_mul h1 hdiv10_le (by positivity) (by norm_num)
            exact div_le_div₀ (by positivity) hnum (by positivity) hlog10_ge
        _ = 0.28 * ((z : ℝ) / Real.log (z : ℝ)) := by ring
    have hmono : Nat.primeCounting (z / 10) ≤ Nat.primeCounting z :=
      Nat.monotone_primeCounting (Nat.div_le_self z 10)
    rw [Nat.cast_sub hmono]
    have hfrac_pos : 0 < (z : ℝ) / Real.log (z : ℝ) := by positivity
    linarith
  have hall := (hev_size.and (hev_smooth.and (hev_piKz.and hev_diff))).exists
  obtain ⟨z, ⟨h1000, hwz, hN0z⟩, hsm, hpiKz, hdiff⟩ := hall
  exact ⟨z, by omega, hwz, hN0z, hsm, hpiKz, hdiff⟩

/-- **Westzynthius's Theorem** [We31] (cf. `Erdos5.erdos_5.variants.westzynthius`): for every real
$M$, infinitely many indices $n$ satisfy $p_{n+1} - p_n \ge M \log p_n$. -/
public theorem cramer_conjecture.variants.westzynthius (M : ℝ) :
    ∃ᶠ n : ℕ in Filter.atTop,
      M * Real.log (Nat.nth Nat.Prime n : ℝ) ≤ (primeGap n : ℝ) := by
  rw [Filter.frequently_atTop]
  intro N₀
  by_cases hM : M ≤ 0
  · refine ⟨N₀, le_rfl, ?_⟩
    have hp2 : 2 ≤ Nat.nth Nat.Prime N₀ := (Nat.prime_nth_prime N₀).two_le
    have hlog_nonneg : 0 ≤ Real.log (Nat.nth Nat.Prime N₀ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ Nat.nth Nat.Prime N₀ by omega))
    have hprod_le0 : M * Real.log (Nat.nth Nat.Prime N₀ : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hM hlog_nonneg
    exact hprod_le0.trans (Nat.cast_nonneg _)
  push Not at hM
  let K : ℕ := max 1 ⌈3 * M⌉₊
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKM : 3 * M ≤ (K : ℝ) :=
    (Nat.le_ceil (3 * M)).trans (by exact_mod_cast le_max_right 1 ⌈3 * M⌉₊)
  -- Step 1: Fix small-prime cutoff `w` depending only on `K`
  have hε_pos : (0 : ℝ) < 1 / (2000 * (K : ℝ) ^ 2) := by positivity
  obtain ⟨w, hw2, hw_prod⟩ := exists_prod_one_sub_inv_lt hε_pos
  -- Step 2: Choose sufficiently large `z`
  obtain ⟨z, hz110, hw_lt_y, hN0z, hsmooth_bd, hpiKz_bd, hdiff_bd⟩ := exists_large_z K w N₀ hK1
  let y := z / 10
  let L := K * z
  let Q₁ := Nat.primesLE w
  let Q₂ := (Nat.primesLE y).filter (fun p => w < p)
  let Q₃ := (Nat.primesLE z).filter (fun p => y < p)
  -- Uncovered set after setting `a ≡ 0 (mod p)` for all `p ∈ Q₂`
  let U := (Icc 1 L).filter (fun j => ∀ p ∈ Q₂, ¬ (p ∣ j))
  -- Step 3: Bound `|U| ≤ 20 * K^2 * (z / log z)`
  have hU_sub : U ⊆
      ((Icc 1 L).filter (fun j => ∀ p ∈ j.primeFactors, p ≤ w)) ∪
      ((Icc 1 L).filter (fun j => ∃ q ∈ j.primeFactors, y < q)) := by
    intro j hj
    simp only [U, mem_filter] at hj
    by_cases hex : ∃ q ∈ j.primeFactors, y < q
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj.1, hex⟩)
    · push Not at hex
      refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj.1, fun p hp => ?_⟩)
      by_contra hgt
      push Not at hgt
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ j := Nat.dvd_of_mem_primeFactors hp
      have hp_le_y : p ≤ y := hex p hp
      have hpQ₂ : p ∈ Q₂ := Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_le_y, hp_prime⟩, hgt⟩
      exact hj.2 p hpQ₂ hp_dvd
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hU_card : (U.card : ℝ) ≤ 20 * (K : ℝ) ^ 2 * ((z : ℝ) / Real.log (z : ℝ)) := by
    have h1 : U.card ≤ ((Icc 1 L).filter (fun j => ∀ p ∈ j.primeFactors, p ≤ w)).card +
        ((Icc 1 L).filter (fun j => ∃ q ∈ j.primeFactors, y < q)).card :=
      (Finset.card_le_card hU_sub).trans (Finset.card_union_le _ _)
    have h2 : (U.card : ℝ) ≤
        ((Nat.log 2 (K * z) + 1 : ℕ) : ℝ) ^ (Nat.primesLE w).card +
        ((11 * K : ℕ) : ℝ) * (Nat.primeCounting (K * z) : ℝ) := by
      have hsm := card_smooth_le w L
      have hlg := card_large_prime_factor_le K z hz110
      have hsum_nat : U.card ≤ (Nat.log 2 (K * z) + 1) ^ (Nat.primesLE w).card +
          (11 * K) * Nat.primeCounting (K * z) := h1.trans (Nat.add_le_add hsm hlg)
      exact_mod_cast hsum_nat
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hK2_ge1 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    have hfrac_pos : 0 < (z : ℝ) / Real.log (z : ℝ) := by positivity
    have h3 : ((11 * K : ℕ) : ℝ) * (Nat.primeCounting (K * z) : ℝ) ≤
        (33 / 2 : ℝ) * (K : ℝ) ^ 2 * ((z : ℝ) / Real.log (z : ℝ)) := by
      push_cast
      nlinarith [hpiKz_bd]
    nlinarith [hsmooth_bd, h3, h2]
  -- Step 4: Apply greedy covering over `Q₁ = primesLE w`
  have hQ₁_pos : ∀ p ∈ Q₁, 1 ≤ p := fun p hp => (Nat.prime_of_mem_primesLE hp).one_le
  obtain ⟨r₁, hr₁⟩ := exists_greedy_covering U Q₁ hQ₁_pos
  let Urem := U.filter (fun j => ∀ p ∈ Q₁, ¬ (p ∣ (r₁ p + j)))
  -- Step 5: Show `|Urem| ≤ |Q₃|`
  have hQ₃_card : Q₃.card = Nat.primeCounting z - Nat.primeCounting y := by
    have hy_le_z : y ≤ z := Nat.div_le_self z 10
    have hsub : Nat.primesLE y ⊆ Nat.primesLE z := Nat.primesLE_mono hy_le_z
    have heq : Q₃ = Nat.primesLE z \ Nat.primesLE y := by
      ext p
      rw [Finset.mem_sdiff]
      simp only [Q₃, Finset.mem_filter, Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨hpz, hpp⟩, hpy⟩
        exact ⟨⟨hpz, hpp⟩, fun h => by omega⟩
      · rintro ⟨⟨hpz, hpp⟩, hnot⟩
        refine ⟨⟨hpz, hpp⟩, ?_⟩
        by_contra hle
        exact hnot ⟨by omega, hpp⟩
    rw [heq, Finset.card_sdiff_of_subset hsub,
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  have hUrem_le_Q₃ : Urem.card ≤ Q₃.card := by
    have hreal : (Urem.card : ℝ) ≤ (Q₃.card : ℝ) := by
      have hfrac_pos : 0 < (z : ℝ) / Real.log (z : ℝ) := by positivity
      have hK2_pos : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
      have hprod_nonneg : 0 ≤ ∏ p ∈ Q₁, (1 - (p : ℝ)⁻¹) := by
        refine Finset.prod_nonneg fun p hp => ?_
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
        have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
        linarith
      calc (Urem.card : ℝ)
          ≤ (U.card : ℝ) * ∏ p ∈ Q₁, (1 - (p : ℝ)⁻¹) := hr₁
        _ ≤ (20 * (K : ℝ) ^ 2 * ((z : ℝ) / Real.log (z : ℝ))) *
              (1 / (2000 * (K : ℝ) ^ 2)) :=
            mul_le_mul hU_card hw_prod.le hprod_nonneg (by positivity)
        _ = (1 / 100 : ℝ) * ((z : ℝ) / Real.log (z : ℝ)) := by
            field_simp [hK2_pos.ne']
            ring
        _ ≤ (1 / 4 : ℝ) * ((z : ℝ) / Real.log (z : ℝ)) := by nlinarith
        _ ≤ ((Nat.primeCounting z - Nat.primeCounting y : ℕ) : ℝ) := hdiff_bd
        _ = (Q₃.card : ℝ) := by rw [hQ₃_card]
    exact_mod_cast hreal
  -- Step 6: Injectively match `Urem` into `Q₃`
  obtain ⟨Q₃', hQ₃'_sub, hQ₃'_card⟩ := Finset.exists_subset_card_eq hUrem_le_Q₃
  let e : Urem ≃ Q₃' := Fintype.equivOfCardEq (by simp [hQ₃'_card])
  -- Define residue target `r : ℕ → ℕ` for every `p ∈ primesLE z`
  let r : ℕ → ℕ := fun p =>
    if p ≤ w then r₁ p
    else if p ≤ y then 0
    else if h : p ∈ Q₃' then (p - (e.symm ⟨p, h⟩).1 % p) % p
    else 0
  -- Step 7: Solve congruences via CRT on `primesLE z`
  have hs_ne0 : ∀ p ∈ Nat.primesLE z, p ≠ 0 := fun p hp => (Nat.prime_of_mem_primesLE hp).ne_zero
  have hpp : Set.Pairwise (Nat.primesLE z : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq)).mpr hpq
  let crt := Nat.chineseRemainderOfFinset r id (Nat.primesLE z) hs_ne0 hpp
  let P := primorial z
  have hcrt_lt : crt.1 < P := by
    simpa [P, primorial_eq_prod_primesLE] using
      Nat.chineseRemainderOfFinset_lt_prod r id (t := Nat.primesLE z) hs_ne0 hpp
  let a := crt.1 + P
  have ha_ge : P ≤ a := Nat.le_add_left P crt.1
  have ha_lt : a < 2 * P := by omega
  have ha_mod : ∀ p ∈ Nat.primesLE z, a ≡ r p [MOD p] := by
    intro p hp
    have hpP : p ∣ P := (Nat.prime_of_mem_primesLE hp).dvd_primorial_iff.mpr
      (Nat.le_of_mem_primesLE hp)
    have h0 : P ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpP
    simpa [a] using (crt.2 p hp).add h0
  -- Step 8: Show `a + j` is composite for every `j ∈ Icc 1 L`
  have hcomp : ∀ j ∈ Icc 1 L, ¬ (a + j).Prime := by
    intro j hj
    have hj_pos : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hex_p : ∃ p ∈ Nat.primesLE z, p ∣ (a + j) := by
      by_cases hjU : j ∈ U
      · by_cases hjUrem : j ∈ Urem
        · let p := (e ⟨j, hjUrem⟩).1
          have hpQ₃' : p ∈ Q₃' := (e ⟨j, hjUrem⟩).2
          have hpQ₃ : p ∈ Q₃ := hQ₃'_sub hpQ₃'
          have hp_mem : p ∈ Nat.primesLE z := (Finset.mem_filter.mp hpQ₃).1
          have hp_gt_y : y < p := (Finset.mem_filter.mp hpQ₃).2
          have hp_gt_w : w < p := lt_trans hw_lt_y hp_gt_y
          have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp_mem
          have hrp : r p = (p - j % p) % p := by
            simp only [r, not_le.mpr hp_gt_w, not_le.mpr hp_gt_y, ↓reduceIte, dif_pos hpQ₃']
            have hsym : (e.symm ⟨p, hpQ₃'⟩).1 = j := by
              have : e.symm (e ⟨j, hjUrem⟩) = ⟨j, hjUrem⟩ := e.symm_apply_apply _
              exact congrArg Subtype.val this
            rw [hsym]
          have hdvd_r : p ∣ (r p + j) := by
            rw [hrp]
            have hp_pos : 0 < p := hp_prime.pos
            have hmod : j % p < p := Nat.mod_lt j hp_pos
            have hdiv : p * (j / p) + j % p = j := Nat.div_add_mod j p
            by_cases h0 : j % p = 0
            · simp only [h0, Nat.sub_zero, Nat.mod_self, zero_add]
              exact Nat.dvd_of_mod_eq_zero h0
            · rw [Nat.mod_eq_of_lt (by omega)]
              have hmul : p * (j / p + 1) = p * (j / p) + p := by ring
              exact ⟨j / p + 1, by omega⟩
          have hmod_aj : a + j ≡ r p + j [MOD p] := (ha_mod p hp_mem).add_right j
          exact ⟨p, hp_mem, (Nat.ModEq.dvd_iff hmod_aj dvd_rfl).mpr hdvd_r⟩
        · have hnot : ¬ ∀ p ∈ Q₁, ¬ (p ∣ (r₁ p + j)) := fun h =>
            hjUrem (Finset.mem_filter.mpr ⟨hjU, h⟩)
          push Not at hnot
          obtain ⟨p, hpQ₁, hp_dvd⟩ := hnot
          have hp_le_w : p ≤ w := Nat.le_of_mem_primesLE hpQ₁
          have hp_mem : p ∈ Nat.primesLE z := Nat.primesLE_mono (by omega) hpQ₁
          have hrp : r p = r₁ p := by simp only [r, hp_le_w, ↓reduceIte]
          have hmod_aj : a + j ≡ r₁ p + j [MOD p] := by
            rw [← hrp]; exact (ha_mod p hp_mem).add_right j
          exact ⟨p, hp_mem, (Nat.ModEq.dvd_iff hmod_aj dvd_rfl).mpr hp_dvd⟩
      · have hnot : ¬ ∀ p ∈ Q₂, ¬ (p ∣ j) := fun h => hjU (Finset.mem_filter.mpr ⟨hj, h⟩)
        push Not at hnot
        obtain ⟨p, hpQ₂, hp_dvd⟩ := hnot
        have hp_le_y : p ≤ y := Nat.le_of_mem_primesLE (Finset.mem_filter.mp hpQ₂).1
        have hp_gt_w : w < p := (Finset.mem_filter.mp hpQ₂).2
        have hp_mem : p ∈ Nat.primesLE z :=
          Nat.primesLE_mono (Nat.div_le_self z 10) (Finset.mem_filter.mp hpQ₂).1
        have hrp : r p = 0 := by
          simp only [r, not_le.mpr hp_gt_w, hp_le_y, ↓reduceIte]
        have hmod_aj : a + j ≡ 0 + j [MOD p] := by
          rw [← hrp]; exact (ha_mod p hp_mem).add_right j
        exact ⟨p, hp_mem, (Nat.ModEq.dvd_iff hmod_aj dvd_rfl).mpr (by simpa using hp_dvd)⟩
    obtain ⟨p, hp_mem, hp_dvd⟩ := hex_p
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp_mem
    have hp_lt : p < a + j := by
      have h1 : p ≤ z := Nat.le_of_mem_primesLE hp_mem
      have h2 : z ≤ P := le_primorial_self
      omega
    intro hprime
    rcases hprime.eq_one_or_self_of_dvd p hp_dvd with h1 | hself
    · exact hp_prime.ne_one h1
    · omega
  -- Step 9: Extract prime index `n` with `p_n ≤ a < a + L < p_{n+1}` and `n ≥ N₀`
  let m := Nat.count Nat.Prime (a + 1)
  have hm_gt : N₀ + 1 < m := by
    have hle : Nat.nth Nat.Prime (N₀ + 1) < a + 1 := by
      have hzP : z ≤ P := le_primorial_self
      omega
    have hcount_nth : Nat.count Nat.Prime (Nat.nth Nat.Prime (N₀ + 1)) = N₀ + 1 :=
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (N₀ + 1)
    have hstep : Nat.count Nat.Prime (Nat.nth Nat.Prime (N₀ + 1) + 1) = N₀ + 2 := by
      rw [Nat.count_succ, if_pos (Nat.prime_nth_prime (N₀ + 1)), hcount_nth]
    have hmono : Nat.count Nat.Prime (Nat.nth Nat.Prime (N₀ + 1) + 1) ≤ Nat.count Nat.Prime (a + 1) :=
      Nat.count_monotone Nat.Prime (by omega)
    omega
  let n := m - 1
  have hn_ge : N₀ ≤ n := by omega
  have hmn : n + 1 = m := by omega
  have hpn_le : Nat.nth Nat.Prime n ≤ a := by
    have hlt : Nat.nth Nat.Prime n < a + 1 := Nat.nth_lt_of_lt_count (by omega)
    omega
  have hpn1_gt : a < Nat.nth Nat.Prime (n + 1) := by
    have hge : a + 1 ≤ Nat.nth Nat.Prime (n + 1) := by
      rw [hmn]
      exact Nat.le_nth_count Nat.infinite_setOfPred_prime (a + 1)
    omega
  have hpn1_gt_L : a + L < Nat.nth Nat.Prime (n + 1) := by
    by_contra hle
    push Not at hle
    let j := Nat.nth Nat.Prime (n + 1) - a
    have hj_mem : j ∈ Icc 1 L := by
      rw [Finset.mem_Icc]
      omega
    have haj : a + j = Nat.nth Nat.Prime (n + 1) := by omega
    exact hcomp j hj_mem (haj ▸ Nat.prime_nth_prime (n + 1))
  have hgap_ge : L ≤ primeGap n := by
    unfold primeGap
    omega
  -- Step 10: Verify `M * log (p_n) ≤ primeGap n`
  refine ⟨n, hn_ge, ?_⟩
  have hpn_pos : (0 : ℝ) < (Nat.nth Nat.Prime n : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime n).pos
  have hlog_pn_le : Real.log (Nat.nth Nat.Prime n : ℝ) ≤ 3 * (z : ℝ) := by
    have ha_le_pow : Nat.nth Nat.Prime n ≤ 2 * 4 ^ z := by
      have hP4 : P ≤ 4 ^ z := primorial_le_four_pow z
      omega
    have hle_real : (Nat.nth Nat.Prime n : ℝ) ≤ 2 * (4 : ℝ) ^ z := by exact_mod_cast ha_le_pow
    have h1 := Real.log_le_log hpn_pos hle_real
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have hlog4 : Real.log 4 < 1.4 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have hz_ge1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
    nlinarith [Real.log_two_lt_d9]
  have hgap_real : (L : ℝ) ≤ (primeGap n : ℝ) := by exact_mod_cast hgap_ge
  have hL_eq : (L : ℝ) = (K : ℝ) * (z : ℝ) := by push_cast [L]; rfl
  nlinarith [hlog_pn_le, hKM, hgap_real, hL_eq]

end CramerConjecture
