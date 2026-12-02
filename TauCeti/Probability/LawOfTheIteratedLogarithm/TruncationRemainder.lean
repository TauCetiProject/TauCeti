/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.TruncationResidual
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The unbounded parts in the Hartman–Wintner law

Let `X k` be identically distributed real random variables with `E[X 0 ^ 2] < ∞`, fix `η > 0`,
and truncate `X k` at the level `η * √(k / log (log k))` with
`TauCeti.Probability.centeredTruncation`. The truncated variables are bounded by
`2 * η * √(k / log (log k))`, which is the setting of Kolmogorov's exponential bounds. This
file shows that the residuals `X k - E[X k] - centeredTruncation (X k) P (η * √(k / log (log k)))`
do not affect the law of the iterated logarithm: almost surely their partial sums are
`o(√(n * log (log n)))`.

The proof applies `TauCeti.Probability.ae_tendsto_inv_smul_sum_sub_integral_sub_centeredTruncation`
with the scale `d k = √(k * log (log k))`. Its hypothesis, that `(d (k + 1))⁻¹` is at most a
multiple of the increment of the levels, is the discrete form of the identity
`d/dx (η * √(x / log (log x))) ~ η / (2 * √(x * log (log x)))`; it is checked here with the
bound `log (log (x + 1)) - log (log x) ≤ 1 / (x * log x)`.

## Main result

* `TauCeti.Probability.ae_tendsto_sum_sub_integral_sub_centeredTruncation_div_sqrt_mul_log_log`.

## References

* P. Hartman and A. Wintner, *On the law of the iterated logarithm*, American Journal of
  Mathematics 63 (1941).
* R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019), Theorem 8.5.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology NNReal

namespace TauCeti.Probability

/-- The increment of `log ∘ log` over `[x, x + 1]` is at most `1 / (x * log x)`. -/
private theorem log_log_add_one_sub_log_log_le {x : ℝ} (hx : 1 < x) :
    log (log (x + 1)) - log (log x) ≤ 1 / (x * log x) := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < log x := log_pos hx
  have hl1 : 0 < log (x + 1) := log_pos (by linarith)
  have h1 : log (x + 1) - log x ≤ 1 / x := by
    rw [← log_div (by linarith) hx0.ne']
    refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    field_simp
    ring
  rw [← log_div hl1.ne' hl.ne']
  refine (log_le_sub_one_of_pos (div_pos hl1 hl)).trans ?_
  rw [div_sub_one hl.ne', ← div_div]
  exact div_le_div_of_nonneg_right h1 hl.le

/-- The reciprocal of `√((x + 1) * L')` is at most four times the increment of
`√(x / L)` to `√((x + 1) / L')`, provided `0 < L ≤ L'` and `2 * x * (L' - L) ≤ L`. -/
private theorem inv_sqrt_mul_le_four_mul_sqrt_div_sub {x L L' : ℝ} (hx : 0 ≤ x) (hL : 0 < L)
    (hLL : L ≤ L') (h : 2 * x * (L' - L) ≤ L) :
    (√((x + 1) * L'))⁻¹ ≤ 4 * (√((x + 1) / L') - √(x / L)) := by
  have hL' : 0 < L' := hL.trans_le hLL
  set a := √(x / L)
  set b := √((x + 1) / L')
  have ha2 : a ^ 2 = x / L := sq_sqrt (by positivity)
  have hb2 : b ^ 2 = (x + 1) / L' := sq_sqrt (by positivity)
  have hgap : 1 / (2 * L') ≤ (x + 1) / L' - x / L := by
    rw [div_sub_div _ _ hL'.ne' hL.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hab : a ≤ b := sqrt_le_sqrt (by linarith [one_div_pos.mpr (mul_pos two_pos hL')])
  have hd : √((x + 1) * L') = L' * b := by
    rw [show (x + 1) * L' = L' ^ 2 * ((x + 1) / L') by field_simp, sqrt_mul (sq_nonneg _),
      sqrt_sq hL'.le]
  have h2 : 1 ≤ 2 * L' * (b ^ 2 - a ^ 2) := by
    rw [ha2, hb2]
    have := mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ 2 * L')
    rwa [mul_one_div_cancel (by positivity)] at this
  have h3 : b ^ 2 - a ^ 2 ≤ 2 * b * (b - a) := by nlinarith [sqrt_nonneg (x / L)]
  rw [hd, inv_eq_one_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * L')]

/-- Eventually, `(√((k + 1) * log (log (k + 1))))⁻¹` is at most four times the increment of
`√(k / log (log k))` from `k` to `k + 1`. -/
private theorem eventually_inv_sqrt_mul_log_log_le :
    ∀ᶠ k : ℕ in atTop, (√(((k : ℝ) + 1) * log (log ((k : ℝ) + 1))))⁻¹ ≤
      4 * (√(((k : ℝ) + 1) / log (log ((k : ℝ) + 1))) - √((k : ℝ) / log (log k))) := by
  have hlog : Tendsto (fun k : ℕ ↦ log (k : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hprod := (tendsto_log_atTop.comp hlog).atTop_mul_atTop₀ hlog
  filter_upwards [hlog.eventually_gt_atTop 1, hprod.eventually_ge_atTop 2,
    eventually_ge_atTop 2] with k hk1 hk2 hk
  have hx : 1 < (k : ℝ) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set x : ℝ := (k : ℝ)
  have hl : 0 < log x := log_pos hx
  have hL : 0 < log (log x) := log_pos hk1
  have hLL : log (log x) ≤ log (log (x + 1)) :=
    log_le_log hl (log_le_log (by linarith) (by linarith))
  refine inv_sqrt_mul_le_four_mul_sqrt_div_sub (by linarith) hL hLL ?_
  have hinc : x * (log (log (x + 1)) - log (log x)) ≤ 1 / log x := by
    calc x * (log (log (x + 1)) - log (log x)) ≤ x * (1 / (x * log x)) :=
          mul_le_mul_of_nonneg_left (log_log_add_one_sub_log_log_le hx) (by linarith)
      _ = 1 / log x := by field_simp
  have hk2' : 2 ≤ log (log x) * log x := hk2
  have : 1 / log x ≤ log (log x) / 2 := by
    rw [div_le_div_iff₀ hl two_pos]
    linarith
  linarith

/-- The scale `√(k * log (log k))` is monotone on `ℕ`: it is `0` for `k ≤ 2`, where
`k * log (log k) ≤ 0`, and increasing from there on. -/
private theorem monotone_sqrt_mul_log_log : Monotone fun k : ℕ ↦ √(k * log (log k)) := by
  intro m n hmn
  dsimp only
  rcases le_or_gt ((m : ℝ) * log (log m)) 0 with h | h
  · rw [sqrt_eq_zero'.mpr h]
    exact sqrt_nonneg _
  have hm : (m : ℝ) ≠ 0 := by
    rintro hm
    rw [hm, zero_mul] at h
    exact lt_irrefl _ h
  have hLm : 0 < log (log (m : ℝ)) := pos_of_mul_pos_right h (Nat.cast_nonneg m)
  have hlm : 0 < log (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr
      (Nat.cast_ne_zero.mp hm))
    refine lt_of_le_of_ne (log_nonneg hm1) fun h0 ↦ ?_
    rw [← h0, log_zero] at hLm
    exact lt_irrefl _ hLm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  refine sqrt_le_sqrt (mul_le_mul hmn' ?_ hLm.le (Nat.cast_nonneg n))
  exact log_le_log hlm (log_le_log (lt_of_le_of_ne (Nat.cast_nonneg m) (Ne.symm hm)) hmn')

/-- The scale `√(k * log (log k))` tends to infinity. -/
private theorem tendsto_sqrt_mul_log_log :
    Tendsto (fun k : ℕ ↦ √(k * log (log k))) atTop atTop := by
  have hlog : Tendsto (fun k : ℕ ↦ log (k : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ (tendsto_log_atTop.comp hlog))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The unbounded parts in the Hartman–Wintner law are negligible.** Let `X k` be identically
distributed with `E[X 0 ^ 2] < ∞` and let `η > 0`. Truncating `X k` at the level
`η * √(k / log (log k))`, almost surely the partial sums of the residuals
`X k - E[X k] - centeredTruncation (X k) P (η * √(k / log (log k)))` are
`o(√(n * log (log n)))`. No independence is assumed. -/
theorem ae_tendsto_sum_sub_integral_sub_centeredTruncation_div_sqrt_mul_log_log
    {X : ℕ → Ω → ℝ} (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX : MemLp (X 0) 2 P)
    {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (X k ω - ∫ y, X k y ∂P -
      centeredTruncation (X k) P (η * √(k / log (log k))).toNNReal ω)) /
        √(n * log (log n))) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventually_inv_sqrt_mul_log_log_le
  have h := ae_tendsto_inv_smul_sum_sub_integral_sub_centeredTruncation hident hX
    (r := fun k : ℕ ↦ (η * √(k / log (log k))).toNNReal) monotone_sqrt_mul_log_log
    tendsto_sqrt_mul_log_log (A := 4 / η) (N := N) (by positivity)
    fun k hk ↦ by
      rw [coe_toNNReal _ (by positivity), coe_toNNReal _ (by positivity), ← mul_sub,
        ← mul_assoc, div_mul_cancel₀ _ hη.ne']
      push_cast
      exact hN k hk
  simpa only [smul_eq_mul, inv_mul_eq_div] using h

end TauCeti.Probability
