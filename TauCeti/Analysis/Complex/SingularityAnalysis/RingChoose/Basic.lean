/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.RingTheory.Binomial

/-!
# The coefficients of `(1 - z) ^ (-α)`: leading term

The `n`-th Taylor coefficient of `(1 - z) ^ (-α)` at `0` is the generalized binomial coefficient
`Ring.choose (α + n - 1) n = α (α + 1) ⋯ (α + n - 1) / n!`
(`Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero`). These coefficients are the
comparison scale of singularity analysis: the transfer theorems compare a generating function
with `(1 - z) ^ (-α)` near its dominant singularity, and read off the asymptotics of its
coefficients from those of `(1 - z) ^ (-α)`.

For every complex `α`, Euler's limit formula in Pochhammer form
(`Complex.tendsto_ascPochhammer_eval_div_natCast_cpow_mul_factorial`) gives the leading term
`Ring.choose (α + n - 1) n ∼ n ^ (α - 1) / Γ(α)` as `n → ∞` (Flajolet–Sedgewick, Theorem VI.1).
Here `(Γ α)⁻¹` is Lean's reciprocal of `Complex.Gamma`, which vanishes at `α = 0, -1, -2, …`,
where both sides are `0` for large `n`.

## Main results

* `Complex.tendsto_ringChoose_add_sub_one_div_cpow`:
  `Ring.choose (α + n - 1) n / n ^ (α - 1) → 1/Γ(α)`. For real exponents
  `Real.tendsto_multichoose_div_rpow` is the same limit in `ℝ`.
* `Complex.isEquivalent_ringChoose_add_sub_one`:
  `Ring.choose (α + n - 1) n ∼ n ^ (α - 1) / Γ(α)`.
* `Complex.ringChoose_add_sub_one_div_cpow_succ` relates consecutive normalized coefficients
  when `n ≠ 0`.
* `Complex.isBigO_ringChoose_add_sub_one`: `Ring.choose (α + n - 1) n = O(n ^ (Re α - 1))`.
* `TauCeti.hasSum_multichoose_neg_mul_pow_of_norm_le_one`: for `Re α > 0`, the Taylor series of
  `(1 - z) ^ α` at `0` converges to it on the closed unit disc;
  `TauCeti.hasSum_multichoose_neg_mul_pow_of_abs_le_one` is the real form, on `[-1, 1]`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem VI.1, p. 381.
* R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*, 2nd ed.,
  Cambridge University Press, 2024, Lemma 3.10, p. 68.
-/

public section

open Asymptotics Complex Filter
open scoped Nat Topology

namespace TauCeti

/-- The Taylor coefficients of `(1 - z) ^ (-α)`, normalized by `n ^ (α - 1)`, tend to
`1/Γ(α)`, for every complex `α`. -/
theorem _root_.Complex.tendsto_ringChoose_add_sub_one_div_cpow (α : ℂ) :
    Tendsto (fun n : ℕ ↦ Ring.choose (α + n - 1) n / (n : ℂ) ^ (α - 1)) atTop
      (𝓝 (Gamma α)⁻¹) := by
  refine (tendsto_ascPochhammer_eval_div_natCast_cpow_mul_factorial α).congr fun n ↦ ?_
  rw [← Ring.multichoose_eq, Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer,
    inv_mul_eq_div, div_div, mul_comm]

/-- For real `a`, the coefficients `Ring.multichoose a n` of `(1 - x) ^ (-a)`, normalized by
`n ^ (a - 1)`, tend to `1/Γ(a)`. At `a = 0, -1, -2, …` the limit is `0`, by the convention
`Γ(a) = 0`. -/
theorem _root_.Real.tendsto_multichoose_div_rpow (a : ℝ) :
    Tendsto (fun n : ℕ ↦ Ring.multichoose a n / (n : ℝ) ^ (a - 1)) atTop
      (𝓝 (Real.Gamma a)⁻¹) := by
  have h := tendsto_ringChoose_add_sub_one_div_cpow a
  simp only [← Ring.multichoose_eq] at h
  refine Filter.tendsto_ofReal_iff.mp ?_
  push_cast [ofReal_cpow (Nat.cast_nonneg _), ← Gamma_ofReal]
  exact h

/-- **Leading term of the coefficients of `(1 - z) ^ (-α)`**:
`Ring.choose (α + n - 1) n ∼ n ^ (α - 1) / Γ(α)` for every complex `α`. At
`α = 0, -1, -2, …` both sides vanish for large `n`. -/
theorem _root_.Complex.isEquivalent_ringChoose_add_sub_one (α : ℂ) :
    (fun n : ℕ ↦ Ring.choose (α + n - 1) n) ~[atTop]
      fun n ↦ (n : ℂ) ^ (α - 1) * (Gamma α)⁻¹ := by
  have hlim := tendsto_ringChoose_add_sub_one_div_cpow α
  by_cases hΓ : (Gamma α)⁻¹ = 0
  · -- At a pole of `Γ` the normalized coefficients are eventually `0`.
    refine (IsEquivalent.refl (u := fun n : ℕ ↦ (n : ℂ) ^ (α - 1) * (Gamma α)⁻¹)).congr_left ?_
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, α = -k := by
      by_contra h
      push Not at h
      exact Gamma_ne_zero h (inv_eq_zero.1 hΓ)
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [hΓ, mul_zero, ← Ring.multichoose_eq,
      Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer,
      ascPochhammer_eval_neg_natCast_of_lt hn, mul_zero]
  · refine isEquivalent_of_tendsto_one ?_
    have := hlim.div_const (Gamma α)⁻¹
    rw [div_self hΓ] at this
    refine this.congr' ?_
    exact Eventually.of_forall fun n ↦ by simp only [Pi.div_apply, div_div]

/-- The recurrence for consecutive normalized coefficients of `(1 - z) ^ (-α)`:
`vₙ₊₁ = vₙ (1 + 1/n) ^ (-α) (1 + α/n)` for `vₙ = Ring.choose (α + n - 1) n / n ^ (α - 1)`
and `n ≠ 0`. -/
theorem _root_.Complex.ringChoose_add_sub_one_div_cpow_succ (α : ℂ) {n : ℕ} (hn : n ≠ 0) :
    Ring.choose (α + (n + 1 : ℕ) - 1) (n + 1) / ((n + 1 : ℕ) : ℂ) ^ (α - 1) =
      Ring.choose (α + n - 1) n / (n : ℂ) ^ (α - 1) *
        ((1 + (n : ℂ)⁻¹) ^ (-α) * (1 + α * (n : ℂ)⁻¹)) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hrec := Ring.add_one_nsmul_multichoose_add_one α n
  rw [nsmul_eq_mul, Ring.multichoose_eq, Ring.multichoose_eq] at hrec
  -- Split `(n + 1) ^ (α - 1) = n ^ (α - 1) (1 + 1/n) ^ (α - 1)` over the positive reals.
  have hsplit : ((n + 1 : ℕ) : ℂ) ^ (α - 1) = (n : ℂ) ^ (α - 1) * (1 + (n : ℂ)⁻¹) ^ (α - 1) := by
    have h := ofReal_mul_cpow (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (1 + (n : ℂ)⁻¹) (α - 1)
    simp only [ofReal_natCast] at h
    push_cast
    rw [← h, mul_add, mul_one, mul_inv_cancel₀ hn']
  have hpos : (1 + (n : ℂ)⁻¹) ≠ 0 := by
    have h : ((1 + (n : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + (n : ℝ)⁻¹).ne'
    simpa using h
  have hcpow : (n : ℂ) ^ (α - 1) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hn')
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hc : Ring.choose (α + (n + 1 : ℕ) - 1) (n + 1) =
      Ring.choose (α + n - 1) n * (α + n) / (n + 1) := by
    rw [eq_div_iff hn1, ← hrec]; push_cast; ring
  rw [hc, hsplit, cpow_sub _ _ hpos, cpow_one, cpow_neg]
  field_simp
  ring

/-- The coefficients of `(1 - z) ^ (-α)` are `O(n ^ (Re α - 1))`. -/
theorem _root_.Complex.isBigO_ringChoose_add_sub_one (α : ℂ) :
    (fun n : ℕ ↦ Ring.choose (α + n - 1) n) =O[atTop] fun n ↦ (n : ℝ) ^ (α.re - 1) := by
  refine (isEquivalent_ringChoose_add_sub_one α).isBigO.trans (IsBigO.of_bound ‖(Gamma α)⁻¹‖ ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [norm_mul, norm_natCast_cpow_of_pos hn, Real.norm_of_nonneg (by positivity), sub_re, one_re,
    mul_comm]

/-- For `Re α > 0` the coefficients of `(1 - z) ^ α` are absolutely summable. -/
theorem summable_norm_multichoose_neg {α : ℂ} (hα : 0 < α.re) :
    Summable fun n : ℕ ↦ ‖Ring.multichoose (-α) n‖ := by
  have h : Summable fun n : ℕ ↦ (n : ℝ) ^ ((-α).re - 1) :=
    Real.summable_nat_rpow.2 (by rw [neg_re]; linarith)
  simpa only [Ring.multichoose_eq] using
    (summable_of_isBigO_nat h (isBigO_ringChoose_add_sub_one (-α))).norm

/-- **The binomial series on the closed disc.** For `Re α > 0`, the Taylor series of `(1 - z) ^ α`
at `0` converges to it for every `z` with `‖z‖ ≤ 1`. The condition on `α` is there for the boundary:
for `α = -1` the series at `z = 1` is `1 + 1 + ⋯`. -/
theorem hasSum_multichoose_neg_mul_pow_of_norm_le_one {α z : ℂ} (hα : 0 < α.re) (hz : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ Ring.multichoose (-α) n * z ^ n) ((1 - z) ^ α) := by
  have hbound (n : ℕ) (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
      ‖Ring.multichoose (-α) n * w ^ n‖ ≤ ‖Ring.multichoose (-α) n‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg w) (mem_closedBall_zero_iff.1 hw))
  have hz' : z ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz
  -- Both sides are continuous on the closed disc and agree on the open disc.
  have heq : Set.EqOn (fun w ↦ ∑' n : ℕ, Ring.multichoose (-α) n * w ^ n) (fun w ↦ (1 - w) ^ α)
      (Metric.closedBall 0 1) := by
    refine Set.EqOn.of_subset_closure (s := Metric.ball 0 1) (fun w hw ↦ ?_)
      (continuousOn_tsum (fun n ↦ by fun_prop) (summable_norm_multichoose_neg hα) hbound)
      (fun w hw ↦ ?_) Metric.ball_subset_closedBall (closure_ball (0 : ℂ) one_ne_zero).ge
    · simpa using (hasSum_multichoose_mul_pow_cpow_neg_of_norm_lt_one (r := -α)
        (mem_ball_zero_iff.1 hw)).tsum_eq
    · have hre : 0 ≤ (1 - w).re := by
        rw [sub_re, one_re, sub_nonneg]
        exact (re_le_norm w).trans (mem_closedBall_zero_iff.1 hw)
      exact ((continuousAt_cpow_const_of_re_pos (.inl hre) hα).comp
        (f := fun w : ℂ ↦ 1 - w) (by fun_prop)).continuousWithinAt
  have hs : Summable fun n : ℕ ↦ Ring.multichoose (-α) n * z ^ n :=
    .of_norm_bounded (summable_norm_multichoose_neg hα) fun n ↦ hbound n z hz'
  simpa only [heq hz'] using hs.hasSum

/-- **The binomial series on `[-1, 1]`.** For real `a > 0`, the Taylor series of `(1 - x) ^ a` at
`0` converges to it for every real `x` with `|x| ≤ 1`. -/
theorem hasSum_multichoose_neg_mul_pow_of_abs_le_one {a x : ℝ} (ha : 0 < a) (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ ↦ Ring.multichoose (-a) n * x ^ n) ((1 - x) ^ a) := by
  have h := hasSum_multichoose_neg_mul_pow_of_norm_le_one (α := a) (z := x) (by simpa using ha)
    (by simpa using hx)
  simp only [← ofReal_neg, ← ofReal_multichoose] at h
  rw [← hasSum_ofReal, ofReal_cpow (by linarith [(abs_le.1 hx).2])]
  simpa using h

end TauCeti
