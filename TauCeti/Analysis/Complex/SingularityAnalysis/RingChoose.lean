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
import TauCeti.Analysis.Asymptotics.Sum.Telescoping
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.RingTheory.Binomial

/-!
# The coefficients of `(1 - z) ^ (-α)`: leading term and first-order rate

The `n`-th Taylor coefficient of `(1 - z) ^ (-α)` at `0` is the generalized binomial coefficient
`Ring.choose (α + n - 1) n = α (α + 1) ⋯ (α + n - 1) / n!`
(`Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero`). These coefficients are the
comparison scale of singularity analysis: the transfer theorems compare a generating function
with `(1 - z) ^ (-α)` near its dominant singularity, and read off the asymptotics of its
coefficients from those of `(1 - z) ^ (-α)`.

This file proves, for every complex `α`, that
`Ring.choose (α + n - 1) n = n ^ (α - 1) / Γ(α) + O(n ^ (Re α - 2))`
as `n → ∞`, the first term of the expansion of Flajolet–Sedgewick, Theorem VI.1. In particular
`Ring.choose (α + n - 1) n ∼ n ^ (α - 1) / Γ(α)`. Here `(Γ α)⁻¹` is Lean's reciprocal of
`Complex.Gamma`, which vanishes at `α = 0, -1, -2, …`, where both sides are `0` for large `n`.

The leading term is Euler's limit formula in Pochhammer form
(`Complex.tendsto_ascPochhammer_eval_div_natCast_cpow_mul_factorial`). For the rate, the
normalized coefficients `vₙ = Ring.choose (α + n - 1) n / n ^ (α - 1)` satisfy
`vₙ₊₁ = vₙ (1 + 1/n) ^ (-α) (1 + α/n)`, and the binomial series shows that the last two factors
are `1 + O(n⁻²)`. Summing the increments, `vₙ - 1/Γ(α) = O(n⁻¹)`
(`TauCeti.isBigO_sub_of_tendsto_of_isBigO_succ_sub`).

## Main results

* `TauCeti.tendsto_ringChoose_add_sub_one_div_cpow`:
  `Ring.choose (α + n - 1) n / n ^ (α - 1) → 1/Γ(α)`.
* `TauCeti.isEquivalent_ringChoose_add_sub_one`:
  `Ring.choose (α + n - 1) n ∼ n ^ (α - 1) / Γ(α)`.
* `TauCeti.isBigO_ringChoose_add_sub_one_sub`:
  `Ring.choose (α + n - 1) n - n ^ (α - 1) / Γ(α) = O(n ^ (Re α - 2))`.
* `TauCeti.isBigO_ringChoose_add_sub_one`: `Ring.choose (α + n - 1) n = O(n ^ (Re α - 1))`.
* `TauCeti.hasSum_multichoose_neg_mul_pow_of_norm_le_one`: for `Re α > 0`, the Taylor series of
  `(1 - z) ^ α` at `0` converges to it on the closed unit disc.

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
theorem tendsto_ringChoose_add_sub_one_div_cpow (α : ℂ) :
    Tendsto (fun n : ℕ ↦ Ring.choose (α + n - 1) n / (n : ℂ) ^ (α - 1)) atTop
      (𝓝 (Gamma α)⁻¹) := by
  refine (tendsto_ascPochhammer_eval_div_natCast_cpow_mul_factorial α).congr fun n ↦ ?_
  rw [← Ring.multichoose_eq, Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer,
    inv_mul_eq_div, div_div, mul_comm]

/-- **Leading term of the coefficients of `(1 - z) ^ (-α)`**:
`Ring.choose (α + n - 1) n ∼ n ^ (α - 1) / Γ(α)` for every complex `α`. At
`α = 0, -1, -2, …` both sides vanish for large `n`. -/
theorem isEquivalent_ringChoose_add_sub_one (α : ℂ) :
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

/-- The ratio of consecutive normalized coefficients of `(1 - z) ^ (-α)`:
`vₙ₊₁ = vₙ (1 + 1/n) ^ (-α) (1 + α/n)` for `vₙ = Ring.choose (α + n - 1) n / n ^ (α - 1)`
and `n ≠ 0`. -/
private theorem ringChoose_div_cpow_succ (α : ℂ) {n : ℕ} (hn : n ≠ 0) :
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

/-- **First-order rate for the coefficients of `(1 - z) ^ (-α)`**: for every complex `α`,
`Ring.choose (α + n - 1) n = n ^ (α - 1) / Γ(α) + O(n ^ (Re α - 2))`. -/
theorem isBigO_ringChoose_add_sub_one_sub (α : ℂ) :
    (fun n : ℕ ↦ Ring.choose (α + n - 1) n - (n : ℂ) ^ (α - 1) * (Gamma α)⁻¹) =O[atTop]
      fun n ↦ (n : ℝ) ^ (α.re - 2) := by
  set v : ℕ → ℂ := fun n ↦ Ring.choose (α + n - 1) n / (n : ℂ) ^ (α - 1) with hv_def
  have hv : Tendsto v atTop (𝓝 (Gamma α)⁻¹) := tendsto_ringChoose_add_sub_one_div_cpow α
  -- The ratio `vₘ₊₁ / vₘ = (1 + 1/m) ^ (-α) (1 + α/m)` is `1 + O(m⁻²)`, by the binomial series
  -- `(1 + z) ^ (-α) = 1 - α z + O(z²)`.
  have hg : (fun z : ℂ ↦ (1 + z) ^ (-α) * (1 + α * z) - 1) =O[𝓝 0] fun z ↦ z ^ 2 := by
    have hE := isBigO_one_add_cpow_sub_sum (-α) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Ring.choose_zero_right,
      Ring.choose_one_right, pow_zero, pow_one, zero_add, one_mul] at hE
    have hb : (fun z : ℂ ↦ 1 + α * z) =O[𝓝 0] fun _ ↦ (1 : ℂ) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0).isBigO_one ℂ
    refine (((hE.mul hb).congr_right fun z ↦ mul_one _).sub
      (isBigO_const_mul_self (α ^ 2) (fun z : ℂ ↦ z ^ 2) (𝓝 0))).congr_left fun z ↦ ?_
    ring
  have hstep : (fun m : ℕ ↦ v (m + 1) - v m) =O[atTop] fun m ↦ ((m : ℝ) ^ (1 + 1))⁻¹ := by
    have hinv : Tendsto (fun m : ℕ ↦ (m : ℂ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    refine (((hv.isBigO_one ℂ).mul (hg.comp_tendsto hinv)).congr' ?_ .rfl).trans_le fun m ↦ ?_
    · filter_upwards [eventually_ne_atTop 0] with m hm
      simp only [hv_def, Function.comp_apply]
      rw [ringChoose_div_cpow_succ α hm]
      ring
    · simp
  have hpow : (fun n : ℕ ↦ (n : ℂ) ^ (α - 1)) =O[atTop] fun n ↦ (n : ℝ) ^ (α.re - 1) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [norm_natCast_cpow_of_pos hn, Real.norm_of_nonneg (by positivity), one_mul, sub_re,
      one_re]
  refine (hpow.mul (isBigO_sub_of_tendsto_of_isBigO_succ_sub hv hstep)).congr' ?_ ?_
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hcpow : (n : ℂ) ^ (α - 1) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (by exact_mod_cast hn))
    simp only [hv_def]
    field_simp
  · filter_upwards [eventually_ne_atTop 0] with n hn
    rw [show α.re - 2 = α.re - 1 - 1 by ring, Real.rpow_sub_one (by exact_mod_cast hn) (α.re - 1),
      div_eq_mul_inv, pow_one]

/-- The coefficients of `(1 - z) ^ (-α)` are `O(n ^ (Re α - 1))`. -/
theorem isBigO_ringChoose_add_sub_one (α : ℂ) :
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

end TauCeti
