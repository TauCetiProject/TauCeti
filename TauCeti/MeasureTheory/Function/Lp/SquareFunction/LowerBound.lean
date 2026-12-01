/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.MeanInequalities

/-!
# A lower bound for the `L¹` norm of a square function

Let `g j`, `j ∈ ι`, be functions on a measure space, and let `S = (∑ⱼ ‖g j‖²)^{1/2}` be their square
function. If each `g j` with `j` in a finite set `s` has `L¹` norm at least `c`, then

`√#s · c ≤ ‖S‖₁`

(`TauCeti.card_rpow_inv_two_mul_le_eLpNorm_one_tsum_enorm_sq_rpow`). Pointwise, by the
Cauchy–Schwarz inequality, a sum of `#s` nonnegative numbers is at most `√#s` times the square root
of the sum of their squares; integrating gives `#s · c ≤ √#s · ‖S‖₁`.

So a square function inequality `‖S f‖₁ ≤ C ‖f‖₁` fails as soon as there are functions `f` of
bounded `L¹` norm with arbitrarily many pieces of `L¹` norm bounded below. This is how the
Littlewood–Paley inequality is shown to fail at the endpoint `p = 1`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- **A lower bound for the `L¹` norm of a square function.** If each of the functions `g j`,
`j ∈ s`, has `L¹` norm at least `c`, then the square function `(∑ⱼ ‖g j‖²)^{1/2}` has `L¹` norm at
least `√#s · c`. -/
theorem card_rpow_inv_two_mul_le_eLpNorm_one_tsum_enorm_sq_rpow {ι X E : Type*} [MeasurableSpace X]
    {μ : Measure X} [NormedAddCommGroup E] {g : ι → X → E}
    (s : Finset ι) (hg : ∀ j ∈ s, AEStronglyMeasurable (g j) μ) {c : ℝ≥0∞}
    (hc : ∀ j ∈ s, c ≤ eLpNorm (g j) 1 μ) :
    (s.card : ℝ≥0∞) ^ (2⁻¹ : ℝ) * c ≤ eLpNorm (fun x ↦ (∑' j, ‖g j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) 1 μ := by
  set r : ℝ≥0∞ := (s.card : ℝ≥0∞) ^ (2⁻¹ : ℝ)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [r]
  have hr0 : r ≠ 0 := by simp [r, hs.ne_empty]
  have hrtop : r ≠ ∞ := by simp [r]
  have hrr : r * r = s.card := by
    rw [← ENNReal.rpow_add _ _ (by simp [hs.ne_empty]) (ENNReal.natCast_ne_top _)]
    norm_num
  -- Pointwise, by Cauchy–Schwarz, `∑_{j ∈ s} ‖g j x‖ ≤ √#s (∑ⱼ ‖g j x‖²)^{1/2}`.
  have hpt (x : X) : ∑ j ∈ s, ‖g j x‖ₑ ≤ r * (∑' j, ‖g j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
    have h := ENNReal.inner_le_Lp_mul_Lq s (fun _ ↦ 1) (fun j ↦ ‖g j x‖ₑ)
      Real.HolderConjugate.two_two
    simp only [one_mul, ENNReal.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one, one_div] at h
    refine h.trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 2⁻¹)) _)
    simp only [ENNReal.rpow_two]
    exact sum_le_tsum s
  -- The `L¹` seminorm of a function that is not almost everywhere strongly measurable is `∞`.
  by_cases hmeas : AEStronglyMeasurable (fun x ↦ (∑' j, ‖g j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) μ
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hmeas]
    exact le_top
  -- Integrating, `#s · c ≤ ∑_{j ∈ s} ‖g j‖₁ ≤ √#s ‖S‖₁`.
  have hint : r * (r * c) ≤ r * ∫⁻ x, (∑' j, ‖g j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂μ := by
    calc r * (r * c) = s.card • c := by rw [← mul_assoc, hrr, nsmul_eq_mul]
      _ ≤ ∑ j ∈ s, ∫⁻ x, ‖g j x‖ₑ ∂μ :=
          Finset.card_nsmul_le_sum s _ c fun j hj ↦ by
            simpa [eLpNorm_one_eq_lintegral_eNorm (hg j hj)] using hc j hj
      _ = ∫⁻ x, ∑ j ∈ s, ‖g j x‖ₑ ∂μ := (lintegral_finsetSum' s fun j hj ↦ (hg j hj).eNorm).symm
      _ ≤ ∫⁻ x, r * (∑' j, ‖g j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂μ := lintegral_mono hpt
      _ = r * ∫⁻ x, (∑' j, ‖g j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ∂μ := lintegral_const_mul' _ _ hrtop
  rw [eLpNorm_one_eq_lintegral_eNorm hmeas]
  simp_rw [eNorm_eq_self]
  exact (ENNReal.mul_le_mul_iff_right hr0 hrtop).1 hint

end TauCeti
