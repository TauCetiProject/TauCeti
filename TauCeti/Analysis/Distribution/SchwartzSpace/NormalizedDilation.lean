/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# The normalized dilation of a Schwartz function

For a Schwartz function `f` on a real normed space `E` of dimension `n` and `c ≠ 0`, the normalized
dilate is `x ↦ |c ^ n| • f (c • x)`.

## Main results

* `SchwartzMap.integral_abs_pow_finrank_smul_dilate`: it has the same integral as `f`, for every
  additive Haar measure on `E`.
* `SchwartzMap.integral_norm_abs_pow_finrank_smul_dilate`: it has the same integral of the norm
  as `f`, for every additive Haar measure on `E`.
* `SchwartzMap.fourier_abs_pow_finrank_smul_dilate_apply`: if `E` is an inner product space, its
  Fourier transform is `y ↦ 𝓕 f (c⁻¹ • y)`.
* `SchwartzMap.support_abs_pow_finrank_smul_dilate_subset`: if `φ` has its support in
  `ball 0 R`, then
  `x ↦ |c ^ dim E| φ (c x)`, `c ≠ 0`, has its support in `ball 0 (|c|⁻¹ * R)`.
-/

public section

open MeasureTheory Metric Module
open scoped Pointwise
open scoped FourierTransform SchwartzMap

namespace SchwartzMap

/-- For `c ≠ 0`, the normalized dilate `x ↦ |c ^ dim E| • f (c • x)` has the same integral as `f`
for every additive Haar measure. -/
theorem integral_abs_pow_finrank_smul_dilate {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure] (f : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) :
    ∫ x, (|c ^ finrank ℝ E| • f.dilate hc) x ∂μ = ∫ x, f x ∂μ := by
  simp only [smul_apply, dilate_apply]
  rw [integral_smul, Measure.integral_comp_smul μ f c, abs_inv,
    smul_inv_smul₀ (abs_ne_zero.2 (pow_ne_zero _ hc))]

/-- For `c ≠ 0`, the normalized dilate `x ↦ |c ^ dim E| • f (c • x)` has the same integral of
the norm as `f` for every additive Haar measure. -/
theorem integral_norm_abs_pow_finrank_smul_dilate {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure]
    (f : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) :
    ∫ x, ‖(|c ^ finrank ℝ E| • f.dilate hc) x‖ ∂μ = ∫ x, ‖f x‖ ∂μ := by
  simp only [smul_apply, dilate_apply, norm_smul, Real.norm_eq_abs, abs_abs]
  rw [integral_const_mul, Measure.integral_comp_smul μ (fun x ↦ ‖f x‖) c, abs_inv, smul_eq_mul,
    mul_inv_cancel_left₀ (abs_ne_zero.2 (pow_ne_zero _ hc))]

/-- For `c ≠ 0`, the Fourier transform of the normalized dilate `x ↦ |c ^ dim E| • f (c • x)` is
`y ↦ 𝓕 f (c⁻¹ • y)`. -/
theorem fourier_abs_pow_finrank_smul_dilate_apply {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : 𝓢(E, F)) {c : ℝ} (hc : c ≠ 0) (y : E) :
    𝓕 (|c ^ finrank ℝ E| • f.dilate hc) y = 𝓕 f (c⁻¹ • y) := by
  rw [FourierTransform.fourier_smul, smul_apply, fourier_dilate_apply,
    smul_inv_smul₀ (abs_ne_zero.2 (pow_ne_zero _ hc))]

/-- If `φ` has its support in `ball 0 R`, then `x ↦ |c ^ dim E| φ (c x)`, `c ≠ 0`, has its
support in `ball 0 (|c|⁻¹ * R)`. -/
theorem support_abs_pow_finrank_smul_dilate_subset {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : 𝓢(E, F)} {R : ℝ}
    (hφ : Function.support φ ⊆ ball 0 R) {c : ℝ} (hc : c ≠ 0) :
    Function.support (|c ^ finrank ℝ E| • φ.dilate hc) ⊆ ball 0 (|c|⁻¹ * R) := by
  rw [FunLike.coe_smul,
    Function.support_const_smul_of_ne_zero _ _ (abs_ne_zero.2 (pow_ne_zero _ hc)),
    support_dilate]
  refine (Set.smul_set_mono hφ).trans_eq ?_
  rw [smul_ball (inv_ne_zero hc), smul_zero, norm_inv, Real.norm_eq_abs]

end SchwartzMap
