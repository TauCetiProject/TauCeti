/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Divergence.Kernel
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# The divergence kernel and cut-off functions

Let `G = TauCeti.divergenceKernel μ` be the radial field with `div G = δ₀` on a finite-dimensional
real inner product space, `μ` an additive Haar measure. To use `G(· - x)` in a divergence theorem
for `C¹` fields one removes its singularity by a factor `1 - χ`, where `χ` is a `C¹` function equal
to `1` near `x`. The field `(1 - χ) G(· - x)` is `C¹`, and its divergence is `-Dχ(y) G(y - x)`.

For a cut-off `χ y = η((y - x) / r)` at scale `r`, the homogeneity of `G` turns the integral of
`Dχ(y) G(y - x)` over a set `s` into the integral of `Dη · G` over the blow-up `(s - x) / r`. If `η`
is even, the integral of `Dη · G` over a half-space through the origin is `-η 0 / 2`, half its
integral over the whole space.

## Main results

* `ContDiffAt.one_sub_smul_divergenceKernel`,
  `DifferentiableAt.trace_fderiv_one_sub_smul_divergenceKernel`: the field `(1 - χ) G(· - x)` is as
  smooth as `χ`, with divergence `-Dχ(y) G(y - x)`.
* `MeasureTheory.Measure.setIntegral_fderiv_comp_smul_sub_divergenceKernel`: rescaling the cut-off.
* `ContDiff.integrable_fderiv_apply_divergenceKernel`: `Dη · G` is integrable.
* `ContDiff.setIntegral_halfSpace_fderiv_apply_divergenceKernel`: its integral over a half-space.
-/

public section

open Filter MeasureTheory Module Set TauCeti
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]

/-- If `χ` is `1` near `x`, the field `(1 - χ) G(· - x)` is as smooth as `χ`, also at the
singularity `x`. -/
theorem ContDiffAt.one_sub_smul_divergenceKernel {n : WithTop ℕ∞} {χ : F → ℝ} {x y : F}
    (hχ : ContDiffAt ℝ n χ y) (μ : Measure F) (hχx : χ =ᶠ[𝓝 x] 1) :
    ContDiffAt ℝ n (fun y ↦ (1 - χ y) • divergenceKernel μ (y - x)) y := by
  rcases eq_or_ne y x with rfl | hy
  · refine contDiffAt_const (c := (0 : F)) |>.congr_of_eventuallyEq ?_
    filter_upwards [hχx] with z hz
    simp [hz]
  · exact (contDiffAt_const.sub hχ).smul ((μ.contDiffAt_divergenceKernel (sub_ne_zero.2 hy)).comp y
      (contDiffAt_id.sub contDiffAt_const))

/-- If `χ` is `1` near `x`, the field `(1 - χ) G(· - x)` has divergence `-Dχ(y) G(y - x)`. -/
theorem DifferentiableAt.trace_fderiv_one_sub_smul_divergenceKernel {χ : F → ℝ} {x y : F}
    (hχ : DifferentiableAt ℝ χ y) (μ : Measure F) (hχx : χ =ᶠ[𝓝 x] 1) :
    LinearMap.trace ℝ F (fderiv ℝ (fun y ↦ (1 - χ y) • divergenceKernel μ (y - x)) y :
      F →ₗ[ℝ] F) = -fderiv ℝ χ y (divergenceKernel μ (y - x)) := by
  rcases Nat.eq_zero_or_pos (finrank ℝ F) with hd | hd
  · simp [divergenceKernel_apply, hd]
  have := FiniteDimensional.of_finrank_pos hd
  rcases eq_or_ne y x with rfl | hy
  · have h : (fun z ↦ (1 - χ z) • divergenceKernel μ (z - y)) =ᶠ[𝓝 y] fun _ ↦ (0 : F) := by
      filter_upwards [hχx] with z hz
      simp [hz]
    simp [h.fderiv_eq]
  · have hG : DifferentiableAt ℝ (fun y ↦ divergenceKernel μ (y - x)) y :=
      ((hasFDerivAt_divergenceKernel μ (sub_ne_zero.2 hy)).differentiableAt).comp y
        (differentiableAt_id.sub_const x)
    rw [trace_fderiv_smul (hχ.const_sub 1) hG, fderiv_comp_sub,
      μ.trace_fderiv_divergenceKernel, fderiv_const_sub]
    simp

variable [BorelSpace F]

/-- **Rescaling the cut-off.** With `χ y = η((y - x) / r)`, the integral of `Dχ · G(· - x)` over `s`
is the integral of `Dη · G` over the blow-up `(s - x) / r`, by homogeneity of `G`. -/
theorem MeasureTheory.Measure.setIntegral_fderiv_comp_smul_sub_divergenceKernel (μ : Measure F)
    [μ.IsAddHaarMeasure] (η : F → ℝ) (s : Set F) (x : F) {r : ℝ} (hr : r ≠ 0) :
    ∫ y in s, fderiv ℝ (fun y ↦ η (r⁻¹ • (y - x))) y (divergenceKernel μ (y - x)) ∂μ =
      ∫ z in (fun z ↦ x + r • z) ⁻¹' s, fderiv ℝ η z (divergenceKernel μ z) ∂μ := by
  rcases Nat.eq_zero_or_pos (finrank ℝ F) with hd | hd
  · simp [divergenceKernel_apply, hd]
  have := FiniteDimensional.of_finrank_pos hd
  have hpos : 0 < |(r ^ finrank ℝ F)⁻¹| := by positivity
  -- The integrand at `x + r z` is `|r|⁻ⁿ` times the rescaled integrand at `z`.
  have h (z : F) : fderiv ℝ (fun y ↦ η (r⁻¹ • (y - x))) (x + r • z)
      (divergenceKernel μ (x + r • z - x)) =
        |(r ^ finrank ℝ F)⁻¹| * fderiv ℝ η z (divergenceKernel μ z) := by
    rw [fderiv_comp_sub (f := fun z ↦ η (r⁻¹ • z)), fderiv_comp_smul, add_sub_cancel_left,
      inv_smul_smul₀ hr, divergenceKernel_apply, divergenceKernel_apply, norm_smul,
      Real.mul_rpow (norm_nonneg r) (norm_nonneg z), Real.rpow_neg (norm_nonneg r),
      Real.rpow_natCast, Real.norm_eq_abs, abs_inv, abs_pow]
    simp only [smul_apply, map_smul, smul_eq_mul]
    field_simp
  have hs := Measure.setIntegral_comp_add_smul μ
    (fun y ↦ fderiv ℝ (fun y ↦ η (r⁻¹ • (y - x))) y (divergenceKernel μ (y - x))) x r s
  simp_rw [h] at hs
  rw [integral_const_mul, smul_eq_mul] at hs
  exact (mul_left_cancel₀ hpos.ne' hs).symm

variable {μ : Measure F} [μ.IsAddHaarMeasure]

/-- For a compactly supported `C¹` function `η`, the function `Dη · G` is integrable. -/
theorem ContDiff.integrable_fderiv_apply_divergenceKernel {η : F → ℝ} (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η) :
    Integrable (fun z ↦ fderiv ℝ η z (divergenceKernel μ z)) μ := by
  rcases Nat.eq_zero_or_pos (finrank ℝ F) with hd | hd
  · simp [divergenceKernel_apply, hd]
  have := FiniteDimensional.of_finrank_pos hd
  exact ((locallyIntegrable_divergenceKernel μ).locallyIntegrableOn
    univ).integrable_clm_apply_of_hasCompactSupport
      (hη.continuous_fderiv one_ne_zero).continuousOn (hηc.fderiv ℝ) (subset_univ _)

/-- For an even compactly supported `C¹` function `η`, the integral of `Dη · G` over an open
half-space through the origin is `-η 0 / 2`, half the integral over the whole space. -/
theorem ContDiff.setIntegral_halfSpace_fderiv_apply_divergenceKernel {η : F → ℝ}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (heven : ∀ z, η (-z) = η z)
    {ℓ : F →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) :
    ∫ z in {z | 0 < ℓ z}, fderiv ℝ η z (divergenceKernel μ z) ∂μ = -η 0 / 2 := by
  rcases hηc.eq_zero_or_finiteDimensional ℝ hη.continuous with rfl | _
  · simp
  have : Nontrivial F := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hℓ (Subsingleton.elim _ _)
  have hint := hη.integrable_fderiv_apply_divergenceKernel (μ := μ) hηc
  have htot : ∫ z, fderiv ℝ η z (divergenceKernel μ z) ∂μ = -η 0 := by
    simpa using hη.integral_fderiv_apply_divergenceKernel_sub (μ := μ) hηc 0
  have hfeven (z : F) : fderiv ℝ η (-z) (divergenceKernel μ (-z)) =
      fderiv ℝ η z (divergenceKernel μ z) := by
    have h : fderiv ℝ η z = -fderiv ℝ η (-z) := by
      rw [← fderiv_comp_neg, funext heven]
    simp [h]
  -- The open half-space is the complement of the closed half-space on the other side.
  have hset : {z | 0 < ℓ z} = {z | 0 ≤ (-ℓ) z}ᶜ := by ext z; simp
  rw [hset, setIntegral_compl (measurableSet_le measurable_const (-ℓ).continuous.measurable) hint,
    setIntegral_halfSpace_of_even (.of_forall hfeven) (neg_ne_zero.2 hℓ), htot,
    smul_eq_mul]
  ring
