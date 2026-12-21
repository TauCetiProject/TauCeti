/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Normed.Group.RadialFunction
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Convolution with radial kernels

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, and
let `ρ` be a **radial mollifier**: a nonnegative kernel of integral `1`, supported in `ball 0 R`,
whose value `ρ y` depends only on `‖y‖`. In polar coordinates the mollification
`(ρ ⋆ f) x = ∫ ρ y f (x - y) dy` is an average over `r` of the means of `f` over the spheres
`sphere x r`, `0 < r < R`, weighted by the radial profile of `ρ`. So if every such sphere mean is
at least `a`, then `a ≤ (ρ ⋆ f) x`.

The dilations `ρ_ε y = ε⁻ⁿ ρ (ε⁻¹ y)`, `ε > 0`, of `ρ` mollify at scale `ε`:
`(ρ_ε ⋆ f) x = ∫ ρ z f (x + ε z) dz`, since `ρ` is even. In polar coordinates the right side
averages the integrals of `f` over the spheres `sphere x (ε r)`, weighted by the radial profile
of `ρ`. So if the sphere integrals of `f` about `x` do not decrease with the radius, neither do
the mollifications `(ρ_ε ⋆ f) x` as functions of `ε`.

## Main declarations

* `Function.IsRadial.le_convolution_lsmul_of_mul_le_integral_toSphere`: a lower bound for the
  means of `f` over the spheres about `x` of radius less than `R` bounds the mollification
  `(ρ ⋆ f) x` by a radial mollifier supported in `ball 0 R`.
* `MeasureTheory.LocallyIntegrableOn.integrable_mul_comp_add_smul`: such averages of a function
  locally integrable near `closedBall x (ε R)` against a continuous kernel supported in
  `ball 0 R` are integrable.
* `Function.IsRadial.convolution_dilation_eq_integral` and
  `Function.IsRadial.convolutionExistsAt_dilation_iff`: the mollification by the dilation `ρ_ε`
  of a radial kernel is the average `∫ ρ z f (x + ε z) dz`, and exists exactly when that integral
  does.
* `Function.IsRadial.integral_mul_comp_add_smul_le_of_integral_toSphere_le`: comparing these
  averages at two scales `ε`, `ε'` through the integrals of `f` over the spheres about `x`.
-/

public section

namespace Function.IsRadial

open MeasureTheory Metric Set ContinuousLinearMap TauCeti
open scoped Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {ρ f : E → ℝ} {x : E}
  {R a : ℝ}

/-- **Sphere means bound radial mollifications.** Let `ρ` be a nonnegative radial kernel of
integral `1` supported in `ball 0 R`. If `|S| a ≤ ∫_S f (x + r θ) dσ(θ)` for every radius
`0 < r < R` at which `θ ↦ f (x + r θ)` is integrable over the unit sphere `S` (with its surface
measure `μ.toSphere`), and `(ρ ⋆ f) x` exists, then `a ≤ (ρ ⋆ f) x`. -/
theorem le_convolution_lsmul_of_mul_le_integral_toSphere [Nontrivial E]
    (hρr : ρ.IsRadial) (hρs : Function.support ρ ⊆ ball 0 R)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y ∂μ = 1) (hf : ConvolutionExistsAt ρ f x (lsmul ℝ ℝ) μ)
    (ha : ∀ r ∈ Ioo 0 R, Integrable (fun θ : sphere (0 : E) 1 ↦ f (x + r • (θ : E))) μ.toSphere →
      μ.toSphere.real univ * a ≤ ∫ θ : sphere (0 : E) 1, f (x + r • (θ : E)) ∂μ.toSphere) :
    a ≤ (ρ ⋆[lsmul ℝ ℝ, μ] f) x := by
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 := exists_norm_eq E zero_le_one
  have hρneg : ∀ y, ρ (-y) = ρ y := hρr.even
  -- Reflecting the variable of integration, `(ρ ⋆ f) x = ∫ ρ y f (x + y) dy`.
  have hint : Integrable (fun y ↦ ρ y * f (x + y)) μ := by
    simpa [hρneg, sub_eq_add_neg] using hf.integrable.comp_neg
  have hconv : (ρ ⋆[lsmul ℝ ℝ, μ] f) x = ∫ y, ρ y * f (x + y) ∂μ := by
    rw [convolution_def, ← integral_neg_eq_self]
    simp [hρneg, sub_eq_add_neg]
  obtain ⟨hP, hE⟩ := integrable_and_integral_eq_integral_prod_toSphere _ hint
  obtain ⟨hPa, hEa⟩ := integrable_and_integral_eq_integral_prod_toSphere _
    ((integrable_of_integral_eq_one hρ1).mul_const a)
  -- In polar coordinates, compare the integrals over each sphere `sphere 0 r`.
  calc a = ∫ y, ρ y * a ∂μ := by rw [integral_mul_const, hρ1, one_mul]
    _ ≤ ∫ y, ρ y * f (x + y) ∂μ := by
      rw [hEa, hE, integral_prod_symm _ hPa, integral_prod_symm _ hP]
      refine integral_mono_ae hPa.integral_prod_right hP.integral_prod_right ?_
      filter_upwards [hP.prod_left_ae] with r hr
      -- On the sphere of radius `r` the kernel is the constant `ρ (r • e)`.
      have hρr' (θ : sphere (0 : E) 1) : ρ ((r : ℝ) • (θ : E)) = ρ ((r : ℝ) • e) :=
        hρr (by simp [norm_smul, he, abs_of_pos r.property])
      simp only [hρr'] at hr ⊢
      rw [integral_const, integral_const_mul, smul_eq_mul]
      by_cases hc : ρ ((r : ℝ) • e) = 0
      · simp [hc]
      have hrR : (r : ℝ) < R := by
        simpa [norm_smul, he, abs_of_pos r.property] using hρs (Function.mem_support.2 hc)
      have hfr := ha r ⟨r.property, hrR⟩ ((integrable_const_mul_iff (IsUnit.mk0 _ hc) _).1 hr)
      calc μ.toSphere.real univ * (ρ ((r : ℝ) • e) * a)
          = ρ ((r : ℝ) • e) * (μ.toSphere.real univ * a) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hfr (hρ0 _)
    _ = (ρ ⋆[lsmul ℝ ℝ, μ] f) x := hconv.symm

/-- **Averages of locally integrable functions against continuous kernels.** Let `ρ` be continuous
and supported in `ball 0 R`, and let `g` be locally integrable on `U`. For `ε > 0` with
`closedBall x (ε * R) ⊆ U`, the function `z ↦ ρ z * g (x + ε • z)` is integrable. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.integrable_mul_comp_add_smul {g : E → ℝ}
    {U : Set E} (hg : LocallyIntegrableOn g U μ) (hρc : Continuous ρ)
    (hρs : Function.support ρ ⊆ ball 0 R) {ε : ℝ} (hε : 0 < ε) (hxU : closedBall x (ε * R) ⊆ U) :
    Integrable (fun z ↦ ρ z * g (x + ε • z)) μ := by
  -- Only the values of `g` on the compact set `closedBall x (ε * R) ⊆ U` enter, and `ρ` is
  -- bounded.
  have hK : Integrable ((closedBall x (ε * R)).indicator g) μ :=
    (hg.integrableOn_compact_subset hxU (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  obtain ⟨C, hC⟩ := hρc.bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_closedBall (0 : E) R) fun y hy ↦
      Function.notMem_support.1 fun h ↦ hy (ball_subset_closedBall (hρs h)))
  refine (((hK.comp_add_left x).comp_smul hε.ne').bdd_mul hρc.aestronglyMeasurable
    (ae_of_all _ hC)).congr (ae_of_all _ fun z ↦ ?_)
  by_cases hz : ρ z = 0
  · simp [hz]
  have hzR : ‖z‖ ≤ R := (mem_ball_zero_iff.1 (hρs hz)).le
  dsimp only
  rw [indicator_of_mem (by simpa [norm_smul, abs_of_pos hε] using
    mul_le_mul_of_nonneg_left hzR hε.le)]

/-- **Mollifying with a dilated radial kernel.** For `ε > 0`, the convolution of `f` with the
dilation `y ↦ ε⁻ⁿ ρ (ε⁻¹ • y)` of a radial kernel `ρ` is the average of `z ↦ f (x + ε • z)`
against `ρ`. -/
theorem convolution_dilation_eq_integral (hρr : ρ.IsRadial) {ε : ℝ} (hε : 0 < ε) (f : E → ℝ)
    (x : E) :
    ((fun y ↦ (ε ^ Module.finrank ℝ E)⁻¹ • ρ (ε⁻¹ • y)) ⋆[lsmul ℝ ℝ, μ] f) x =
      ∫ z, ρ z * f (x + ε • z) ∂μ := by
  rw [convolution_lsmul, integral_comp_inv_smul_smul hε ρ fun y ↦ f (x - y),
    ← integral_neg_eq_self]
  simp [hρr.even _, sub_eq_add_neg]

/-- **Existence of mollifications by a dilated radial kernel.** For `ε > 0`, the convolution of `f`
with the dilation `y ↦ ε⁻ⁿ ρ (ε⁻¹ • y)` of a radial kernel `ρ` exists at `x` exactly when
`z ↦ ρ z * f (x + ε • z)` is integrable. -/
theorem convolutionExistsAt_dilation_iff (hρr : ρ.IsRadial) {ε : ℝ} (hε : 0 < ε) (f : E → ℝ)
    (x : E) :
    ConvolutionExistsAt (fun y ↦ (ε ^ Module.finrank ℝ E)⁻¹ • ρ (ε⁻¹ • y)) f x (lsmul ℝ ℝ) μ ↔
      Integrable (fun z ↦ ρ z * f (x + ε • z)) μ := by
  have hc : (ε ^ Module.finrank ℝ E)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hε.ne')
  -- Substitute `y = -ε • z` and use that `ρ` is even.
  rw [ConvolutionExistsAt, ← integrable_comp_smul_iff μ _ (neg_ne_zero.2 hε.ne')]
  simp only [lsmul_apply, smul_eq_mul, neg_smul, sub_neg_eq_add, smul_neg,
    inv_smul_smul₀ hε.ne', hρr.even _, mul_assoc, integrable_const_mul_iff (IsUnit.mk0 _ hc)]

/-- **Comparing averages against a radial kernel at two scales.** Let `ρ` be a nonnegative radial
function supported in `ball 0 R`. Suppose that for every radius `0 < r < R`, the integral of `f`
over the sphere of radius `ε * r` about `x` is at most its integral over the sphere of radius
`ε' * r`, both parametrised by the unit sphere with its surface measure `μ.toSphere`. If
`z ↦ ρ z * f (x + ε • z)` and `z ↦ ρ z * f (x + ε' • z)` are integrable, then
`∫ ρ z f (x + ε z) dz ≤ ∫ ρ z f (x + ε' z) dz`. -/
theorem integral_mul_comp_add_smul_le_of_integral_toSphere_le [Nontrivial E]
    (hρr : ρ.IsRadial) (hρs : Function.support ρ ⊆ ball 0 R) (hρ0 : ∀ y, 0 ≤ ρ y) {ε ε' : ℝ}
    (hε : Integrable (fun z ↦ ρ z * f (x + ε • z)) μ)
    (hε' : Integrable (fun z ↦ ρ z * f (x + ε' • z)) μ)
    (h : ∀ r ∈ Ioo 0 R, ∫ θ : sphere (0 : E) 1, f (x + (ε * r) • (θ : E)) ∂μ.toSphere ≤
      ∫ θ : sphere (0 : E) 1, f (x + (ε' * r) • (θ : E)) ∂μ.toSphere) :
    ∫ z, ρ z * f (x + ε • z) ∂μ ≤ ∫ z, ρ z * f (x + ε' • z) ∂μ := by
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 := exists_norm_eq E zero_le_one
  obtain ⟨hP, hE⟩ := integrable_and_integral_eq_integral_prod_toSphere _ hε
  obtain ⟨hP', hE'⟩ := integrable_and_integral_eq_integral_prod_toSphere _ hε'
  -- In polar coordinates, compare the integrals over each sphere `sphere 0 r`.
  rw [hE, hE', integral_prod_symm _ hP, integral_prod_symm _ hP']
  refine integral_mono hP.integral_prod_right hP'.integral_prod_right fun r ↦ ?_
  -- On the sphere of radius `r` the kernel is the constant `ρ (r • e)`.
  have hρr' (θ : sphere (0 : E) 1) : ρ ((r : ℝ) • (θ : E)) = ρ ((r : ℝ) • e) :=
    hρr (by simp [norm_smul, he, abs_of_pos r.property])
  simp only [hρr', smul_smul, integral_const_mul]
  by_cases hc : ρ ((r : ℝ) • e) = 0
  · simp [hc]
  have hrR : (r : ℝ) < R := by
    simpa [norm_smul, he, abs_of_pos r.property] using hρs (Function.mem_support.2 hc)
  exact mul_le_mul_of_nonneg_left (h r ⟨r.property, hrR⟩) (hρ0 _)

end Function.IsRadial
