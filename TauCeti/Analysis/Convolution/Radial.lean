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

The dilations `ρ_ε y = ε⁻ⁿ ρ (ε⁻¹ y)`, `ε > 0`, of an even kernel `ρ` mollify at scale `ε`:
`(ρ_ε ⋆ f) x = ∫ ρ z f (x + ε z) dz`. For radial `ρ`, polar coordinates turn the right side into
an average of the integrals of `f` over the spheres `sphere x (ε r)`, weighted by the radial
profile of `ρ`. So if the sphere integrals of `f` about `x` do not decrease with the radius,
neither do the mollifications `(ρ_ε ⋆ f) x` as functions of `ε`.

## Main declarations

* `Function.IsRadial.integral_mul_le_integral_mul_of_integral_toSphere_le`: comparing the averages
  `∫ ρ g₁` and `∫ ρ g₂` against a nonnegative radial kernel supported in `ball 0 R` through the
  integrals of `g₁` and `g₂` over the spheres `sphere 0 r`, `0 < r < R`.
* `Function.IsRadial.le_convolution_lsmul_of_mul_le_integral_toSphere`: a lower bound for the
  means of `f` over the spheres about `x` of radius less than `R` bounds the mollification
  `(ρ ⋆ f) x` by a radial mollifier supported in `ball 0 R`.
* `Function.Even.convolution_dilation_eq_integral` and
  `Function.Even.convolutionExistsAt_dilation_iff`: the mollification by the dilation `ρ_ε`
  of an even kernel is the average `∫ ρ z • f (x + ε z) dz`, and exists exactly when that
  integral does.
-/

public section

open MeasureTheory Metric Set ContinuousLinearMap TauCeti
open scoped Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {ρ : E → ℝ} {x : E}

namespace Function.Even

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Mollifying with a dilated even kernel.** For `ε > 0`, the convolution of `f` with the
dilation `y ↦ ε⁻ⁿ ρ (ε⁻¹ • y)` of an even kernel `ρ` is the average of `z ↦ f (x + ε • z)`
against `ρ`. -/
theorem convolution_dilation_eq_integral (hρ : ρ.Even) {ε : ℝ} (hε : 0 < ε) (f : E → F)
    (x : E) :
    ((fun y ↦ (ε ^ Module.finrank ℝ E)⁻¹ • ρ (ε⁻¹ • y)) ⋆[lsmul ℝ ℝ, μ] f) x =
      ∫ z, ρ z • f (x + ε • z) ∂μ := by
  rw [convolution_lsmul, integral_comp_inv_smul_smul hε ρ fun y ↦ f (x - y),
    ← integral_neg_eq_self]
  simp [hρ _, sub_eq_add_neg]

/-- **Existence of mollifications by a dilated even kernel.** For `ε > 0`, the convolution of `f`
with the dilation `y ↦ ε⁻ⁿ ρ (ε⁻¹ • y)` of an even kernel `ρ` exists at `x` exactly when
`z ↦ ρ z • f (x + ε • z)` is integrable. -/
theorem convolutionExistsAt_dilation_iff (hρ : ρ.Even) {ε : ℝ} (hε : 0 < ε) (f : E → F)
    (x : E) :
    ConvolutionExistsAt (fun y ↦ (ε ^ Module.finrank ℝ E)⁻¹ • ρ (ε⁻¹ • y)) f x (lsmul ℝ ℝ) μ ↔
      Integrable (fun z ↦ ρ z • f (x + ε • z)) μ := by
  have hc : (ε ^ Module.finrank ℝ E)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hε.ne')
  -- Substitute `y = -ε • z` and use that `ρ` is even.
  rw [ConvolutionExistsAt, ← integrable_comp_smul_iff μ _ (neg_ne_zero.2 hε.ne')]
  simp only [lsmul_apply, neg_smul, sub_neg_eq_add, smul_neg, inv_smul_smul₀ hε.ne', hρ _,
    smul_assoc]
  exact integrable_smul_iff hc _

end Function.Even

namespace Function.IsRadial

variable {R a : ℝ}

/-- **Comparing averages against a radial kernel through sphere integrals.** Let `ρ` be a
nonnegative radial function supported in `ball 0 R`, and let `ρ * g₁` and `ρ * g₂` be integrable.
Suppose that for every radius `0 < r < R` at which `θ ↦ g₂ (r θ)` is integrable over the unit
sphere `S` (with its surface measure `μ.toSphere`), `∫_S g₁ (r θ) dσ(θ) ≤ ∫_S g₂ (r θ) dσ(θ)`.
Then `∫ ρ g₁ ≤ ∫ ρ g₂`. -/
theorem integral_mul_le_integral_mul_of_integral_toSphere_le [Nontrivial E]
    (hρr : ρ.IsRadial) (hρs : Function.support ρ ⊆ ball 0 R) (hρ0 : ∀ y, 0 ≤ ρ y)
    {g₁ g₂ : E → ℝ} (h₁ : Integrable (fun y ↦ ρ y * g₁ y) μ)
    (h₂ : Integrable (fun y ↦ ρ y * g₂ y) μ)
    (h : ∀ r ∈ Ioo 0 R, Integrable (fun θ : sphere (0 : E) 1 ↦ g₂ (r • (θ : E))) μ.toSphere →
      ∫ θ : sphere (0 : E) 1, g₁ (r • (θ : E)) ∂μ.toSphere ≤
        ∫ θ : sphere (0 : E) 1, g₂ (r • (θ : E)) ∂μ.toSphere) :
    ∫ y, ρ y * g₁ y ∂μ ≤ ∫ y, ρ y * g₂ y ∂μ := by
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 := exists_norm_eq E zero_le_one
  obtain ⟨hP₁, hE₁⟩ := integrable_and_integral_eq_integral_prod_toSphere _ h₁
  obtain ⟨hP₂, hE₂⟩ := integrable_and_integral_eq_integral_prod_toSphere _ h₂
  -- In polar coordinates, compare the integrals over each sphere `sphere 0 r`.
  rw [hE₁, hE₂, integral_prod_symm _ hP₁, integral_prod_symm _ hP₂]
  refine integral_mono_ae hP₁.integral_prod_right hP₂.integral_prod_right ?_
  filter_upwards [hP₂.prod_left_ae] with r hr
  -- On the sphere of radius `r` the kernel is the constant `ρ (r • e)`.
  have hρr' (θ : sphere (0 : E) 1) : ρ ((r : ℝ) • (θ : E)) = ρ ((r : ℝ) • e) :=
    hρr (by simp [norm_smul, he, abs_of_pos r.property])
  simp only [hρr'] at hr ⊢
  rw [integral_const_mul, integral_const_mul]
  by_cases hc : ρ ((r : ℝ) • e) = 0
  · simp [hc]
  have hrR : (r : ℝ) < R := by
    simpa [norm_smul, he, abs_of_pos r.property] using hρs (Function.mem_support.2 hc)
  exact mul_le_mul_of_nonneg_left
    (h r ⟨r.property, hrR⟩ ((integrable_const_mul_iff (IsUnit.mk0 _ hc) _).1 hr)) (hρ0 _)

/-- **Sphere means bound radial mollifications.** Let `ρ` be a nonnegative radial kernel of
integral `1` supported in `ball 0 R`. If `|S| a ≤ ∫_S f (x + r θ) dσ(θ)` for every radius
`0 < r < R` at which `θ ↦ f (x + r θ)` is integrable over the unit sphere `S` (with its surface
measure `μ.toSphere`), and `(ρ ⋆ f) x` exists, then `a ≤ (ρ ⋆ f) x`. -/
theorem le_convolution_lsmul_of_mul_le_integral_toSphere [Nontrivial E] {f : E → ℝ}
    (hρr : ρ.IsRadial) (hρs : Function.support ρ ⊆ ball 0 R)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y ∂μ = 1) (hf : ConvolutionExistsAt ρ f x (lsmul ℝ ℝ) μ)
    (ha : ∀ r ∈ Ioo 0 R, Integrable (fun θ : sphere (0 : E) 1 ↦ f (x + r • (θ : E))) μ.toSphere →
      μ.toSphere.real univ * a ≤ ∫ θ : sphere (0 : E) 1, f (x + r • (θ : E)) ∂μ.toSphere) :
    a ≤ (ρ ⋆[lsmul ℝ ℝ, μ] f) x := by
  -- The dilation of `ρ` at scale `1` is `ρ`, so `(ρ ⋆ f) x = ∫ ρ y f (x + y) dy`.
  have hconv := hρr.even.convolution_dilation_eq_integral (μ := μ) one_pos f x
  have hint := hρr.even.convolutionExistsAt_dilation_iff (μ := μ) one_pos f x
  simp only [one_pow, inv_one, one_smul, smul_eq_mul, one_mul] at hconv hint
  calc a = ∫ y, ρ y * a ∂μ := by rw [integral_mul_const, hρ1, one_mul]
    _ ≤ ∫ y, ρ y * f (x + y) ∂μ :=
      hρr.integral_mul_le_integral_mul_of_integral_toSphere_le hρs hρ0
        ((integrable_of_integral_eq_one hρ1).mul_const a) (hint.1 hf) fun r hr hfr ↦ by
          rw [integral_const, smul_eq_mul]
          exact ha r hr hfr
    _ = (ρ ⋆[lsmul ℝ ℝ, μ] f) x := hconv.symm

end Function.IsRadial
