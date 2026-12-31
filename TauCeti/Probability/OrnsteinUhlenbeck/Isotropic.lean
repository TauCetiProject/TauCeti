/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Gradient.Affine
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Probability.Concentration.Poincare.Gaussian.ContDiff
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import TauCeti.Probability.OrnsteinUhlenbeck.DirichletForm

/-!
# Dirichlet form and spectral gap of an isotropic Gaussian law

For `v ≥ 0` the centred Gaussian law `N(0, v I)` on `EuclideanSpace ℝ ι` is reversible for the
operator `f ↦ v Δ f - Df(x) x`, the Ornstein–Uhlenbeck generator at temperature `v`. This file
proves the Green formula `∫ g (v Δ f - Df(x) x) = -v ∫ ⟪∇ g, ∇ f⟫` for this law and combines it with
the Poincaré inequality `Var f ≤ v ∫ ‖Df‖²`
(`ContDiff.variance_le_mul_integral_norm_fderiv_sq_multivariateGaussian`) into the spectral gap
`Var f ≤ -∫ f (v Δ f - Df(x) x)`, whose constant does not depend on `v`.

At `v = 1` these are statements about the standard Gaussian law and
`TauCeti.Probability.ouGenerator`, from which the general case follows by the scaling `x ↦ √v x`.
For `v = 0` the law is the point mass at the origin, and the variance and both sides of the Green
formula vanish.

## Main statements

* `TauCeti.Probability.integral_mul_laplacian_sub_fderiv_multivariateGaussian`: the Green formula,
  for functions of polynomial growth.
* `TauCeti.Probability.integral_mul_laplacian_sub_fderiv_multivariateGaussian_of_hasCompactSupport`:
  the Green formula for compactly supported `f` and an arbitrary `C¹` function `g`.
* `TauCeti.Probability.integral_inner_mul_laplacian_sub_fderiv_multivariateGaussian`: linear
  functions are eigenfunctions of the generator with eigenvalue `-1`, in weak form, tested against
  compactly supported functions.
* `Differentiable.variance_le_neg_integral_mul_laplacian_sub_fderiv_multivariateGaussian`: the
  spectral gap.

## References

* D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Springer (2014), §2.7.1 and §4.1.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Laplacian
open scoped Gradient RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ℝ}

/-- **The Green formula of `N(0, v I)`**, `v ≥ 0`. Let `g` be differentiable and let `f` have a
differentiable derivative, with `Dg` and `D²f` of polynomial growth. Then
`∫ g (v Δ f - Df(x) x) = -v ∫ ⟪∇ g, ∇ f⟫`. -/
theorem integral_mul_laplacian_sub_fderiv_multivariateGaussian (hv : 0 ≤ v)
    {g f : EuclideanSpace ℝ ι → ℝ} (hg : Differentiable ℝ g) {C₁ : ℝ} {m₁ : ℕ}
    (hg' : ∀ x, ‖fderiv ℝ g x‖ ≤ C₁ * (1 + ‖x‖) ^ m₁) (hf : Differentiable ℝ (fderiv ℝ f))
    {C₂ : ℝ} {m₂ : ℕ} (hf'' : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C₂ * (1 + ‖x‖) ^ m₂) :
    ∫ x, g x * (v * Δ f x - fderiv ℝ f x x)
        ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) =
      -(v * ∫ x, ⟪∇ g x, ∇ f x⟫ ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ))) := by
  have hdg (x : EuclideanSpace ℝ ι) : ‖fderiv ℝ (fun y ↦ g (√v • y)) x‖ ≤
      √v * (C₁ * (1 + ‖√v‖) ^ m₁) * (1 + ‖x‖) ^ m₁ := by
    rw [norm_fderiv_comp_smul, abs_of_nonneg (Real.sqrt_nonneg v), mul_assoc]
    gcongr
    simpa using norm_comp_add_smul_le_mul_one_add_norm_pow hg' 0 √v x
  have hdf (x : EuclideanSpace ℝ ι) : ‖iteratedFDeriv ℝ 2 (fun y ↦ f (√v • y)) x‖ ≤
      ‖√v‖ ^ 2 * (C₂ * (1 + ‖√v‖) ^ m₂) * (1 + ‖x‖) ^ m₂ := by
    rw [norm_iteratedFDeriv_comp_const_smul, mul_assoc]
    gcongr
    simpa using norm_comp_add_smul_le_mul_one_add_norm_pow hf'' 0 √v x
  have hf₂ : Differentiable ℝ (fderiv ℝ fun y ↦ f (√v • y)) := by
    rw [funext fun x ↦ fderiv_comp_smul (f := f) (x := x) √v]
    exact (hf.comp (differentiable_id.const_smul √v)).const_smul √v
  -- Both sides are integrals against the standard Gaussian law of `g ∘ √v` and `f ∘ √v`.
  rw [integral_multivariateGaussian_smul_one hv, integral_multivariateGaussian_smul_one hv,
    ← integral_const_mul]
  simp_rw [zero_add]
  have h := integral_mul_ouGenerator (f := fun y ↦ g (√v • y))
    (hg.comp (differentiable_id.const_smul √v)) hdg hf₂ hdf
  convert h using 3 with x
  · rw [ouGenerator_eq_laplacian_sub_fderiv, laplacian_comp_smul_right, fderiv_comp_smul,
      Real.sq_sqrt hv]
    simp
  · ext x
    simp_rw [gradient_comp_smul, conj_trivial, real_inner_smul_left, real_inner_smul_right]
    rw [← mul_assoc, Real.mul_self_sqrt hv]

/-- **The Green formula of `N(0, v I)`**, `v ≥ 0`, for a compactly supported function `f` of class
`C²` and an arbitrary function `g` of class `C¹`: `∫ g (v Δ f - Df(x) x) = -v ∫ ⟪∇ g, ∇ f⟫`. -/
theorem integral_mul_laplacian_sub_fderiv_multivariateGaussian_of_hasCompactSupport (hv : 0 ≤ v)
    {g f : EuclideanSpace ℝ ι → ℝ} (hg : ContDiff ℝ 1 g) (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) :
    ∫ x, g x * (v * Δ f x - fderiv ℝ f x x)
        ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) =
      -(v * ∫ x, ⟪∇ g x, ∇ f x⟫ ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ))) := by
  -- Replace `g` by a compactly supported function that agrees with it near the support of `f`.
  obtain ⟨g', hg', hgc', heq⟩ := hfc.isCompact.exists_contDiff_eventuallyEq 1 (f := g)
    fun _ _ ↦ hg.contDiffAt
  obtain ⟨C₁, hC₁⟩ := (hgc'.fderiv ℝ).exists_bound_of_continuous
    (hg'.continuous_fderiv one_ne_zero)
  obtain ⟨C₂, hC₂⟩ := (hfc.iteratedFDeriv 2).exists_bound_of_continuous
    (hf.continuous_iteratedFDeriv le_rfl)
  have h := integral_mul_laplacian_sub_fderiv_multivariateGaussian hv
    (hg'.differentiable one_ne_zero) (C₁ := C₁) (m₁ := 0) (by simpa using hC₁)
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero)
    (C₂ := C₂) (m₂ := 0) (by simpa using hC₂)
  convert h using 3 with x
  · by_cases hx : x ∈ tsupport f
    · rw [(heq x hx).eq_of_nhds]
    · simp [fderiv_of_notMem_tsupport ℝ hx, laplacian_of_notMem_tsupport hx]
  · congr 1
    ext x
    by_cases hx : x ∈ tsupport f
    · rw [(heq x hx).gradient_eq]
    · simp [gradient_of_notMem_tsupport hx]

/-- **Linear functions are eigenfunctions** of the Ornstein–Uhlenbeck generator of `N(0, v I)`,
`v ≥ 0`, with eigenvalue `-1`, in weak form: for `f` of class `C²` with compact support and every
vector `a`, `∫ ⟪a, x⟫ (v Δ f - Df(x) x) = -∫ ⟪a, x⟫ f`. -/
theorem integral_inner_mul_laplacian_sub_fderiv_multivariateGaussian (hv : 0 ≤ v)
    (a : EuclideanSpace ℝ ι) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) :
    ∫ x, ⟪a, x⟫ * (v * Δ f x - fderiv ℝ f x x) ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) =
      -∫ x, ⟪a, x⟫ * f x ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) := by
  have h :=
    integral_inner_sub_smul_eq_smul_integral_fderiv_multivariateGaussian_of_hasCompactSupport
    hv 0 (hf.of_le one_le_two) hfc a
  rw [integral_mul_laplacian_sub_fderiv_multivariateGaussian_of_hasCompactSupport hv
    (g := fun x ↦ ⟪a, x⟫) (innerSL ℝ a).contDiff hf hfc]
  simp only [sub_zero, smul_eq_mul] at h
  simp [gradient_inner_const_left, inner_gradient_right, h]

/-- **The spectral gap of `N(0, v I)`**, `v ≥ 0`: `Var f ≤ -∫ f (v Δ f - Df(x) x)` for `f` twice
differentiable whose second derivative grows at most polynomially. The constant `1` does not depend
on `v` or on the dimension. -/
theorem _root_.Differentiable.variance_le_neg_integral_mul_laplacian_sub_fderiv_multivariateGaussian
    (hv : 0 ≤ v) {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (fderiv ℝ f)) {C : ℝ} {m : ℕ}
    (hf'' : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C * (1 + ‖x‖) ^ m) :
    variance f (multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ))) ≤
      -∫ x, f x * (v * Δ f x - fderiv ℝ f x x)
        ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) := by
  have hdf := hf'.norm_fderiv_le_mul_one_add_norm_pow_succ hf''
  rw [integral_mul_laplacian_sub_fderiv_multivariateGaussian hv hf hdf hf' hf'', neg_neg]
  simpa only [real_inner_self_eq_norm_sq, norm_gradient_eq_norm_fderiv] using
    (contDiff_one_iff_fderiv.2 ⟨hf, hf'.continuous⟩)
      |>.variance_le_mul_integral_norm_fderiv_sq_multivariateGaussian hv 0 ⟨_, _, hdf⟩

end TauCeti.Probability
