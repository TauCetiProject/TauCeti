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
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Probability.Concentration.Poincare.Gaussian.ContDiff
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import TauCeti.Probability.OrnsteinUhlenbeck.DirichletForm

/-!
# Dirichlet form and spectral gap of an isotropic Gaussian law

For `v ≥ 0` the centred Gaussian law `N(0, v I)` on `EuclideanSpace ℝ ι` is reversible for the
operator `f ↦ v Δ f - Df(x) x`, the Ornstein–Uhlenbeck generator at temperature `v`. This file
proves the Green formula `∫ g (v Δ f - Df(x) x) = -v ∫ ⟪∇ g, ∇ f⟫` and the Poincaré inequality
`Var f ≤ v ∫ ‖Df‖²` for this law, and combines them into the spectral gap
`Var f ≤ -∫ f (v Δ f - Df(x) x)`, whose constant does not depend on `v`.

At `v = 1` these are statements about the standard Gaussian law and
`TauCeti.Probability.ouGenerator`, from which the general case follows by the scaling `x ↦ √v x`.
For `v = 0` the law is the point mass at the origin and all the integrals vanish.

## Main statements

* `TauCeti.Probability.integral_mul_laplacian_sub_fderiv_multivariateGaussian`: the Green formula,
  for functions of polynomial growth.
* `TauCeti.Probability.integral_mul_laplacian_sub_fderiv_multivariateGaussian_of_hasCompactSupport`:
  the Green formula for compactly supported `f` and an arbitrary `C¹` function `g`.
* `ContDiff.variance_le_mul_integral_norm_fderiv_sq_multivariateGaussian`: the Poincaré inequality.
* `ContDiff.variance_le_neg_integral_mul_laplacian_sub_fderiv_multivariateGaussian`: the spectral
  gap.

## References

* D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Springer (2014), §2.7.1 and §4.1.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Laplacian
open scoped Gradient RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ℝ}

/-- The law `N(0, v I)` is the image of the standard Gaussian law under `x ↦ √v x`. -/
private theorem multivariateGaussian_smul_one_eq_map (hv : 0 ≤ v) :
    multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) =
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun x ↦ √v • x) := by
  simpa [Real.sq_sqrt hv] using
    EuclideanSpace.multivariateGaussian_sq_smul_one_eq_map_stdGaussian (ι := ι) 0 (√v)

/-- Integrals of continuous functions against `N(0, v I)` as integrals against the standard
Gaussian law. -/
private theorem integral_multivariateGaussian_smul_one (hv : 0 ≤ v) {h : EuclideanSpace ℝ ι → ℝ}
    (hh : Continuous h) :
    ∫ x, h x ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) =
      ∫ x, h (√v • x) ∂stdGaussian (EuclideanSpace ℝ ι) := by
  rw [multivariateGaussian_smul_one_eq_map hv,
    integral_map (by fun_prop) hh.aestronglyMeasurable]

/-- A polynomial bound on `h` gives one on `x ↦ h (√v x)`. -/
private theorem norm_comp_sqrt_smul_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {h : E → F} {C : ℝ} {m : ℕ} (hC : ∀ x, ‖h x‖ ≤ C * (1 + ‖x‖) ^ m)
    (x : E) : ‖h (√v • x)‖ ≤ C * (1 + √v) ^ m * (1 + ‖x‖) ^ m := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine (hC _).trans ?_
  rw [mul_assoc, ← mul_pow, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg v)]
  gcongr
  nlinarith [Real.sqrt_nonneg v, norm_nonneg x]

/-- **The Green formula of `N(0, v I)`**, `v ≥ 0`. Let `g` be of class `C¹` and `f` of class `C²`,
with `Dg` and `D²f` of polynomial growth. Then
`∫ g (v Δ f - Df(x) x) = -v ∫ ⟪∇ g, ∇ f⟫`. -/
theorem integral_mul_laplacian_sub_fderiv_multivariateGaussian (hv : 0 ≤ v)
    {g f : EuclideanSpace ℝ ι → ℝ} (hg : ContDiff ℝ 1 g) {C₁ : ℝ} {m₁ : ℕ}
    (hg' : ∀ x, ‖fderiv ℝ g x‖ ≤ C₁ * (1 + ‖x‖) ^ m₁) (hf : ContDiff ℝ 2 f) {C₂ : ℝ} {m₂ : ℕ}
    (hf'' : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C₂ * (1 + ‖x‖) ^ m₂) :
    ∫ x, g x * (v * Δ f x - fderiv ℝ f x x)
        ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) =
      -(v * ∫ x, ⟪∇ g x, ∇ f x⟫ ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ))) := by
  have hdg (x : EuclideanSpace ℝ ι) : ‖fderiv ℝ (fun y ↦ g (√v • y)) x‖ ≤
      √v * (C₁ * (1 + √v) ^ m₁) * (1 + ‖x‖) ^ m₁ := by
    rw [norm_fderiv_comp_smul, abs_of_nonneg (Real.sqrt_nonneg v), mul_assoc]
    gcongr
    exact norm_comp_sqrt_smul_le hg' x
  have hdf (x : EuclideanSpace ℝ ι) : ‖iteratedFDeriv ℝ 2 (fun y ↦ f (√v • y)) x‖ ≤
      v * (C₂ * (1 + √v) ^ m₂) * (1 + ‖x‖) ^ m₂ := by
    rw [iteratedFDeriv_comp_const_smul _ hf, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.sq_sqrt hv, mul_assoc]
    gcongr
    exact norm_comp_sqrt_smul_le hf'' x
  have hg₁ : ContDiff ℝ 1 (fun y ↦ g (√v • y)) := hg.comp (contDiff_const_smul _)
  have hf₂ : ContDiff ℝ 2 (fun y ↦ f (√v • y)) := hf.comp (contDiff_const_smul _)
  have hgr := hg.continuous_gradient one_ne_zero
  have hfr := hf.continuous_gradient two_ne_zero
  have hL : Continuous fun x ↦ g x * (v * Δ f x - fderiv ℝ f x x) :=
    hg.continuous.mul ((hf.continuous_laplacian.const_mul v).sub
      ((hf.continuous_fderiv two_ne_zero).clm_apply continuous_id))
  -- Both sides are integrals against the standard Gaussian law of `g ∘ √v` and `f ∘ √v`.
  rw [integral_multivariateGaussian_smul_one hv hL,
    integral_multivariateGaussian_smul_one hv (by fun_prop), ← integral_const_mul]
  have h := integral_mul_ouGenerator (hg₁.differentiable one_ne_zero) hdg
    ((hf₂.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) hdf
  convert h using 3 with x
  · rw [ouGenerator_eq_laplacian_sub_fderiv, laplacian_comp_smul_right, fderiv_comp_smul,
      Real.sq_sqrt hv]
    simp
  · ext x
    simp_rw [gradient, fderiv_comp_smul, map_smul, real_inner_smul_left, real_inner_smul_right]
    rw [← mul_assoc, Real.mul_self_sqrt hv]

/-- **The Green formula of `N(0, v I)`**, `v ≥ 0`, for a compactly supported function `f` of class
`C²` and an arbitrary function `g` of class `C¹`: `∫ g (v Δ f - Df(x) x) = -v ∫ ⟪∇ g, ∇ f⟫`. -/
theorem integral_mul_laplacian_sub_fderiv_multivariateGaussian_of_hasCompactSupport (hv : 0 ≤ v)
    {g f : EuclideanSpace ℝ ι → ℝ} (hg : ContDiff ℝ 1 g) (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) :
    ∫ x, g x * (v * Δ f x - fderiv ℝ f x x)
        ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) =
      -(v * ∫ x, ⟪∇ g x, ∇ f x⟫ ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ))) := by
  -- Cut `g` off outside a ball containing the support of `f`.
  obtain ⟨R, hR, hfR⟩ : ∃ R > 0, tsupport f ⊆ Metric.ball 0 R := by
    obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_ball 0
    exact ⟨max R 1, by positivity, hR.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  let χ : ContDiffBump (0 : EuclideanSpace ℝ ι) := ⟨R, R + 1, hR, by linarith⟩
  have hχg : ContDiff ℝ 1 (fun x ↦ χ x * g x) := χ.contDiff.mul hg
  have hχgc : HasCompactSupport (fun x ↦ χ x * g x) := χ.hasCompactSupport.mul_right
  obtain ⟨C₁, hC₁⟩ := (hχgc.fderiv ℝ).exists_bound_of_continuous
    (hχg.continuous_fderiv one_ne_zero)
  obtain ⟨C₂, hC₂⟩ := (hfc.iteratedFDeriv 2).exists_bound_of_continuous
    (hf.continuous_iteratedFDeriv le_rfl)
  have h := integral_mul_laplacian_sub_fderiv_multivariateGaussian hv hχg (C₁ := C₁) (m₁ := 0)
    (by simpa using hC₁) hf (C₂ := C₂) (m₂ := 0) (by simpa using hC₂)
  have heq {x : EuclideanSpace ℝ ι} (hx : x ∈ tsupport f) :
      (fun y ↦ χ y * g y) =ᶠ[nhds x] g := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (hfR hx)] with y hy
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
  convert h using 3 with x
  · by_cases hx : x ∈ tsupport f
    · rw [(heq hx).eq_of_nhds]
    · simp [fderiv_of_notMem_tsupport ℝ hx,
        image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (tsupport_laplacian_subset f hx')]
  · congr 1
    ext x
    by_cases hx : x ∈ tsupport f
    · rw [gradient, ← (heq hx).fderiv_eq, ← gradient]
    · simp [gradient_of_notMem_tsupport hx]

/-- **The Poincaré inequality for `N(0, v I)`**, `v ≥ 0`: `Var f ≤ v ∫ ‖Df‖²` for `f` of class `C¹`
whose derivative grows at most polynomially. -/
theorem _root_.ContDiff.variance_le_mul_integral_norm_fderiv_sq_multivariateGaussian (hv : 0 ≤ v)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 1 f)
    (hf' : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ m) :
    variance f (multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ))) ≤
      v * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) := by
  obtain ⟨C, m, hC⟩ := hf'
  have hf₁ : ContDiff ℝ 1 (fun y ↦ f (√v • y)) := hf.comp (contDiff_const_smul _)
  have h := hf₁.variance_le_integral_norm_fderiv_sq_stdGaussian
    ⟨√v * (C * (1 + √v) ^ m), m, fun x ↦ by
      rw [norm_fderiv_comp_smul, abs_of_nonneg (Real.sqrt_nonneg v), mul_assoc]
      gcongr
      exact norm_comp_sqrt_smul_le hC x⟩
  have := hf.continuous_fderiv one_ne_zero
  rw [integral_multivariateGaussian_smul_one hv (by fun_prop), ← integral_const_mul,
    multivariateGaussian_smul_one_eq_map hv,
    variance_map hf.continuous.aemeasurable (by fun_prop)]
  simpa [norm_fderiv_comp_smul, mul_pow, Real.sq_sqrt hv, Function.comp_def] using h

/-- **The spectral gap of `N(0, v I)`**, `v ≥ 0`: `Var f ≤ -∫ f (v Δ f - Df(x) x)` for `f` of class
`C²` whose second derivative grows at most polynomially. The constant `1` does not depend on `v`
or on the dimension. -/
theorem _root_.ContDiff.variance_le_neg_integral_mul_laplacian_sub_fderiv_multivariateGaussian
    (hv : 0 ≤ v) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) {C : ℝ} {m : ℕ}
    (hf'' : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C * (1 + ‖x‖) ^ m) :
    variance f (multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ))) ≤
      -∫ x, f x * (v * Δ f x - fderiv ℝ f x x)
        ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) := by
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hdf := ((hf.fderiv_right (m := 1) (by norm_num)).differentiable
    one_ne_zero).norm_fderiv_le_mul_one_add_norm_pow_succ hf''
  rw [integral_mul_laplacian_sub_fderiv_multivariateGaussian hv hf₁ hdf hf hf'', neg_neg]
  simpa only [real_inner_self_eq_norm_sq, norm_gradient_eq_norm_fderiv] using
    hf₁.variance_le_mul_integral_norm_fderiv_sq_multivariateGaussian hv ⟨_, _, hdf⟩

end TauCeti.Probability
