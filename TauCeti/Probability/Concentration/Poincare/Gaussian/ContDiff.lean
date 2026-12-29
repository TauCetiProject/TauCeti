/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import TauCeti.Probability.Distributions.Gaussian.Stein.Factor
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The Gaussian Poincaré inequality for `C¹` functions of polynomial growth

For a standard Gaussian vector `Z` on a finite-dimensional real inner product space and a `C¹`
function `f` whose derivative grows at most polynomially, `Var f(Z) ≤ E‖Df(Z)‖²`. By scaling, the
law `N(m, v I)` satisfies the inequality with constant `v`.

The canonical inequality `TauCeti.Probability.poincareInequality_stdGaussian` is stated for smooth
test functions; this file reaches `C¹` functions directly, with no smoothing, which is what is
needed to apply the inequality to functions defined by Gaussian integrals, such as the Stein factor
`TauCeti.Probability.gaussianSteinFactor` of a `C²` function.

## Main results

* `ContDiff.variance_le_integral_norm_fderiv_sq_stdGaussian`: the Poincaré inequality.
* `ContDiff.variance_le_mul_integral_norm_fderiv_sq_multivariateGaussian`: the Poincaré inequality
  for `N(m, v I)`.

## Implementation notes

The proof is the covariance representation of `ContDiff.integral_mul_comp_stdGaussian` with
`φ = id`, `TauCeti.Probability.integral_gaussianSteinFactor_eq_integral_sq`, applied to
`f - E f(Z)`: it gives `Var f(Z) = E T_f(Z)`, which
`TauCeti.Probability.integral_gaussianSteinFactor` writes as the integral over `t > 0` of
`e^{-t} E⟪∇f(Z), ∇f(Z_t)⟫` with `Z_t = e^{-t} Z + √(1 - e^{-2t}) Y`. Since `Z_t` is again standard
Gaussian (`ProbabilityTheory.IsGaussian.integral_comp_smul_add_sqrt_smul`), the bound
`⟪a, b⟫ ≤ (‖a‖² + ‖b‖²) / 2` gives `E⟪∇f(Z), ∇f(Z_t)⟫ ≤ E‖∇f(Z)‖²` for every `t`.

## References

* S. Chatterjee, *Fluctuations of eigenvalues and second order Poincaré inequalities*, Probab.
  Theory Related Fields 143 (2009), 1–40.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian correlation `E⟪∇f(Z), ∇f(a Z + √(1 - a²) Y)⟫`, `|a| ≤ 1`, is at most
`E‖∇f(Z)‖²`. -/
private lemma integral_inner_gradient_le {f : E → ℝ} (hf : ContDiff ℝ 1 f) {C : ℝ} {m : ℕ}
    (hC : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ m) {a : ℝ} (ha : |a| ≤ 1) :
    ∫ q, ⟪gradient f q.1, gradient f (a • q.1 + √(1 - a ^ 2) • q.2)⟫
        ∂(stdGaussian E).prod (stdGaussian E) ≤
      ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian E := by
  have hgr := hf.continuous_gradient one_ne_zero
  have hmp : MeasurePreserving (fun q : E × E ↦ a • q.1 + √(1 - a ^ 2) • q.2)
      ((stdGaussian E).prod (stdGaussian E)) (stdGaussian E) :=
    ⟨by fun_prop, IsGaussian.map_smul_add_sqrt_smul_eq_self (by simp) ha⟩
  have hsq : Integrable (fun x ↦ ‖gradient f x‖ ^ 2) (stdGaussian E) := by
    refine IsGaussian.integrable_of_norm_le_mul_one_add_norm_pow (C := C ^ 2) (m := m * 2)
      (by fun_prop) fun x ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), pow_mul, ← mul_pow, norm_gradient_eq_norm_fderiv]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
  have hsq₁ := hsq.comp_fst (stdGaussian E)
  have hsq₂ : Integrable (fun q : E × E ↦ ‖gradient f (a • q.1 + √(1 - a ^ 2) • q.2)‖ ^ 2)
      ((stdGaussian E).prod (stdGaussian E)) := hmp.integrable_comp_of_integrable hsq
  by_cases hi : Integrable (fun q : E × E ↦
      ⟪gradient f q.1, gradient f (a • q.1 + √(1 - a ^ 2) • q.2)⟫)
      ((stdGaussian E).prod (stdGaussian E))
  swap
  · rw [integral_undef hi]
    exact integral_nonneg fun _ ↦ by positivity
  calc _ ≤ ∫ q, (‖gradient f q.1‖ ^ 2 + ‖gradient f (a • q.1 + √(1 - a ^ 2) • q.2)‖ ^ 2) / 2
        ∂(stdGaussian E).prod (stdGaussian E) := by
        refine integral_mono hi ((hsq₁.add hsq₂).div_const 2) fun q ↦ ?_
        have := real_inner_le_norm (gradient f q.1) (gradient f (a • q.1 + √(1 - a ^ 2) • q.2))
        nlinarith [sq_nonneg (‖gradient f q.1‖ - ‖gradient f (a • q.1 + √(1 - a ^ 2) • q.2)‖)]
    _ = ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian E := by
        rw [integral_div, integral_add hsq₁ hsq₂, integral_fun_fst (fun x ↦ ‖gradient f x‖ ^ 2)]
        rw [IsGaussian.integral_comp_smul_add_sqrt_smul (f := fun x ↦ ‖gradient f x‖ ^ 2)
          (by simp) ha (by fun_prop)]
        simp [norm_gradient_eq_norm_fderiv]

/-- **The Gaussian Poincaré inequality for `C¹` functions of polynomial growth.** If `f` is `C¹`
and its derivative grows at most polynomially, then `Var f(Z) ≤ E‖Df(Z)‖²` for a standard Gaussian
vector `Z`. -/
theorem _root_.ContDiff.variance_le_integral_norm_fderiv_sq_stdGaussian {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hf' : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ m) :
    variance f (stdGaussian E) ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian E := by
  obtain ⟨C, m, hC⟩ := hf'
  set γ := stdGaussian E
  set c := ∫ x, f x ∂γ
  have hfi : Integrable f γ :=
    IsGaussian.integrable_of_norm_le_mul_one_add_norm_pow hf.continuous.aestronglyMeasurable
      ((hf.differentiable one_ne_zero).norm_le_mul_one_add_norm_pow_succ hC)
  have hh : ContDiff ℝ 1 (fun x ↦ f x - c) := hf.sub contDiff_const
  have hh0 : ∫ x, (f x - c) ∂γ = 0 := by
    rw [integral_sub hfi (integrable_const c)]
    simp [c]
  have hT : gaussianSteinFactor (fun x ↦ f x - c) = gaussianSteinFactor f := by
    have : gradient (fun x ↦ f x - c) = gradient f := funext fun x ↦ by
      simp only [sub_eq_add_neg, gradient_add_const]
    ext x
    rw [gaussianSteinFactor_def, gaussianSteinFactor_def, this]
  have hcov := integral_gaussianSteinFactor_eq_integral_sq hh
    ⟨C, m, by simpa [fderiv_sub_const] using hC⟩ hh0
  rw [hT] at hcov
  rw [variance_eq_integral hf.continuous.aemeasurable]
  calc ∫ x, (f x - c) ^ 2 ∂γ = ∫ x, gaussianSteinFactor f x ∂γ := hcov.symm
    _ = _ := integral_gaussianSteinFactor hf ⟨C, m, hC⟩
    _ ≤ ∫ t in Ioi 0, exp (-t) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂γ := by
        by_cases hi : IntegrableOn (fun t ↦ exp (-t) * ∫ q, ⟪gradient f q.1,
          gradient f (exp (-t) • q.1 + √(1 - exp (-(2 * t))) • q.2)⟫ ∂γ.prod γ) (Ioi 0)
        · refine setIntegral_mono_on hi ((integrableOn_exp_neg_Ioi 0).mul_const _)
            measurableSet_Ioi fun t ht ↦ ?_
          rw [← neg_mul, ← exp_neg_sq]
          exact mul_le_mul_of_nonneg_left
            (integral_inner_gradient_le hf hC (abs_exp_neg_le_one (le_of_lt ht))) (exp_pos _).le
        · rw [integral_undef hi]
          exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦
            mul_nonneg (exp_pos _).le (integral_nonneg fun x ↦ by positivity)
    _ = ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂γ := by
        rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]

/-- **The Poincaré inequality for `N(m, v I)`**, `v ≥ 0`: `Var f ≤ v ∫ ‖Df‖²` for `f` of class `C¹`
whose derivative grows at most polynomially. -/
theorem _root_.ContDiff.variance_le_mul_integral_norm_fderiv_sq_multivariateGaussian {ι : Type*}
    [Fintype ι] [DecidableEq ι] {v : ℝ} (hv : 0 ≤ v) (m : EuclideanSpace ℝ ι)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 1 f)
    (hf' : ∃ (C : ℝ) (n : ℕ), ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ n) :
    variance f (multivariateGaussian m (v • (1 : Matrix ι ι ℝ))) ≤
      v * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂multivariateGaussian m (v • (1 : Matrix ι ι ℝ)) := by
  obtain ⟨C, n, hC⟩ := hf'
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have hf₁ : ContDiff ℝ 1 (fun y ↦ f (m + √v • y)) :=
    hf.comp (contDiff_const.add (contDiff_const_smul _))
  have h := hf₁.variance_le_integral_norm_fderiv_sq_stdGaussian
    ⟨√v * (C * (1 + ‖m‖ + √v) ^ n), n, fun x ↦ by
      rw [TauCeti.fderiv_comp_add_smul, norm_smul, Real.norm_of_nonneg (sqrt_nonneg v), mul_assoc,
        mul_assoc, ← mul_pow]
      gcongr
      refine (hC _).trans ?_
      gcongr
      have := norm_add_le m (√v • x)
      rw [norm_smul, Real.norm_of_nonneg (sqrt_nonneg v)] at this
      nlinarith [sqrt_nonneg v, norm_nonneg x, norm_nonneg m]⟩
  rw [integral_multivariateGaussian_smul_one hv, ← integral_const_mul,
    multivariateGaussian_smul_one_eq_map hv, variance_map hf.continuous.aemeasurable (by fun_prop)]
  simpa [TauCeti.fderiv_comp_add_smul, norm_smul, mul_pow, Real.sq_sqrt hv, Function.comp_def]
    using h

end TauCeti.Probability
