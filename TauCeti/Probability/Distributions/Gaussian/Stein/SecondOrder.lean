/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Stein.Classes
public import TauCeti.Probability.Distributions.Gaussian.Stein.Factor
public import TauCeti.Probability.Distributions.Gaussian.Stein.Wasserstein
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth
import TauCeti.Probability.Distributions.Gaussian.Integrable

/-!
# Distances to the normal law through the Gaussian Stein factor

Let `Z` be a standard Gaussian vector in a finite-dimensional real inner product space and `g` a
centred `C¹` function whose gradient grows at most polynomially, with Stein factor
`T_g = gaussianSteinFactor g`. By the covariance representation
`E[g(Z) f(g(Z))] = E[f'(g(Z)) T_g(Z)]`, the Stein operator `v f' - x f` of the centred normal
law of variance `v`, integrated against the law of `g(Z)`, is `E[f'(g(Z)) (v - T_g(Z))]`. A bound
`|f'| ≤ B` turns it into `B E|v - T_g(Z)|`. With the Stein classes of the total variation and of
the Wasserstein distance this gives

* `tvDist (g(Z), N(0, v)) ≤ (4 / v) E|v - T_g(Z)|` for every `v > 0`, and
* `W₁ (g(Z), N(0, 1)) ≤ √(2/π) E|1 - T_g(Z)|`.

Neither bound assumes that `v` is the variance of `g(Z)`. They are the step from the Stein factor
to distances in the second-order Poincaré inequalities, which then bound `E|v - T_g(Z)|` by the
first and second derivatives of `g`.

## Main results

* `ContDiff.abs_integral_stein_map_stdGaussian_le`: the Stein operator against the law of `g(Z)`
  is at most `B E|v - T_g(Z)|` for a `C¹` test function with `|f'| ≤ B`.
* `ContDiff.tvDist_map_stdGaussian_le_integral_gaussianSteinFactor`: the total variation bound.
* `ContDiff.wassersteinEDist_map_stdGaussian_le_integral_gaussianSteinFactor`: the
  Wasserstein bound.

## References

* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus: From Stein's Method
  to Universality*, Cambridge Tracts in Mathematics 192, Cambridge University Press, 2012,
  Section 5.3 and Theorem 5.3.3, p. 103.
* S. Chatterjee, *Fluctuations of eigenvalues and second order Poincaré inequalities*, Probab.
  Theory Related Fields 143 (2009), 1–40.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The Stein operator against the law of a function of a Gaussian vector.** For a centred
`C¹` function `g` with polynomially growing gradient, `Z` standard Gaussian, any `v` and a `C¹`
function `f` with `|f'| ≤ B`, `|E[v f'(g(Z)) - g(Z) f(g(Z))]| ≤ B E|v - T_g(Z)|`, where `T_g` is
the Stein factor of `g`. -/
theorem _root_.ContDiff.abs_integral_stein_map_stdGaussian_le {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hg' : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖) ^ m)
    (hg0 : ∫ x, g x ∂stdGaussian E = 0) (v : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {B : ℝ}
    (hB : ∀ y, |deriv f y| ≤ B) :
    |∫ y, (v * deriv f y - y * f y) ∂(stdGaussian E).map g| ≤
      B * ∫ x, |v - gaussianSteinFactor g x| ∂stdGaussian E := by
  obtain ⟨C, m, hC⟩ := hg'
  have hgc := hg.continuous
  have hf'c : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hT := integrable_gaussianSteinFactor ⟨C, m, hC⟩
  have hB' : ∀ᵐ x ∂stdGaussian E, ‖deriv f (g x)‖ ≤ B := .of_forall fun x ↦ hB (g x)
  -- integrability of the three terms
  have hgf : Integrable (fun x ↦ g x * f (g x)) (stdGaussian E) :=
    IsGaussian.integrable_of_norm_le_mul_one_add_norm_pow
      (hgc.mul (hf.continuous.comp hgc)).aestronglyMeasurable
      (TauCeti.norm_mul_le_mul_one_add_norm_pow_add
        ((hg.differentiable one_ne_zero).norm_le_mul_one_add_norm_pow_succ hC)
        ((hg.differentiable one_ne_zero).norm_comp_le_mul_one_add_norm_pow_succ
          (hf.differentiable one_ne_zero) hC
          fun y ↦ norm_deriv_eq_norm_fderiv.symm.trans_le (hB y)))
  have hf'g : Integrable (fun x ↦ v * deriv f (g x)) (stdGaussian E) :=
    ((integrable_const v).bdd_mul (hf'c.comp hgc).aestronglyMeasurable hB').congr
      (.of_forall fun x ↦ mul_comm _ _)
  have hf'T : Integrable (fun x ↦ deriv f (g x) * gaussianSteinFactor g x) (stdGaussian E) :=
    hT.bdd_mul (hf'c.comp hgc).aestronglyMeasurable hB'
  -- the covariance representation turns the Stein operator into `E[f'(g(Z)) (v - T_g(Z))]`
  have heq : ∫ x, (v * deriv f (g x) - g x * f (g x)) ∂stdGaussian E =
      ∫ x, deriv f (g x) * (v - gaussianSteinFactor g x) ∂stdGaussian E := by
    rw [integral_sub hf'g hgf, hg.integral_mul_comp_stdGaussian ⟨C, m, hC⟩ hg0 hf ⟨B, hB⟩,
      ← integral_sub hf'g hf'T]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  have hfc := hf.continuous
  rw [integral_map hgc.aemeasurable
    (by fun_prop : Continuous fun y ↦ v * deriv f y - y * f y).aestronglyMeasurable,
    heq, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((integrable_const v).sub hT).abs.const_mul B)
    (hB'.mono fun x hx ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs (v - _)]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- **Total variation to a normal law through the Stein factor.** For a centred `C¹` function `g`
with polynomially growing gradient and `Z` standard Gaussian, the total variation distance from
the law of `g(Z)` to `N(0, v)`, for any `v > 0`, is at most `(4 / v) E|v - T_g(Z)|`, where `T_g`
is the Stein factor of `g`. -/
theorem _root_.ContDiff.tvDist_map_stdGaussian_le_integral_gaussianSteinFactor {g : E → ℝ}
    (hg : ContDiff ℝ 1 g) (hg' : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖) ^ m)
    (hg0 : ∫ x, g x ∂stdGaussian E = 0) {v : ℝ≥0} (hv : v ≠ 0) :
    tvDist ((stdGaussian E).map g) (gaussianReal 0 v) ≤
      4 / v * ∫ x, |v - gaussianSteinFactor g x| ∂stdGaussian E := by
  have hsup : ⨆ f ∈ tvSteinClass v,
      ENNReal.ofReal |∫ y, ((v : ℝ) * deriv f y - y * f y) ∂(stdGaussian E).map g| ≤
        ENNReal.ofReal (2 / v * ∫ x, |(v : ℝ) - gaussianSteinFactor g x| ∂stdGaussian E) :=
    iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal
      (hg.abs_integral_stein_map_stdGaussian_le hg' hg0 v (mem_tvSteinClass.1 hf).1
        (mem_tvSteinClass.1 hf).2.2)
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((tvDist_le_iSup_tvSteinClass _ hv).trans
    ((mul_le_mul_right hsup 2).trans_eq ?_))
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
  ring_nf

/-- **Wasserstein distance to the standard normal law through the Stein factor.** For a centred
`C¹` function `g` with polynomially growing gradient and `Z` standard Gaussian, the Wasserstein
distance `W₁` from the law of `g(Z)` to `N(0, 1)` is at most `√(2/π) E|1 - T_g(Z)|`, where `T_g`
is the Stein factor of `g`. -/
theorem _root_.ContDiff.wassersteinEDist_map_stdGaussian_le_integral_gaussianSteinFactor
    {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hg' : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖) ^ m)
    (hg0 : ∫ x, g x ∂stdGaussian E = 0) :
    wassersteinEDist 1 ((stdGaussian E).map g) (gaussianReal 0 1) ≤
      ENNReal.ofReal (√(2 / π) * ∫ x, |1 - gaussianSteinFactor g x| ∂stdGaussian E) := by
  refine (wassersteinEDist_le_iSup_steinClass _).trans (iSup₂_le fun f hf ↦ ?_)
  obtain ⟨hfd, -, hf', hlip⟩ := mem_steinClass.1 hf
  -- a function in the Stein class has a Lipschitz, hence continuous, derivative
  have h := hg.abs_integral_stein_map_stdGaussian_le hg' hg0 1
    (contDiff_one_iff_deriv.2 ⟨hfd, hlip.continuous⟩) hf'
  simp only [one_mul] at h
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal h

end TauCeti.Probability
