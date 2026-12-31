/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Stein.Factor
public import TauCeti.Probability.Distributions.Gaussian.Stein.Kernel
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.Stein.Variance

/-!
# Second-order Poincaré inequalities

Let `Z` be a standard Gaussian vector in a finite-dimensional real inner product space and `g` a
centred `C¹` function whose gradient grows at most polynomially, with Stein factor
`T_g = gaussianSteinFactor g`. By the covariance representation
`E[g(Z) f(g(Z))] = E[f'(g(Z)) T_g(Z)]`, the Stein operator `v f' - x f` of the centred normal
law of variance `v`, integrated against the law of `g(Z)`, is `E[f'(g(Z)) (v - T_g(Z))]`. A bound
`|f'| ≤ B` turns it into `B E|v - T_g(Z)|`. With the Stein classes of the total variation and of
the Wasserstein distance this gives

* `tvDist (g(Z), N(0, v)) ≤ (4 / v) E|v - T_g(Z)|` for every `v > 0`, and
* `W₁ (g(Z), N(0, 1)) ≤ √(2/π) E|1 - T_g(Z)|`.

Neither bound assumes that `v` is the variance of `g(Z)`. For a centred `C²` function `g` whose
second derivative grows at most polynomially and `v = E g(Z)²`,
`TauCeti.Probability.integral_abs_sub_gaussianSteinFactor_le` bounds `E|v - T_g(Z)|` by
`(3/2) A`, where `A = (E‖∇²g(Z)‖⁴)^{1/4} (E‖∇g(Z)‖⁴)^{1/4}`. Together they give the
*second-order Poincaré inequalities*, which bound the distance from the law of `g(Z)` to a normal
law by the first and second derivatives of `g` alone:

* `tvDist (g(Z), N(0, v)) ≤ (6 / v) A`, and
* `W₁ (g(Z), N(0, 1)) ≤ (3 / √(2π)) A` when `v = 1`.

## Main results

* `ContDiff.abs_integral_stein_map_stdGaussian_le`: the Stein operator against the law of `g(Z)`
  is at most `B E|v - T_g(Z)|` for a `C¹` test function with `|f'| ≤ B`.
* `ContDiff.tvDist_map_stdGaussian_le_integral_gaussianSteinFactor`: the total variation bound
  through the Stein factor.
* `ContDiff.wassersteinEDist_map_stdGaussian_le_integral_gaussianSteinFactor`: the
  Wasserstein bound through the Stein factor.
* `ContDiff.tvDist_map_stdGaussian_le`: the second-order Poincaré inequality in total variation.
* `ContDiff.wassersteinEDist_map_stdGaussian_le`: the second-order Poincaré inequality in the
  Wasserstein distance.

## References

* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus: From Stein's Method
  to Universality*, Cambridge Tracts in Mathematics 192, Cambridge University Press, 2012,
  Section 5.3, Theorem 5.3.3, p. 103, and Proposition 1.6.1, p. 17.
* S. Chatterjee, *Fluctuations of eigenvalues and second order Poincaré inequalities*, Probab.
  Theory Related Fields 143 (2009), 1–40.
* I. Nourdin, G. Peccati and G. Reinert, *Second order Poincaré inequalities and CLTs on Wiener
  space*, J. Funct. Anal. 257 (2009), 593–609.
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
  exact hg.continuous.aemeasurable.abs_integral_stein_map_le_of_integral_mul_comp_eq
    (integrable_gaussianSteinFactor hg') (.of_forall fun x ↦ hB (g x))
    (hg.integral_mul_comp_stdGaussian hg' hg0 hf ⟨B, hB⟩) v

/-- **Total variation to a normal law through the Stein factor.** For a centred `C¹` function `g`
with polynomially growing gradient and `Z` standard Gaussian, the total variation distance from
the law of `g(Z)` to `N(0, v)`, for any `v > 0`, is at most `(4 / v) E|v - T_g(Z)|`, where `T_g`
is the Stein factor of `g`. -/
theorem _root_.ContDiff.tvDist_map_stdGaussian_le_integral_gaussianSteinFactor {g : E → ℝ}
    (hg : ContDiff ℝ 1 g) (hg' : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖) ^ m)
    (hg0 : ∫ x, g x ∂stdGaussian E = 0) {v : ℝ≥0} (hv : v ≠ 0) :
    tvDist ((stdGaussian E).map g) (gaussianReal 0 v) ≤
      4 / v * ∫ x, |v - gaussianSteinFactor g x| ∂stdGaussian E := by
  refine hg.continuous.aemeasurable.tvDist_map_le_of_integral_mul_comp_eq
    (integrable_gaussianSteinFactor hg') hv fun f hf ↦ ?_
  have hf := mem_tvSteinClass.1 hf
  exact hg.integral_mul_comp_stdGaussian hg' hg0 hf.1 ⟨_, hf.2.2⟩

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
  refine hg.continuous.aemeasurable.wassersteinEDist_map_le_of_integral_mul_comp_eq
    (integrable_gaussianSteinFactor hg') fun f hf ↦ ?_
  obtain ⟨hfd, -, hf', hlip⟩ := mem_steinClass.1 hf
  -- a function in the Stein class has a Lipschitz, hence continuous, derivative
  exact hg.integral_mul_comp_stdGaussian hg' hg0
    (contDiff_one_iff_deriv.2 ⟨hfd, hlip.continuous⟩) ⟨_, hf'⟩

/-- **The second-order Poincaré inequality in total variation.** For a centred `C²` function `g`
whose second derivative grows at most polynomially, `Z` standard Gaussian and `v = E g(Z)²`,
`tvDist (g(Z), N(0, v)) ≤ (6 / v) (E‖∇²g(Z)‖⁴)^{1/4} (E‖∇g(Z)‖⁴)^{1/4}`. If `v = 0`, both sides
are `0`. -/
theorem _root_.ContDiff.tvDist_map_stdGaussian_le {g : E → ℝ} (hg : ContDiff ℝ 2 g)
    (hg2 : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C * (1 + ‖x‖) ^ m)
    (hg0 : ∫ x, g x ∂stdGaussian E = 0) :
    tvDist ((stdGaussian E).map g) (gaussianReal 0 (∫ x, g x ^ 2 ∂stdGaussian E).toNNReal) ≤
      6 / (∫ x, g x ^ 2 ∂stdGaussian E) *
        (∫ x, ‖iteratedFDeriv ℝ 2 g x‖ ^ 4 ∂stdGaussian E) ^ (1 / 4 : ℝ) *
          (∫ x, ‖fderiv ℝ g x‖ ^ 4 ∂stdGaussian E) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, m, hC⟩ := hg2
  -- the first derivative of `g` grows at most polynomially
  have hd : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hK := hd.norm_fderiv_le_mul_one_add_norm_pow_succ hC
  rcases (integral_nonneg fun x ↦ sq_nonneg (g x) :
    0 ≤ ∫ x, g x ^ 2 ∂stdGaussian E).eq_or_lt with hv | hv
  · -- If `v = 0`, then `g(Z) = 0` almost surely, so both laws are the Dirac mass at `0`.
    rw [← hv, div_zero, zero_mul, zero_mul, Real.toNNReal_zero, gaussianReal_zero_var]
    have hgb := (hg.differentiable two_ne_zero).norm_le_mul_one_add_norm_pow_succ hK
    have hint : Integrable (fun x ↦ g x ^ 2) (stdGaussian E) := by
      simpa using IsGaussian.integrable_pow_mul_pow_of_norm_le
        hg.continuous.aestronglyMeasurable hg.continuous.aestronglyMeasurable hgb hgb 2 0
    have hae : g =ᵐ[stdGaussian E] fun _ ↦ 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (g x)) hint).1
        hv.symm] with x hx
      simpa using hx
    rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul, tvDist_self]
  · -- If `v > 0`, combine the Stein bound with the bound on `E|v - T_g(Z)|`.
    have hvne : (∫ x, g x ^ 2 ∂stdGaussian E).toNNReal ≠ 0 := by simpa using hv
    refine ((hg.of_le (by norm_num)).tvDist_map_stdGaussian_le_integral_gaussianSteinFactor
      ⟨_, _, hK⟩ hg0 hvne).trans ?_
    rw [Real.coe_toNNReal _ hv.le]
    exact (mul_le_mul_of_nonneg_left (integral_abs_sub_gaussianSteinFactor_le hg ⟨C, m, hC⟩ hg0)
      (div_pos four_pos hv).le).trans_eq (by ring)

/-- **The second-order Poincaré inequality in the Wasserstein distance.** For a centred `C²`
function `g` whose second derivative grows at most polynomially, `Z` standard Gaussian and
`E g(Z)² = 1`,
`W₁ (g(Z), N(0, 1)) ≤ (3 / √(2π)) (E‖∇²g(Z)‖⁴)^{1/4} (E‖∇g(Z)‖⁴)^{1/4}`. -/
theorem _root_.ContDiff.wassersteinEDist_map_stdGaussian_le {g : E → ℝ} (hg : ContDiff ℝ 2 g)
    (hg2 : ∃ (C : ℝ) (m : ℕ), ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C * (1 + ‖x‖) ^ m)
    (hg0 : ∫ x, g x ∂stdGaussian E = 0) (hv : ∫ x, g x ^ 2 ∂stdGaussian E = 1) :
    wassersteinEDist 1 ((stdGaussian E).map g) (gaussianReal 0 1) ≤
      ENNReal.ofReal (3 / √(2 * π) *
        (∫ x, ‖iteratedFDeriv ℝ 2 g x‖ ^ 4 ∂stdGaussian E) ^ (1 / 4 : ℝ) *
          (∫ x, ‖fderiv ℝ g x‖ ^ 4 ∂stdGaussian E) ^ (1 / 4 : ℝ)) := by
  obtain ⟨C, m, hC⟩ := hg2
  -- the first derivative of `g` grows at most polynomially
  have hd : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hK := hd.norm_fderiv_le_mul_one_add_norm_pow_succ hC
  refine ((hg.of_le (by norm_num)).wassersteinEDist_map_stdGaussian_le_integral_gaussianSteinFactor
    ⟨_, _, hK⟩ hg0).trans (ENNReal.ofReal_le_ofReal ?_)
  have h := integral_abs_sub_gaussianSteinFactor_le hg ⟨C, m, hC⟩ hg0
  rw [hv] at h
  -- `√(2/π) · (3/2) = 3/√(2π)`
  have hc : √(2 / π) * (3 / 2) = 3 / √(2 * π) := by
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
    field_simp
    linarith
  refine (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← hc]
  ring

end TauCeti.Probability
