/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Weak.Basic
public import TauCeti.Analysis.Normed.Module.GaussianSum.ComplexCovariance
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Exponential square integrability of finite Gaussian sums

For a finite family `x` in a normed space and `δ : ℝ`, the function `exp (δ * ‖S‖ ^ 2)` of the
Gaussian sum `S = ∑ i, gᵢ • xᵢ` is integrable exactly below a threshold set by the largest
scalar variance of `S`. That variance is the square of the weak `L²` norm
`σ = weakLpNorm 2 x`, the supremum of `(∑ i, |f (x i)| ^ 2) ^ (1 / 2)` over functionals of norm at
most one. For independent real standard Gaussian coefficients the condition is
`2 * δ * σ ^ 2 < 1`, and for independent standard circular Gaussian coefficients, with second
absolute moment one, it is `δ * σ ^ 2 < 1`.

Sufficiency follows from the Cauchy–Schwarz bound `‖S‖ ≤ σ * ‖g‖₂` and the exponential moments
of a sum of independent squared Gaussians. For necessity, the weak norm is attained by a
functional `f` of norm at most one, and `exp (δ * f(S) ^ 2)`, respectively the same with the
real part of `f(S)`, is the exponential of a scaled square of a one-dimensional Gaussian. The
circular case uses the existing real Gaussian representation and its weak-norm identity. No
completeness of the normed space is needed, and the family may be empty.

These are the finite-sum cases of the exact exponential integrability of Gaussian series; for a
convergent series the integrability of its finite head is controlled by them.

## Main results

* `TauCeti.integrable_exp_mul_norm_sq_gaussianSumCLM_iff`: real Gaussian coefficients.
* `TauCeti.integrable_exp_mul_norm_sq_complexGaussianSum_iff`: circular Gaussian coefficients.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.4, pp. 34–37. The exact threshold refines the exponential integrability
  of Gaussian sums proved there.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti

variable {ι : Type*} [Fintype ι]

section Real

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Exponential square integrability of real Gaussian sums.** For a finite family `x` and
independent real standard Gaussian coefficients, `exp (δ * ‖∑ i, gᵢ • xᵢ‖ ^ 2)` is integrable
exactly when `2 * δ * σ ^ 2 < 1`, where `σ` is the weak `L²` norm of `x`. -/
theorem integrable_exp_mul_norm_sq_gaussianSumCLM_iff (x : ι → Y) (δ : ℝ) :
    Integrable (fun g ↦ exp (δ * ‖gaussianSumCLM x g‖ ^ 2)) (stdGaussian (EuclideanSpace ℝ ι)) ↔
      2 * δ * weakLpNorm (𝕜 := ℝ) 2 x ^ 2 < 1 := by
  rw [← map_pi_eq_stdGaussian, integrable_map_measure (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, gaussianSumCLM_apply]
  constructor
  · intro hint
    rcases le_or_gt δ 0 with hδ | hδ
    · nlinarith [sq_nonneg (weakLpNorm (𝕜 := ℝ) 2 x)]
    obtain ⟨f, hf, hfW⟩ := exists_norm_le_one_norm_eval_eq_weakLpNorm (𝕜 := ℝ) 2 x
    have hlt := Probability.two_mul_mul_sum_sq_lt_one_of_integrable hδ.le hint
        (fun i ↦ f (x i)) fun u ↦ by
      have heq : ∑ i, f (x i) * u i = f (∑ i, u i • x i) := by
        simp [map_sum, mul_comm]
      rw [heq, ← sq_abs, ← Real.norm_eq_abs]
      gcongr
      exact (f.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hf)
    rw [← hfW, EuclideanSpace.real_norm_sq_eq]
    simpa using hlt
  · intro hW
    refine Probability.integrable_exp_mul_pi_gaussianReal_of_le (c := weakLpNorm (𝕜 := ℝ) 2 x ^ 2)
      (by fun_prop) (fun _ ↦ by positivity) (fun u ↦ ?_) (by linarith)
    calc ‖∑ i, u i • x i‖ ^ 2 ≤ (weakLpNorm (𝕜 := ℝ) 2 x * ‖WithLp.toLp 2 u‖) ^ 2 := by
          gcongr
          exact norm_sum_smul_le_weakLpNorm_two_mul x u
      _ = weakLpNorm (𝕜 := ℝ) 2 x ^ 2 * ∑ i, u i ^ 2 := by
          rw [mul_pow, EuclideanSpace.real_norm_sq_eq]

end Real

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Exponential square integrability of circular Gaussian sums.** For a finite family `x` and
independent standard circular Gaussian coefficients, `exp (δ * ‖∑ i, zᵢ • xᵢ‖ ^ 2)` is
integrable exactly when `δ * σ ^ 2 < 1`, where `σ` is the complex weak `L²` norm of `x`. -/
theorem integrable_exp_mul_norm_sq_complexGaussianSum_iff (x : ι → E) (δ : ℝ) :
    Integrable (fun z : ι → ℂ ↦ exp (δ * ‖∑ i, z i • x i‖ ^ 2))
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) ↔
      δ * weakLpNorm (𝕜 := ℂ) 2 x ^ 2 < 1 := by
  borelize E
  have hm : Measurable (fun v : E ↦ exp (δ * ‖v‖ ^ 2)) := by fun_prop
  have hd := (identDistrib_complexGaussianSum_real x).comp hm
  have hi := hd.integrable_iff
  simp only [Function.comp_def] at hi
  rw [hi, integrable_exp_mul_norm_sq_gaussianSumCLM_iff,
    weakLpNorm_circularRealFamily_sq]
  constructor <;> intro h <;> nlinarith

end Complex

end TauCeti
