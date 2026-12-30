/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Probability.Distributions.Gaussian.Norm.SecondMoment
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.RandomSums.CoefficientLaw.Gaussian
import TauCeti.Probability.RandomSums.Norm.Seminorm
import TauCeti.Probability.RandomSums.Realization
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Sharp moments of finite Gaussian sums in terms of the second moment

Let `S = ∑ i, aᵢ xᵢ` be a finite sum of vectors in a seminormed space over `ℝ` or `ℂ` whose
coefficients are, on any probability space, independent with a common standard Gaussian law: real
standard Gaussian, or circular Gaussian with second absolute moment one. With `v = 𝔼 ‖S‖²`,

`𝔼 ‖S‖ ^ (2k) ≤ (2k - 1)‼ v ^ k` and `𝔼 exp (δ ‖S‖²) ≤ (1 - 2 δ v) ^ (-1/2)`

for `0 ≤ δ` with `2 δ v < 1`. A single real Gaussian coefficient with a nonzero vector attains
equality in both bounds, so over `ℝ` the constants are optimal.

The coefficient vector is a centred Gaussian measure on a finite-dimensional real space for either
scalar field, and `z ↦ ‖∑ i, zᵢ xᵢ‖` is a continuous seminorm on it
(`TauCeti.synthesisSeminorm`), so both bounds are cases of the ones for Gaussian seminorms. The
second moment depends only on the coefficient law, and in the exponential bounds it is expressed
through `MeasureTheory.Measure.lawNorm`.

## Main results

* `ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_two_mul_pow_le_of_isStandardGaussianLaw`: the
  sharp even moments.
* `ProbabilityTheory.iIndepFun.integrable_exp_mul_norm_sq_sum_smul_of_isStandardGaussianLaw`,
  `ProbabilityTheory.iIndepFun.integral_exp_mul_norm_sq_sum_smul_le_of_isStandardGaussianLaw`: the
  sharp exponential square bound.
* `ProbabilityTheory.HasLaw.integral_exp_mul_norm_sq_smul_gaussianReal`: equality for one real
  coefficient, centred Gaussian of any variance.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.2.7, p. 24, where the constant is not optimal.
-/

public section

open MeasureTheory ProbabilityTheory Real
open TauCeti (synthesisSeminorm synthesisSeminorm_apply)
open scoped ENNReal NNReal Nat

/-- **The exponential square moment of one real Gaussian coefficient.** Let `g` be a centred real
Gaussian variable of variance `v`, and let `x` be an element of a type with a real scalar action
and a homogeneous norm, for instance a vector of a real seminormed space. Then
`𝔼 exp (δ ‖g x‖²) = (1 - 2 δ ‖x‖² v) ^ (-1/2)`, written with a square root. Hence the exponential
square bound for Gaussian sums is an equality for one real coefficient. When `1 ≤ 2 δ ‖x‖² v` the
integrand is not integrable and both sides are `0`. -/
theorem ProbabilityTheory.HasLaw.integral_exp_mul_norm_sq_smul_gaussianReal {Ω E : Type*}
    [MeasurableSpace Ω] [Norm E] [SMul ℝ E] [NormSMulClass ℝ E] {μ : Measure Ω} {g : Ω → ℝ}
    {v : ℝ≥0} (hg : HasLaw g (gaussianReal 0 v) μ) (x : E) (δ : ℝ) :
    ∫ ω, exp (δ * ‖g ω • x‖ ^ 2) ∂μ = (√(1 - 2 * δ * ‖x‖ ^ 2 * v))⁻¹ := by
  rw [mul_assoc (2 : ℝ), ← hg.integral_exp_mul_sq_gaussianReal]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring_nf

namespace ProbabilityTheory.iIndepFun

variable {Ω 𝕜 ι E : Type*} [RCLike 𝕜] [Fintype ι] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

variable [MeasurableSpace Ω] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure Ω} {ν : Measure 𝕜}
  {a : ι → Ω → 𝕜}

/-- **Sharp even moments of Gaussian sums.** For independent real or complex coefficients `aᵢ`
with a common standard Gaussian law and vectors `xᵢ` in a seminormed space, the sum
`S = ∑ i, aᵢ xᵢ` satisfies `𝔼 ‖S‖ ^ (2k) ≤ (2k - 1)‼ (𝔼 ‖S‖²) ^ k` for every natural number `k`,
stated for the powers of the `L^(2k)` and `L²` norms. -/
theorem eLpNorm_sum_smul_two_mul_pow_le_of_isStandardGaussianLaw (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsStandardGaussianLaw) (x : ι → E) (k : ℕ) :
    eLpNorm (fun ω ↦ ∑ i, a i ω • x i) (2 * k : ℕ) μ ^ (2 * k) ≤
      (2 * k - 1 : ℕ)‼ * eLpNorm (fun ω ↦ ∑ i, a i ω • x i) 2 μ ^ (2 * k) := by
  have := hν.isProbabilityMeasure
  have := hν.isGaussian
  rw [hi.eLpNorm_sum_smul_eq_lawNorm ha, hi.eLpNorm_sum_smul_eq_lawNorm ha]
  simpa only [Seminorm.coe_restrictScalars, Measure.eLpNorm_synthesisSeminorm] using
    IsGaussian.eLpNorm_seminorm_two_mul_pow_le hν.integral_id_pi_eq_zero
      ((synthesisSeminorm 𝕜 x).restrictScalars ℝ).continuous_of_finiteDimensional k

/-- **Exponential square integrability of Gaussian sums.** For independent real or complex
coefficients `aᵢ` with a common standard Gaussian law and vectors `xᵢ` in a seminormed space, let
`v = (ν.lawNorm 2 x) ^ 2` be the second moment of the norm of `∑ i, aᵢ xᵢ`. Then
`exp (δ ‖∑ i, aᵢ xᵢ‖²)` is integrable for every real `δ` with `2 δ v < 1`. -/
theorem integrable_exp_mul_norm_sq_sum_smul_of_isStandardGaussianLaw (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsStandardGaussianLaw) (x : ι → E) {δ : ℝ}
    (hsmall : 2 * δ * (ν.lawNorm 2 x).toReal ^ 2 < 1) :
    Integrable (fun ω ↦ exp (δ * ‖∑ i, a i ω • x i‖ ^ 2)) μ := by
  have := hν.isProbabilityMeasure
  have := hν.isGaussian
  rw [← Measure.integral_synthesisSeminorm_sq] at hsmall
  simpa only [Function.comp_def, Seminorm.coe_restrictScalars, synthesisSeminorm_apply] using
    (hi.hasLaw_pi ha).integrable_comp (IsGaussian.integrable_exp_mul_seminorm_sq
      hν.integral_id_pi_eq_zero
      ((synthesisSeminorm 𝕜 x).restrictScalars ℝ).continuous_of_finiteDimensional hsmall)

/-- **Sharp exponential square bound for Gaussian sums.** For independent real or complex
coefficients `aᵢ` with a common standard Gaussian law and vectors `xᵢ` in a seminormed space, let
`v = (ν.lawNorm 2 x) ^ 2` be the second moment of the norm of `∑ i, aᵢ xᵢ`. Then
`𝔼 exp (δ ‖∑ i, aᵢ xᵢ‖²) ≤ (1 - 2 δ v) ^ (-1/2)` for every `0 ≤ δ` with `2 δ v < 1`. -/
theorem integral_exp_mul_norm_sq_sum_smul_le_of_isStandardGaussianLaw (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsStandardGaussianLaw) (x : ι → E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : 2 * δ * (ν.lawNorm 2 x).toReal ^ 2 < 1) :
    ∫ ω, exp (δ * ‖∑ i, a i ω • x i‖ ^ 2) ∂μ ≤
      (√(1 - 2 * δ * (ν.lawNorm 2 x).toReal ^ 2))⁻¹ := by
  have := hν.isProbabilityMeasure
  have := hν.isGaussian
  rw [← Measure.integral_synthesisSeminorm_sq] at hsmall ⊢
  have hc := ((synthesisSeminorm 𝕜 x).restrictScalars ℝ).continuous_of_finiteDimensional
  have h := (hi.hasLaw_pi ha).integral_comp
    (f := fun z ↦ exp (δ * (synthesisSeminorm 𝕜 x).restrictScalars ℝ z ^ 2))
    (Continuous.aestronglyMeasurable (by fun_prop))
  simpa only [Function.comp_def, Seminorm.coe_restrictScalars, synthesisSeminorm_apply] using
    h.trans_le (IsGaussian.integral_exp_mul_seminorm_sq_le hν.integral_id_pi_eq_zero hc hδ hsmall)

end ProbabilityTheory.iIndepFun
