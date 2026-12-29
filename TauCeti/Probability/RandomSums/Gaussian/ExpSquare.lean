/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import TauCeti.Probability.RandomSums.CoefficientLaw
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Norm.SecondMoment
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.HasLaw
import TauCeti.Probability.RandomSums.CoefficientLaw.Gaussian
import TauCeti.Probability.RandomSums.Realization

/-!
# Sharp moments of finite Gaussian sums in terms of the second moment

Let `S = ∑ i, aᵢ xᵢ` be a finite sum of vectors in a seminormed space over `ℝ` or `ℂ` whose
coefficients are, on any probability space, independent with a common standard Gaussian law: real
standard Gaussian, or circular Gaussian with second absolute moment one. With `v = 𝔼 ‖S‖²`,

`𝔼 ‖S‖ ^ (2k) ≤ (2k - 1)‼ v ^ k` and `𝔼 exp (δ ‖S‖²) ≤ (1 - 2 δ v) ^ (-1/2)`

for `0 ≤ δ` with `2 δ v < 1`. A single real Gaussian coefficient with a nonzero vector attains
equality in both bounds, so over `ℝ` the constants are optimal.

The coefficient vector is a centred Gaussian measure on a finite-dimensional real space for either
scalar field, and `z ↦ ‖∑ i, zᵢ xᵢ‖` is a continuous seminorm on it, so both bounds are cases of
the ones for Gaussian seminorms. The second moment depends only on the coefficient law, and in the
exponential bounds it is expressed through `MeasureTheory.Measure.lawNorm`.

## Main results

* `ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_two_mul_pow_le_of_isStandardGaussianLaw`: the
  sharp even moments.
* `ProbabilityTheory.iIndepFun.integrable_exp_mul_norm_sq_sum_smul_of_isStandardGaussianLaw`,
  `ProbabilityTheory.iIndepFun.integral_exp_mul_norm_sq_sum_smul_le_of_isStandardGaussianLaw`: the
  sharp exponential square bound.
* `ProbabilityTheory.HasLaw.integral_exp_mul_norm_sq_smul_gaussianReal`: equality for one real
  coefficient.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.2.7, p. 24, where the constant is not optimal.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal Nat

/-- **The exponential square moment of one real Gaussian coefficient.** If `g` is a real standard
Gaussian variable and `x` a vector of a real seminormed space, then
`𝔼 exp (δ ‖g x‖²) = (1 - 2 δ ‖x‖²) ^ (-1/2)`, written with a square root. Hence the exponential
square bound for Gaussian sums is an equality for one real coefficient. When `1 ≤ 2 δ ‖x‖²` the
integrand is not integrable and both sides are `0`. -/
theorem ProbabilityTheory.HasLaw.integral_exp_mul_norm_sq_smul_gaussianReal {Ω E : Type*}
    [MeasurableSpace Ω] [SeminormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {g : Ω → ℝ}
    (hg : HasLaw g (gaussianReal 0 1) μ) (x : E) (δ : ℝ) :
    ∫ ω, exp (δ * ‖g ω • x‖ ^ 2) ∂μ = (√(1 - 2 * δ * ‖x‖ ^ 2))⁻¹ := by
  have h := hg.integral_exp_mul_sq_gaussianReal (δ * ‖x‖ ^ 2)
  rw [NNReal.coe_one, mul_one, ← mul_assoc] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring_nf

namespace ProbabilityTheory.iIndepFun

variable {Ω 𝕜 ι E : Type*} [RCLike 𝕜] [Fintype ι] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

variable (𝕜) in
/-- The seminorm `z ↦ ‖∑ i, z i • x i‖` on the real vector space of coefficient families. -/
private noncomputable def sumSeminorm (x : ι → E) : Seminorm ℝ (ι → 𝕜) :=
  ((normSeminorm 𝕜 E).comp (Fintype.linearCombination 𝕜 x)).restrictScalars ℝ

private theorem coe_sumSeminorm (x : ι → E) :
    ⇑(sumSeminorm 𝕜 x) = fun z ↦ ‖∑ i, z i • x i‖ := rfl

private theorem continuous_sumSeminorm (x : ι → E) : Continuous (sumSeminorm 𝕜 x) := by
  rw [coe_sumSeminorm]
  fun_prop

variable [MeasurableSpace Ω] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure Ω} {ν : Measure 𝕜}
  {a : ι → Ω → 𝕜}

private theorem integral_id_pi_eq_zero [IsProbabilityMeasure ν] (hν : ν.IsStandardGaussianLaw) :
    (Measure.pi fun _ : ι ↦ ν)[id] = 0 := by
  have hint : Integrable (id : 𝕜 → 𝕜) ν := (hν.memLp_id ENNReal.one_ne_top).integrable le_rfl
  funext i
  refine (eval_integral (μ := Measure.pi fun _ : ι ↦ ν) (f := id)
    (fun j ↦ integrable_comp_eval (μ := fun _ : ι ↦ ν) (i := j) (f := id) hint) i).trans ?_
  exact (integral_comp_eval (μ := fun _ : ι ↦ ν) (i := i) (f := id)
    hint.aestronglyMeasurable).trans hν.integral_id

private theorem eLpNorm_sumSeminorm (p : ℝ≥0∞) (x : ι → E) :
    eLpNorm (sumSeminorm 𝕜 x) p (Measure.pi fun _ ↦ ν) = ν.lawNorm p x := by
  have hc : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • x i := by fun_prop
  rw [coe_sumSeminorm, Measure.lawNorm_def]
  refine eLpNorm_congr_eNorm_ae hc.norm.aestronglyMeasurable hc.aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.eNorm_of_nonneg (norm_nonneg _), ofReal_norm]

private theorem integral_sumSeminorm_sq (x : ι → E) :
    ∫ z, sumSeminorm 𝕜 x z ^ 2 ∂Measure.pi (fun _ : ι ↦ ν) = (ν.lawNorm 2 x).toReal ^ 2 := by
  have h := TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow (n := 2) two_ne_zero
    ((continuous_sumSeminorm (𝕜 := 𝕜) x).aestronglyMeasurable (μ := Measure.pi fun _ ↦ ν))
  rw [Nat.cast_ofNat, eLpNorm_sumSeminorm] at h
  rw [← ENNReal.toReal_pow, ← h, integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun _ ↦ sq_nonneg _)
    ((continuous_sumSeminorm x).pow 2).aestronglyMeasurable]
  refine congrArg _ (lintegral_congr fun z ↦ ?_)
  rw [Real.eNorm_of_nonneg (apply_nonneg _ z), ENNReal.ofReal_pow (apply_nonneg _ z)]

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
  rw [hi.eLpNorm_sum_smul_eq_lawNorm ha, hi.eLpNorm_sum_smul_eq_lawNorm ha,
    ← eLpNorm_sumSeminorm, ← eLpNorm_sumSeminorm]
  exact IsGaussian.eLpNorm_seminorm_two_mul_pow_le (integral_id_pi_eq_zero hν)
    (continuous_sumSeminorm x) k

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
  rw [← integral_sumSeminorm_sq] at hsmall
  exact (hi.hasLaw_pi ha).integrable_comp (IsGaussian.integrable_exp_mul_seminorm_sq
    (integral_id_pi_eq_zero hν) (continuous_sumSeminorm x) hsmall)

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
  rw [← integral_sumSeminorm_sq] at hsmall ⊢
  have h := (hi.hasLaw_pi ha).integral_comp (f := fun z ↦ exp (δ * sumSeminorm 𝕜 x z ^ 2))
    (Continuous.aestronglyMeasurable (by have := continuous_sumSeminorm (𝕜 := 𝕜) x; fun_prop))
  exact h.trans_le (IsGaussian.integral_exp_mul_seminorm_sq_le (integral_id_pi_eq_zero hν)
    (continuous_sumSeminorm x) hδ hsmall)

end ProbabilityTheory.iIndepFun
