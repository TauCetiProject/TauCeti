/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Probability.IndependentSeries.PartialSum
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.HasLaw
import TauCeti.Probability.IndependentSeries.ChaosMoments.Equivalence
import TauCeti.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.RandomSums.Gaussian.ExpSquare
import TauCeti.Probability.RandomSums.Realization

/-!
# Sharp exponential square bound for Gaussian series

Let `aᵢ` be independent coefficients with a common standard Gaussian law, real or circular with
second absolute moment one, and let `xᵢ` be vectors in a normed space over the same field. If the
partial sums of `∑ i, aᵢ xᵢ` converge in probability to `S`, then they converge to `S` in every
finite moment, and with `v = 𝔼 ‖S‖²`

`𝔼 exp (δ ‖S‖²) ≤ (1 - 2 δ v) ^ (-1/2)` for `0 ≤ δ` with `2 δ v < 1`.

The space need not be complete. The exact set of exponents `δ` with a finite exponential square
moment is determined in `TauCeti.Probability.IndependentSeries.GaussianExpSquare` for real
coefficients and in `TauCeti.Probability.IndependentSeries.GaussianExpSquare.Complex` for circular
ones.

## Main results

* `ProbabilityTheory.iIndepFun.integrable_exp_mul_norm_sq_of_isStandardGaussianLaw`,
  `ProbabilityTheory.iIndepFun.integral_exp_mul_norm_sq_le_of_isStandardGaussianLaw`: the sharp
  exponential square bound.

## Implementation notes

By `TauCeti.Probability.IndependentSeries.ChaosMoments.Equivalence` the partial sums converge to `S`
in the second moment as well. The bound for `S` then follows from the bound for the partial sums,
since convergent moment bounds pass to limits in probability.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 6.4.4, pp. 36–37, where the constant is not optimal.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real
open TauCeti.Probability (partialSum partialSum_eq_sum_fin_val aestronglyMeasurable_partialSum)
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {a : ℕ → Ω → 𝕜}
  {x : ℕ → E} {S : Ω → E}

variable [MeasurableSpace Ω] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure Ω} {ν : Measure 𝕜}

private theorem lintegral_ofReal_exp_mul_norm_sq_partialSum_le (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsStandardGaussianLaw) (x : ℕ → E) (n : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hsmall : 2 * δ * (eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n) 2 μ).toReal ^ 2 < 1) :
    ∫⁻ ω, ENNReal.ofReal (exp (δ * ‖partialSum (fun i ω ↦ a i ω • x i) n ω‖ ^ 2)) ∂μ ≤
      ENNReal.ofReal (√(1 - 2 * δ *
        (eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n) 2 μ).toReal ^ 2))⁻¹ := by
  have hin := hi.precomp (Fin.val_injective (n := n))
  have hv : eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n) 2 μ =
      ν.lawNorm 2 fun i : Fin n ↦ x i := by
    rw [partialSum_eq_sum_fin_val]
    exact hin.eLpNorm_sum_smul_eq_lawNorm (fun i ↦ ha i) 2 fun i ↦ x i
  rw [hv] at hsmall ⊢
  simp only [partialSum_eq_sum_fin_val]
  have hint := hin.integrable_exp_mul_norm_sq_sum_smul_of_isStandardGaussianLaw (fun i ↦ ha i) hν
    (fun i ↦ x i) hsmall
  refine (ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun _ ↦ (exp_pos _).le)).symm.trans_le (ENNReal.ofReal_le_ofReal ?_)
  exact hin.integral_exp_mul_norm_sq_sum_smul_le_of_isStandardGaussianLaw (fun i ↦ ha i) hν
    (fun i ↦ x i) hδ hsmall

/-- The second moments of the partial sums of a convergent Gaussian series converge to the second
moment of its sum. -/
private theorem tendsto_eLpNorm_partialSum_smul_two (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsStandardGaussianLaw)
    (hc : TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S) (δ : ℝ) :
    Tendsto (fun n ↦ 2 * δ * (eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n) 2 μ).toReal ^ 2)
      atTop (𝓝 (2 * δ * (eLpNorm S 2 μ).toReal ^ 2)) := by
  obtain ⟨hS, hconv⟩ :=
  memLp_and_tendsto_eLpNorm_partialSum_sub_of_isUnitLaw_or_isStandardGaussianLaw_of_tendstoInMeasure
    hi ha (.inr hν) hc two_ne_zero ENNReal.ofNat_ne_top
  have h := TauCeti.tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (U := S) (Y := 0)
    (by simpa only [eLpNorm_sub_comm S] using hconv)
  simp only [sub_zero] at h
  exact (((ENNReal.tendsto_toReal hS.eLpNorm_ne_top).comp h).pow 2).const_mul (2 * δ)

private theorem integrable_and_integral_exp_mul_norm_sq_le (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsStandardGaussianLaw)
    (hc : TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : 2 * δ * (eLpNorm S 2 μ).toReal ^ 2 < 1) :
    Integrable (fun ω ↦ exp (δ * ‖S ω‖ ^ 2)) μ ∧
      ∫ ω, exp (δ * ‖S ω‖ ^ 2) ∂μ ≤ (√(1 - 2 * δ * (eLpNorm S 2 μ).toReal ^ 2))⁻¹ := by
  have := hi.isProbabilityMeasure
  have hv := hi.tendsto_eLpNorm_partialSum_smul_two ha hν hc δ
  have hexp : Continuous fun y : E ↦ exp (δ * ‖y‖ ^ 2) := by fun_prop
  have hm (n : ℕ) : AEStronglyMeasurable
      (fun ω ↦ exp (δ * ‖partialSum (fun i ω ↦ a i ω • x i) n ω‖ ^ 2)) μ :=
    hexp.comp_aestronglyMeasurable
      (aestronglyMeasurable_partialSum fun i _ ↦ (ha i).aestronglyMeasurable_smul_const (x i))
  have hS := hexp.comp_aestronglyMeasurable (hc.aestronglyMeasurable fun n ↦
    aestronglyMeasurable_partialSum fun i _ ↦ (ha i).aestronglyMeasurable_smul_const (x i))
  -- The bounds for the partial sums converge to the bound for `S`, and pass to the limit.
  have h := (hc.continuous_comp hexp (.of_forall hm)).eLpNorm_le_of_tendsto (p := 1)
    (.of_forall hm) ?_ (ENNReal.tendsto_ofReal
      ((hv.const_sub 1).sqrt.inv₀ (sqrt_pos.2 (sub_pos.2 hsmall)).ne'))
  · simp only [eLpNorm_one_eq_lintegral_eNorm hS, Real.eNorm_of_nonneg (exp_pos _).le] at h
    exact TauCeti.MeasureTheory.integrable_and_integral_le_of_lintegral_ofReal_le hS
      (.of_forall fun _ ↦ (exp_pos _).le)
      (E := ⟨(√(1 - 2 * δ * (eLpNorm S 2 μ).toReal ^ 2))⁻¹, by positivity⟩)
      (h.trans_eq (ENNReal.ofReal_eq_coe_nnreal _))
  · filter_upwards [hv.eventually_lt_const hsmall] with n hn
    simpa only [eLpNorm_one_eq_lintegral_eNorm (hm n), Real.eNorm_of_nonneg (exp_pos _).le] using
      lintegral_ofReal_exp_mul_norm_sq_partialSum_le hi ha hν x n hδ hn

/-- **Exponential square integrability of Gaussian series.** Let the coefficients `aᵢ` be
independent with a common standard Gaussian law over `ℝ` or `ℂ`, let the partial sums of
`∑ i, aᵢ xᵢ` converge in probability to `S`, and let `v = 𝔼 ‖S‖²`. Then `exp (δ ‖S‖²)` is
integrable for every real `δ` with `2 δ v < 1`. -/
theorem integrable_exp_mul_norm_sq_of_isStandardGaussianLaw (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsStandardGaussianLaw)
    (hc : TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S) {δ : ℝ}
    (hsmall : 2 * δ * (eLpNorm S 2 μ).toReal ^ 2 < 1) :
    Integrable (fun ω ↦ exp (δ * ‖S ω‖ ^ 2)) μ := by
  have := hi.isProbabilityMeasure
  rcases le_or_gt 0 δ with hδ | hδ
  · exact (hi.integrable_and_integral_exp_mul_norm_sq_le ha hν hc hδ hsmall).1
  · have hS := hc.aestronglyMeasurable fun n ↦
      aestronglyMeasurable_partialSum fun i _ ↦ (ha i).aestronglyMeasurable_smul_const (x i)
    exact TauCeti.integrable_exp_mul_of_ge δ 0 hδ.le (hS.norm.pow 2).aemeasurable
      (.of_forall fun _ ↦ sq_nonneg _)

/-- **Sharp exponential square bound for Gaussian series.** Let the coefficients `aᵢ` be
independent with a common standard Gaussian law over `ℝ` or `ℂ`, let the partial sums of
`∑ i, aᵢ xᵢ` converge in probability to `S`, and let `v = 𝔼 ‖S‖²`. Then
`𝔼 exp (δ ‖S‖²) ≤ (1 - 2 δ v) ^ (-1/2)` for every `0 ≤ δ` with `2 δ v < 1`. -/
theorem integral_exp_mul_norm_sq_le_of_isStandardGaussianLaw (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsStandardGaussianLaw)
    (hc : TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : 2 * δ * (eLpNorm S 2 μ).toReal ^ 2 < 1) :
    ∫ ω, exp (δ * ‖S ω‖ ^ 2) ∂μ ≤ (√(1 - 2 * δ * (eLpNorm S 2 μ).toReal ^ 2))⁻¹ :=
  (hi.integrable_and_integral_exp_mul_norm_sq_le ha hν hc hδ hsmall).2

end ProbabilityTheory.iIndepFun
