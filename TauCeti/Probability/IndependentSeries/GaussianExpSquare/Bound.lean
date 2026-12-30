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
import TauCeti.MeasureTheory.Function.LpSeminorm.BoundedFamily
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Probability.IndependentSeries.LevyEquivalence
import TauCeti.Probability.IndependentSeries.MomentConvergence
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

* `ProbabilityTheory.iIndepFun.iSup_eLpNorm_partialSum_lt_top_of_isStandardGaussianLaw`: almost
  surely bounded partial sums are bounded in every finite moment.
* `ProbabilityTheory.iIndepFun.memLp_and_tendsto_eLpNorm_partialSum_sub_of_isStandardGaussianLaw`:
  convergence in probability implies convergence in every finite moment.
* `ProbabilityTheory.iIndepFun.integrable_exp_mul_norm_sq_of_isStandardGaussianLaw`,
  `ProbabilityTheory.iIndepFun.integral_exp_mul_norm_sq_le_of_isStandardGaussianLaw`: the sharp
  exponential square bound.

## Implementation notes

The partial sums converge almost surely by Lévy's equivalence theorem, hence are almost surely
bounded, and the comparison of their fourth and second moments makes the second moments bounded.
The bound for `S` then follows from the bound for the partial sums, since convergent moment bounds
pass to limits in probability.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 6.4.4, pp. 36–37, where the constant is not optimal.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real
open TauCeti.Probability (partialSum partialSum_apply aestronglyMeasurable_partialSum
  memLp_partialSum)
open scoped ENNReal NNReal Nat Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {a : ℕ → Ω → 𝕜}
  {x : ℕ → E} {S : Ω → E}

private theorem partialSum_smul_eq (a : ℕ → Ω → 𝕜) (x : ℕ → E) (n : ℕ) :
    partialSum (fun i ω ↦ a i ω • x i) n = fun ω ↦ ∑ i : Fin n, a i ω • x i := by
  funext ω
  rw [partialSum_apply, Finset.sum_range]

variable [MeasurableSpace Ω] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure Ω} {ν : Measure 𝕜}

private theorem aestronglyMeasurable_smul (ha : ∀ i, HasLaw (a i) ν μ) (x : ℕ → E) (i : ℕ) :
    AEStronglyMeasurable (fun ω ↦ a i ω • x i) μ :=
  (ha i).aemeasurable.aestronglyMeasurable.smul_const (x i)

/-- The even moments of all partial sums are controlled by their second moments. -/
private theorem eLpNorm_partialSum_smul_le (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ)
    (hν : ν.IsStandardGaussianLaw) (x : ℕ → E) {k : ℕ} (hk : k ≠ 0) (n : ℕ) :
    eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n) (2 * k : ℕ) μ ≤
      ((2 * k - 1 : ℕ)‼ : ℝ≥0) * eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n) 2 μ := by
  have hin := hi.precomp (Fin.val_injective (n := n))
  have h := hin.eLpNorm_sum_smul_two_mul_pow_le_of_isStandardGaussianLaw (fun i ↦ ha i) hν
    (fun i ↦ x i) k
  rw [partialSum_smul_eq, ← ENNReal.pow_le_pow_left_iff (mul_ne_zero two_ne_zero hk), mul_pow]
  refine h.trans ?_
  gcongr
  have h1 : (1 : ℝ≥0∞) ≤ ((2 * k - 1 : ℕ)‼ : ℝ≥0) := by
    exact_mod_cast Nat.doubleFactorial_pos _
  simpa using le_self_pow₀ h1 (mul_ne_zero two_ne_zero hk)

/-- **Almost surely bounded Gaussian partial sums are bounded in every finite moment.** Let the
coefficients `aᵢ` be independent with a common standard Gaussian law over `ℝ` or `ℂ`. If almost
every path of the partial sums of `∑ i, aᵢ xᵢ` is bounded, then the partial sums are bounded in
`Lᵖ` for every `p < ∞`. They need not converge. -/
theorem iSup_eLpNorm_partialSum_lt_top_of_isStandardGaussianLaw (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsStandardGaussianLaw)
    (hb : ∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ n, ‖partialSum (fun i ω ↦ a i ω • x i) n ω‖ ≤ M)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    (⨆ n, eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n) p μ) < ∞ := by
  have := hi.isProbabilityMeasure
  have hf (n : ℕ) : MemLp (partialSum (fun i ω ↦ a i ω • x i) n) 2 μ :=
    memLp_partialSum fun i _ ↦ by
      simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] using
        (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).comp_memLp'
          ((ha i).memLp (hν.memLp_id ENNReal.ofNat_ne_top))
  -- The comparison of fourth and second moments bounds the second moments.
  have h2 : (⨆ n, eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n) 2 μ) < ∞ :=
    iSup_eLpNorm_lt_top_of_eLpNorm_le_mul_of_ae_bounded (q := (2 * 2 : ℕ)) (by norm_num) hf
      (eLpNorm_partialSum_smul_le hi ha hν x two_ne_zero) hb
  -- The even moments bound all the others.
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hp
  have hpk : p ≤ (2 * (k + 1) : ℕ) := hk.le.trans (by exact_mod_cast (by omega))
  refine (iSup_le fun n ↦ ?_).trans_lt
    (ENNReal.mul_lt_top (ENNReal.coe_lt_top (r := ((2 * (k + 1) - 1 : ℕ)‼ : ℝ≥0))) h2)
  refine (eLpNorm_le_eLpNorm_of_exponent_le hpk).trans
    ((eLpNorm_partialSum_smul_le hi ha hν x k.succ_ne_zero n).trans ?_)
  gcongr
  exact le_iSup (fun n ↦ eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n) 2 μ) n

/-- **Convergence in probability of a Gaussian series implies convergence in every moment.** Let
the coefficients `aᵢ` be independent with a common standard Gaussian law over `ℝ` or `ℂ`, and let
the partial sums of `∑ i, aᵢ xᵢ` converge in probability to `S`. Then `S` has finite moments of
every finite order, and the partial sums converge to it in `Lᵖ` for every `0 < p < ∞`. -/
theorem memLp_and_tendsto_eLpNorm_partialSum_sub_of_isStandardGaussianLaw (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsStandardGaussianLaw)
    (hc : TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S) {p : ℝ≥0∞} (hp : 0 < p)
    (hp' : p ≠ ∞) :
    MemLp S p μ ∧ Tendsto
      (fun n ↦ eLpNorm (partialSum (fun i ω ↦ a i ω • x i) n - S) p μ) atTop (𝓝 0) := by
  borelize E
  let _ := NormedSpace.restrictScalars ℝ 𝕜 E
  have hm (i : ℕ) : Measurable fun z : 𝕜 ↦ z • x i := by fun_prop
  have hind : iIndepFun (fun i ω ↦ a i ω • x i) μ := hi.comp (fun i z ↦ z • x i) hm
  have hneg (i : ℕ) : IdentDistrib (fun ω ↦ -(a i ω • x i)) (fun ω ↦ a i ω • x i) μ μ := by
    have h : HasLaw (fun z : 𝕜 ↦ -1 * z) ν ν := ⟨by fun_prop, hν.map_const_mul (by simp)⟩
    simpa [Function.comp_def] using ((h.fun_comp (ha i)).identDistrib (ha i)).comp (hm i)
  refine hind.memLp_and_tendsto_eLpNorm_partialSum_sub_of_bounded (aestronglyMeasurable_smul ha x)
    hneg hc hp hp' (iSup_eLpNorm_partialSum_lt_top_of_isStandardGaussianLaw hi ha hν ?_ hp')
  -- Almost every path converges, so it is bounded.
  filter_upwards [hind.ae_tendsto_partialSum_of_tendstoInMeasure_of_aestronglyMeasurable
    (aestronglyMeasurable_smul ha x) hc] with ω hω
  obtain ⟨M, hM⟩ := hω.norm.bddAbove_range
  exact ⟨M, fun n ↦ hM (Set.mem_range_self n)⟩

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
    rw [partialSum_smul_eq]
    exact hin.eLpNorm_sum_smul_eq_lawNorm (fun i ↦ ha i) 2 fun i ↦ x i
  rw [hv] at hsmall ⊢
  simp only [partialSum_smul_eq]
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
  obtain ⟨hS, hconv⟩ := hi.memLp_and_tendsto_eLpNorm_partialSum_sub_of_isStandardGaussianLaw
    ha hν hc two_pos ENNReal.ofNat_ne_top
  have h := TauCeti.tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (U := S) (Y := 0)
    (by simpa only [eLpNorm_sub_comm S] using hconv)
  simp only [sub_zero] at h
  exact (((ENNReal.tendsto_toReal hS.eLpNorm_ne_top).comp h).pow 2).const_mul (2 * δ)

private theorem lintegral_ofReal_exp_mul_norm_sq_le (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsStandardGaussianLaw)
    (hc : TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : 2 * δ * (eLpNorm S 2 μ).toReal ^ 2 < 1) :
    ∫⁻ ω, ENNReal.ofReal (exp (δ * ‖S ω‖ ^ 2)) ∂μ ≤
      ENNReal.ofReal (√(1 - 2 * δ * (eLpNorm S 2 μ).toReal ^ 2))⁻¹ := by
  have := hi.isProbabilityMeasure
  have hv := hi.tendsto_eLpNorm_partialSum_smul_two ha hν hc δ
  have hexp : Continuous fun y : E ↦ exp (δ * ‖y‖ ^ 2) := by fun_prop
  have hm (n : ℕ) : AEStronglyMeasurable
      (fun ω ↦ exp (δ * ‖partialSum (fun i ω ↦ a i ω • x i) n ω‖ ^ 2)) μ :=
    hexp.comp_aestronglyMeasurable
      (aestronglyMeasurable_partialSum fun i _ ↦ aestronglyMeasurable_smul ha x i)
  have hS := (hi.memLp_and_tendsto_eLpNorm_partialSum_sub_of_isStandardGaussianLaw ha hν hc two_pos
    ENNReal.ofNat_ne_top).1.aestronglyMeasurable
  -- The bounds for the partial sums converge to the bound for `S`, and pass to the limit.
  have h := (hc.continuous_comp hexp (.of_forall hm)).eLpNorm_le_of_tendsto (p := 1)
    (.of_forall hm) ?_ (ENNReal.tendsto_ofReal
      ((hv.const_sub 1).sqrt.inv₀ (sqrt_pos.2 (sub_pos.2 hsmall)).ne'))
  · simpa only [eLpNorm_one_eq_lintegral_eNorm (hexp.comp_aestronglyMeasurable hS),
      Real.eNorm_of_nonneg (exp_pos _).le] using h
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
  have hS := (hi.memLp_and_tendsto_eLpNorm_partialSum_sub_of_isStandardGaussianLaw ha hν hc two_pos
    ENNReal.ofNat_ne_top).1.aestronglyMeasurable
  rcases le_or_gt 0 δ with hδ | hδ
  · refine ⟨continuous_exp.comp_aestronglyMeasurable ((hS.norm.pow 2).const_mul δ),
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (exp_pos _).le)).2 ?_⟩
    exact (hi.lintegral_ofReal_exp_mul_norm_sq_le ha hν hc hδ hsmall).trans_lt
      ENNReal.ofReal_lt_top
  · exact TauCeti.integrable_exp_mul_of_ge δ 0 hδ.le (hS.norm.pow 2).aemeasurable
      (.of_forall fun _ ↦ sq_nonneg _)

/-- **Sharp exponential square bound for Gaussian series.** Let the coefficients `aᵢ` be
independent with a common standard Gaussian law over `ℝ` or `ℂ`, let the partial sums of
`∑ i, aᵢ xᵢ` converge in probability to `S`, and let `v = 𝔼 ‖S‖²`. Then
`𝔼 exp (δ ‖S‖²) ≤ (1 - 2 δ v) ^ (-1/2)` for every `0 ≤ δ` with `2 δ v < 1`. -/
theorem integral_exp_mul_norm_sq_le_of_isStandardGaussianLaw (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsStandardGaussianLaw)
    (hc : TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : 2 * δ * (eLpNorm S 2 μ).toReal ^ 2 < 1) :
    ∫ ω, exp (δ * ‖S ω‖ ^ 2) ∂μ ≤ (√(1 - 2 * δ * (eLpNorm S 2 μ).toReal ^ 2))⁻¹ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal
    (hi.integrable_exp_mul_norm_sq_of_isStandardGaussianLaw ha hν hc hsmall)
    (.of_forall fun _ ↦ (exp_pos _).le)]
  exact hi.lintegral_ofReal_exp_mul_norm_sq_le ha hν hc hδ hsmall

end ProbabilityTheory.iIndepFun
