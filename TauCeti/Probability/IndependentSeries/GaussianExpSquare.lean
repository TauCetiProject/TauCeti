/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Gaussian.Series
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Function.Lp.ScalarEvaluation
import TauCeti.Probability.Distributions.Gaussian.Norm.ExpSquare
import TauCeti.Probability.IndependentSeries.ChaosMoments
import TauCeti.Probability.RandomSums.CoefficientLaw.Gaussian
import TauCeti.Probability.RandomSums.ExpSquare

/-!
# Exponential square integrability of Gaussian series

Let `aᵢ` be independent coefficients with a common standard Gaussian law over `𝕜`, which is `ℝ` or
`ℂ`: real standard Gaussian, or circular Gaussian with second absolute moment one. Let `xᵢ` be
vectors in a seminormed space `E` over `𝕜`, and suppose that the partial sums `Sₙ = ∑ i < n, aᵢ xᵢ`
converge in probability to a random vector `S`. This file determines exactly for which real `δ` the
function `exp (δ ‖S‖²)` is integrable. Let `σ² = sup {𝔼 |f(S)|² : ‖f‖ ≤ 1}` be the supremum of the
second moments of the scalar projections of `S`. The condition is

* `2 δ σ² < 1` for real coefficients, and
* `δ σ² < 1` for circular coefficients.

Both are the inequality `2 δ σ² < 1 + ‖I‖`, where `I` is the imaginary unit of `𝕜`, which is `0`
for `𝕜 = ℝ`. For finite sums see
`ProbabilityTheory.iIndepFun.integrable_exp_mul_norm_sq_sum_smul_gaussianReal_iff` and
`ProbabilityTheory.iIndepFun.integrable_exp_mul_norm_sq_sum_smul_properComplexGaussianScalar_iff`.

## Main results

All in the namespace `ProbabilityTheory.iIndepFun`:

* `iIndepFun.integrable_exp_mul_norm_sq_iff_of_isStandardGaussianLaw`: the exact integrability
  threshold.
* `iIndepFun.eLpNorm_sub_partialSum_le_sqrt_mul_of_hasLaw_gaussianReal`: for real coefficients
  and partial sums that converge in some positive finite moment, every tail `S - Sₙ` satisfies the
  hypercontractive moment comparison `‖S - Sₙ‖_q ≤ √((q - 1) / (p - 1)) ‖S - Sₙ‖_p` for
  `1 < p ≤ q`.
* `iIndepFun.eventually_integrable_exp_mul_norm_sq_sub_partialSum_of_hasLaw_gaussianReal`: under
  the same hypotheses, for every `δ` the tails satisfy `𝔼 exp (δ ‖S - Sₙ‖²) < ∞` for all large `n`.

## Implementation notes

By Lévy's equivalence theorem the partial sums converge almost surely, so `S` is an almost sure
limit of Gaussian vectors and hence Gaussian. The threshold for a Gaussian vector on the real space
underlying `E` is `2 δ τ² < 1`, where `τ²` is the supremum of the variances of real-linear
projections of norm at most one (`ProbabilityTheory.HasGaussianLaw.integrable_exp_mul_norm_sq_iff`).

It remains to compare `τ²` with `σ²`. For a `𝕜`-linear functional `f` the variance of `Re f(Sₙ)` is
`∑ i < n, |f(xᵢ)|² / (1 + ‖I‖)`, which does not change when `f` is multiplied by a unit scalar.
Passing to the limit, `Re f(S)` and `Im f(S)` have the same variance over `ℂ`, so
`𝔼 |f(S)|² = (1 + ‖I‖) 𝔼 (Re f(S))²` over both fields. Every real-linear functional is the real part
of a `𝕜`-linear one of the same norm, so `σ² = (1 + ‖I‖) τ²`. Completeness of `E` is not needed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.4, pp. 34–37. The exact threshold refines the exponential integrability
  of Gaussian series proved there.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real
open TauCeti.Probability (partialSum partialSum_sub_partialSum
  aestronglyMeasurable_partialSum memLp_partialSum)
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Ω → E}

section Tail

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℕ → Ω → ℝ} {r : ℝ}

/-- **Hypercontractivity of the tails of Gaussian series.** If the partial sums `Sₙ` of
`∑ i, gᵢ xᵢ`, with independent real standard Gaussian coefficients, converge to `S` in some
positive finite moment, then every tail satisfies
`‖S - Sₙ‖_q ≤ √((q - 1) / (p - 1)) ‖S - Sₙ‖_p` for `1 < p ≤ q`. For `n = 0` this is the
comparison for `S` itself. -/
theorem eLpNorm_sub_partialSum_le_sqrt_mul_of_hasLaw_gaussianReal (hi : iIndepFun g μ)
    (hg : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ) (x : ℕ → E) (hr : 0 < r)
    (hS : Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ g i ω • x i) n - S) (.ofReal r) μ) atTop (𝓝 0))
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) (n : ℕ) :
    eLpNorm (S - partialSum (fun i ω ↦ g i ω • x i) n) (.ofReal q) μ ≤
      ENNReal.ofReal √((q - 1) / (p - 1)) *
        eLpNorm (S - partialSum (fun i ω ↦ g i ω • x i) n) (.ofReal p) μ := by
  set Z : ℕ → Ω → E := fun i ω ↦ g i ω • x i
  have hZ (i : ℕ) : AEStronglyMeasurable (Z i) μ :=
    (hg i).aemeasurable.aestronglyMeasurable.smul_const (x i)
  have hconv := (memLp_and_tendsto_eLpNorm_partialSum_sub_of_hasLaw_gaussianReal hi hg x hr
    (by linarith : (0 : ℝ) < p) hS).2
  rw [← ENNReal.ofNNReal_toNNReal √((q - 1) / (p - 1))]
  refine eLpNorm_le_mul_of_tendsto_eLpNorm_sub (f := fun m ↦ partialSum Z m - partialSum Z n)
    (fun m ↦ (aestronglyMeasurable_partialSum fun i _ ↦ hZ i).sub
      (aestronglyMeasurable_partialSum fun i _ ↦ hZ i))
    (ENNReal.ofReal_pos.2 (by linarith)).ne' _
    (by simpa only [sub_sub_sub_cancel_right] using hconv) ?_
  filter_upwards [eventually_ge_atTop n] with m hnm
  have heq : partialSum Z m - partialSum Z n = fun ω ↦ ∑ i ∈ Finset.Ico n m, g i ω • x i := by
    ext ω
    exact partialSum_sub_partialSum Z hnm ω
  rw [heq, ENNReal.ofNNReal_toNNReal]
  simpa only [← Finset.sum_coe_sort (Finset.Ico n m), Finset.restrict_def] using
    (hi.restrict (Finset.Ico n m)).eLpNorm_sum_smul_gaussianReal_le_sqrt_mul (fun i ↦ hg i) hp hpq
      fun i ↦ x i

/-- **Exponential square integrability of the tails of Gaussian series.** If the partial sums
`Sₙ` of `∑ i, gᵢ xᵢ`, with independent real standard Gaussian coefficients, converge to `S` in
some positive finite moment, then for every real `δ` the function `exp (δ ‖S - Sₙ‖²)` is
integrable for all sufficiently large `n`. -/
theorem eventually_integrable_exp_mul_norm_sq_sub_partialSum_of_hasLaw_gaussianReal
    (hi : iIndepFun g μ) (hg : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ) (x : ℕ → E) (hr : 0 < r)
    (hS : Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ g i ω • x i) n - S) (.ofReal r) μ) atTop (𝓝 0)) (δ : ℝ) :
    ∀ᶠ n in atTop, Integrable
      (fun ω ↦ exp (δ * ‖S ω - partialSum (fun i ω ↦ g i ω • x i) n ω‖ ^ 2)) μ := by
  have := hi.isProbabilityMeasure
  set Z : ℕ → Ω → E := fun i ω ↦ g i ω • x i
  have hZ (i : ℕ) : MemLp (Z i) 2 μ := by
    simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] using
      (ContinuousLinearMap.toSpanSingleton ℝ (x i)).comp_memLp'
        ((hg i).memLp (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top))
  obtain ⟨hS2, hconv⟩ := memLp_and_tendsto_eLpNorm_partialSum_sub_of_hasLaw_gaussianReal hi hg x
    hr two_pos hS
  rw [ENNReal.ofReal_ofNat] at hS2 hconv
  -- The second moments of the tails tend to zero.
  have ht : Tendsto (fun n ↦ 2 * exp 1 * δ * (eLpNorm (S - partialSum Z n) 2 μ).toReal ^ 2)
      atTop (𝓝 0) := by
    have h0 := ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hconv).pow 2
    simpa [eLpNorm_sub_comm] using h0.const_mul (2 * exp 1 * δ)
  filter_upwards [ht.eventually (gt_mem_nhds one_pos)] with n hn
  have hT := hS2.sub (memLp_partialSum (n := n) fun i _ ↦ hZ i)
  refine hT.integrable_exp_mul_norm_sq_of_eLpNorm_le_sqrt_mul prob_le_one 1
    (fun (k : ℕ) hk ↦ ?_) (by rwa [NNReal.coe_one, one_pow, mul_one])
  have hk' : (2 : ℝ) ≤ 2 * k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h := eLpNorm_sub_partialSum_le_sqrt_mul_of_hasLaw_gaussianReal hi hg x hr hS one_lt_two hk' n
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast,
    show (2 : ℝ) - 1 = 1 by norm_num, div_one] at h
  simpa only [ENNReal.coe_one, one_mul] using h

end Tail

section Threshold

variable {𝕜 : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  {ν : Measure 𝕜} {a : ℕ → Ω → 𝕜} {x : ℕ → E}

/-- **Exact exponential square integrability of Gaussian series.** Let the coefficients `aᵢ` be
independent with a common standard Gaussian law over `𝕜`, which is `ℝ` or `ℂ`, and let the partial
sums of `∑ i, aᵢ xᵢ` converge in probability to `S`. Then `exp (δ ‖S‖²)` is integrable exactly when
`2 δ σ² < 1 + ‖I‖`, where `σ² = sup {𝔼 |f(S)|² : ‖f‖ ≤ 1}` is the supremum of the second moments of
the scalar projections of `S`, which is finite. For real coefficients the condition is
`2 δ σ² < 1`, and for circular coefficients it is `δ σ² < 1`. The seminormed space need not be
complete, and `δ` may be any real number. -/
theorem integrable_exp_mul_norm_sq_iff_of_isStandardGaussianLaw (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsStandardGaussianLaw)
    (hc : TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S) (δ : ℝ) :
    Integrable (fun ω ↦ exp (δ * ‖S ω‖ ^ 2)) μ ↔
      2 * δ * (⨆ f : {f : StrongDual 𝕜 E // ‖f‖ ≤ 1}, ∫ ω, ‖f.val (S ω)‖ ^ 2 ∂μ) <
        1 + ‖(RCLike.I : 𝕜)‖ := by
  borelize E
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  have hSm := hc.aestronglyMeasurable_of_partialSum_smul fun i ↦ (ha i).aemeasurable
  -- Real projections are centred, so their variances are second moments.
  have hvar (φ : StrongDual ℝ E) : Var[fun ω ↦ φ (S ω); μ] = ∫ ω, φ (S ω) ^ 2 ∂μ := by
    refine variance_of_integral_eq_zero
      (φ.continuous.comp_aestronglyMeasurable hSm).aemeasurable ?_
    simpa only [StrongDual.re_extendRCLike_apply] using
      hi.integral_re_apply_eq_zero_of_isStandardGaussianLaw ha hν hc φ.extendRCLike
  have := hν.isGaussian
  have hG := hi.hasGaussianLaw_of_tendstoInMeasure_partialSum_smul
    (fun i ↦ (ha i).hasGaussianLaw) hc
  have hpos : 0 < 1 + ‖(RCLike.I : 𝕜)‖ := by positivity
  rw [hG.integrable_exp_mul_norm_sq_iff hSm, TauCeti.iSup_integral_norm_sq_eq_mul_iSup hpos.le
    fun f _ ↦ hi.integral_norm_sq_apply_eq_mul_integral_re_sq_of_isStandardGaussianLaw ha hν hc f,
    mul_left_comm, mul_lt_iff_lt_one_right hpos]
  simp only [hvar]

end Threshold

end ProbabilityTheory.iIndepFun
