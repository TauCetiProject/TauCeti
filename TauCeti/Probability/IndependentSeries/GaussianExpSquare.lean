/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IndependentSeries.ChaosMoments
public import TauCeti.Probability.RandomSums.ExpSquare
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Limit
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Sum.Real
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Exponential square integrability of Gaussian series

Let `gᵢ` be independent real standard Gaussian variables and let `xᵢ` be vectors in a real normed
space `E`. Suppose that the partial sums `Sₙ = ∑ i < n, gᵢ xᵢ` converge in some positive finite
moment to a random vector `S`; they then converge in every positive finite moment, by
`ProbabilityTheory.iIndepFun.memLp_and_tendsto_eLpNorm_partialSum_sub_of_hasLaw_gaussianReal`.
This file determines exactly for which real `δ` the function `exp (δ ‖S‖²)` is integrable:
precisely when `2 δ σ² < 1`, where `σ² = sup {𝔼 f(S)² : ‖f‖ ≤ 1}` is the largest variance of a
scalar projection of `S`. The finite case is
`ProbabilityTheory.iIndepFun.integrable_exp_mul_norm_sq_sum_smul_gaussianReal_iff`.

## Main results

* `ProbabilityTheory.iIndepFun.hasLaw_apply_of_tendsto_eLpNorm_partialSum_sub` and
  `ProbabilityTheory.iIndepFun.hasSum_sq_apply_of_tendsto_eLpNorm_partialSum_sub`: each scalar
  projection `f(S)` is a centred real Gaussian variable whose variance `𝔼 f(S)²` is the sum of the
  series `∑ i, f(xᵢ)²`.
* `ProbabilityTheory.iIndepFun.eLpNorm_sub_partialSum_le_sqrt_mul`: every tail `S - Sₙ` satisfies
  the hypercontractive moment comparison `‖S - Sₙ‖_q ≤ √((q - 1) / (p - 1)) ‖S - Sₙ‖_p` for
  `1 < p ≤ q`.
* `ProbabilityTheory.iIndepFun.eventually_integrable_exp_mul_norm_sq_sub_partialSum`: for every
  `δ`, the tails satisfy `𝔼 exp (δ ‖S - Sₙ‖²) < ∞` for all large `n`.
* `ProbabilityTheory.iIndepFun.integrable_exp_mul_norm_sq_iff_of_tendsto_eLpNorm_partialSum_sub`:
  the exact integrability threshold.

## Implementation notes

For sufficiency, split `S` into the finite head `Sₙ` and the tail `S - Sₙ`. The scalar variances
of the head are at most `σ²`, so the finite threshold applies to it at an exponent slightly larger
than `δ`; the tail has an arbitrarily small second moment and hypercontractive moments, so it
satisfies the exponential square bound at any prescribed exponent once `n` is large. Convexity of
`t ↦ exp t` and of the square then combines the two bounds. For necessity, `f(S)` has the law of
a centred Gaussian with variance `v`, whose exponential square moment is `(1 - 2 δ v) ^ (-1/2)`.
Bounding these moments by `𝔼 exp (δ ‖S‖²)` keeps `2 δ v` uniformly below one, even when the
supremum `σ²` is not attained. Neither direction needs completeness of `E`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.4, pp. 34–37. The exact threshold refines the exponential integrability
  of Gaussian series proved there.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real
open TauCeti.Probability (partialSum partialSum_apply partialSum_sub_partialSum
  aestronglyMeasurable_partialSum memLp_partialSum)
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} {g : ℕ → Ω → ℝ} {S : Ω → E} {r : ℝ}

section Law

/-- The scalar projection `f(S)` of a convergent Gaussian series is the limit in measure of the
centred Gaussian variables `f(Sₙ)` of variances `∑ i < n, f(xᵢ)²`, so it is centred Gaussian and
these variances converge to its variance. -/
private theorem exists_tendsto_sum_sq_apply_and_hasLaw (hi : iIndepFun g μ)
    (hg : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ) (x : ℕ → E) (hr : 0 < r)
    (hS : Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ g i ω • x i) n - S) (.ofReal r) μ) atTop (𝓝 0))
    (f : StrongDual ℝ E) :
    ∃ v : ℝ≥0, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, f (x i) ^ 2) atTop (𝓝 (v : ℝ)) ∧
      HasLaw (fun ω ↦ f (S ω)) (gaussianReal 0 v) μ := by
  have := hi.isProbabilityMeasure
  have hSm := (memLp_and_tendsto_eLpNorm_partialSum_sub_of_hasLaw_gaussianReal hi hg x hr hr
    hS).1.aestronglyMeasurable
  set Z : ℕ → Ω → E := fun i ω ↦ g i ω • x i
  have hfS (n : ℕ) (ω : Ω) :
      f (partialSum Z n ω) = ∑ i ∈ Finset.range n, f (x i) * g i ω := by
    simp [Z, partialSum_apply, map_sum, mul_comm]
  have hlaw (n : ℕ) : HasLaw (fun ω ↦ f (partialSum Z n ω))
      (gaussianReal 0 (∑ i ∈ Finset.range n, ‖f (x i)‖₊ ^ 2)) μ := by
    simp_rw [hfS]
    simpa using (hi.restrict (Finset.range n)).hasLaw_sum_mul_gaussianReal (fun i _ ↦ hg i)
      fun i ↦ f (x i)
  -- `f(Sₙ) → f(S)` in measure, since `f` is Lipschitz with constant `‖f‖`.
  have hmeas : TendstoInMeasure μ (fun n ω ↦ f (partialSum Z n ω)) atTop
      (fun ω ↦ f (S ω)) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.2 hr).ne' ?_
    have hle (n : ℕ) : eLpNorm ((fun ω ↦ f (partialSum Z n ω)) - fun ω ↦ f (S ω)) (.ofReal r) μ ≤
        ENNReal.ofReal ‖f‖ * eLpNorm (partialSum Z n - S) (.ofReal r) μ := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hlaw n).aemeasurable.aestronglyMeasurable.sub
        (f.continuous.comp_aestronglyMeasurable hSm)) (.of_forall fun ω ↦ ?_) _
      simpa only [Pi.sub_apply, ← map_sub] using f.le_opNorm _
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖f‖) hS
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le) hle
  have hdist := hmeas.tendstoInDistribution fun n ↦ (hlaw n).aemeasurable
  obtain ⟨m₀, v₀, hm, hv, heq⟩ := exists_tendsto_and_eq_gaussianReal_of_tendsto_charFun
    (l := atTop) (μ := μ.map fun ω ↦ f (S ω)) (m := fun _ ↦ 0)
    (v := fun n ↦ ∑ i ∈ Finset.range n, ‖f (x i)‖₊ ^ 2) fun u ↦ by
      simpa only [(hlaw _).map_eq] using hdist.tendsto_charFun u
  obtain rfl : m₀ = 0 := tendsto_nhds_unique hm tendsto_const_nhds
  refine ⟨v₀, ?_, ⟨hdist.aemeasurable_limit, heq⟩⟩
  simpa [NNReal.coe_sum] using NNReal.tendsto_coe.2 hv

/-- **Scalar projections of Gaussian series are Gaussian.** If the partial sums of
`∑ i, gᵢ xᵢ`, with independent real standard Gaussian coefficients, converge to `S` in some
positive finite moment, then for each continuous linear functional `f` the variable `f(S)` is a
centred real Gaussian variable with variance `𝔼 f(S)²`. -/
theorem hasLaw_apply_of_tendsto_eLpNorm_partialSum_sub (hi : iIndepFun g μ)
    (hg : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ) (x : ℕ → E) (hr : 0 < r)
    (hS : Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ g i ω • x i) n - S) (.ofReal r) μ) atTop (𝓝 0))
    (f : StrongDual ℝ E) :
    HasLaw (fun ω ↦ f (S ω)) (gaussianReal 0 (∫ ω, f (S ω) ^ 2 ∂μ).toNNReal) μ := by
  obtain ⟨v, -, hlaw⟩ := exists_tendsto_sum_sq_apply_and_hasLaw hi hg x hr hS f
  rwa [hlaw.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero, Real.toNNReal_coe]

/-- **Variances of scalar projections of Gaussian series.** If the partial sums of
`∑ i, gᵢ xᵢ`, with independent real standard Gaussian coefficients, converge to `S` in some
positive finite moment, then `∑ i, f(xᵢ)² = 𝔼 f(S)²` for each continuous linear functional
`f`. -/
theorem hasSum_sq_apply_of_tendsto_eLpNorm_partialSum_sub (hi : iIndepFun g μ)
    (hg : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ) (x : ℕ → E) (hr : 0 < r)
    (hS : Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ g i ω • x i) n - S) (.ofReal r) μ) atTop (𝓝 0))
    (f : StrongDual ℝ E) :
    HasSum (fun i ↦ f (x i) ^ 2) (∫ ω, f (S ω) ^ 2 ∂μ) := by
  obtain ⟨v, hv, hlaw⟩ := exists_tendsto_sum_sq_apply_and_hasLaw hi hg x hr hS f
  rw [hlaw.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero]
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ sq_nonneg _) _).2 hv

end Law

section Tail

/-- **Hypercontractivity of the tails of Gaussian series.** If the partial sums `Sₙ` of
`∑ i, gᵢ xᵢ`, with independent real standard Gaussian coefficients, converge to `S` in some
positive finite moment, then every tail satisfies
`‖S - Sₙ‖_q ≤ √((q - 1) / (p - 1)) ‖S - Sₙ‖_p` for `1 < p ≤ q`. For `n = 0` this is the
comparison for `S` itself. -/
theorem eLpNorm_sub_partialSum_le_sqrt_mul (hi : iIndepFun g μ)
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
  refine eLpNorm_le_mul_of_tendsto_eLpNorm_sub (f := fun m ↦ partialSum Z m - partialSum Z n)
    (fun m ↦ (aestronglyMeasurable_partialSum fun i _ ↦ hZ i).sub
      (aestronglyMeasurable_partialSum fun i _ ↦ hZ i))
    (ENNReal.ofReal_pos.2 (by linarith)).ne' _
    (by simpa only [sub_sub_sub_cancel_right] using hconv) ?_
  filter_upwards [eventually_ge_atTop n] with m hnm
  have heq : partialSum Z m - partialSum Z n = fun ω ↦ ∑ i ∈ Finset.Ico n m, g i ω • x i := by
    ext ω
    exact partialSum_sub_partialSum Z hnm ω
  rw [heq, ← ENNReal.ofReal.eq_1]
  simpa only [← Finset.sum_coe_sort (Finset.Ico n m), Finset.restrict_def] using
    (hi.restrict (Finset.Ico n m)).eLpNorm_sum_smul_gaussianReal_le_sqrt_mul (fun i ↦ hg i) hp hpq
      fun i ↦ x i

/-- **Exponential square integrability of the tails of Gaussian series.** If the partial sums
`Sₙ` of `∑ i, gᵢ xᵢ`, with independent real standard Gaussian coefficients, converge to `S` in
some positive finite moment, then for every real `δ` the function `exp (δ ‖S - Sₙ‖²)` is
integrable for all sufficiently large `n`. -/
theorem eventually_integrable_exp_mul_norm_sq_sub_partialSum (hi : iIndepFun g μ)
    (hg : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ) (x : ℕ → E) (hr : 0 < r)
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
  refine hT.aestronglyMeasurable.integrable_exp_mul_norm_sq_of_eLpNorm_le_sqrt_mul prob_le_one
    hT.eLpNorm_ne_top (fun (k : ℕ) hk ↦ ?_) hn
  have hk' : (2 : ℝ) ≤ 2 * k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h := eLpNorm_sub_partialSum_le_sqrt_mul hi hg x hr hS one_lt_two hk' n
  rwa [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast,
    show (2 : ℝ) - 1 = 1 by norm_num, div_one] at h

end Tail

section Threshold

/-- **Necessity for one functional.** If `exp (δ ‖S‖²)` is integrable with mean `M`, `δ > 0`, then
every scalar projection `f(S)`, `‖f‖ ≤ 1`, of a convergent Gaussian series has variance `v` with
`2 δ v ≤ 1 - M⁻²`: the Gaussian moment `𝔼 exp (δ f(S)²) = (1 - 2 δ v) ^ (-1/2)` is at most `M`. -/
private theorem two_mul_mul_integral_sq_apply_le (hi : iIndepFun g μ)
    (hg : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ) (x : ℕ → E) (hr : 0 < r)
    (hS : Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ g i ω • x i) n - S) (.ofReal r) μ) atTop (𝓝 0)) {δ : ℝ}
    (hδ : 0 < δ) (hint : Integrable (fun ω ↦ exp (δ * ‖S ω‖ ^ 2)) μ) (f : StrongDual ℝ E)
    (hf : ‖f‖ ≤ 1) :
    2 * δ * ∫ ω, f (S ω) ^ 2 ∂μ ≤ 1 - ((∫ ω, exp (δ * ‖S ω‖ ^ 2) ∂μ) ^ 2)⁻¹ := by
  have hY := hasLaw_apply_of_tendsto_eLpNorm_partialSum_sub hi hg x hr hS f
  have hle (ω : Ω) : exp (δ * f (S ω) ^ 2) ≤ exp (δ * ‖S ω‖ ^ 2) := by
    refine exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hδ.le)
    rw [← sq_abs, ← norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((f.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hf)) 2
  have hYi : Integrable (fun ω ↦ exp (δ * f (S ω) ^ 2)) μ :=
    hint.mono' (continuous_exp.comp_aestronglyMeasurable
      ((hY.aemeasurable.pow_const 2).const_mul δ).aestronglyMeasurable)
      (.of_forall fun ω ↦ by rw [norm_of_nonneg (exp_pos _).le]; exact hle ω)
  have hlt := (hY.integrable_exp_mul_sq_gaussianReal_iff δ).1 hYi
  have hM := hY.integral_exp_mul_sq_gaussianReal hlt ▸ integral_mono hYi hint hle
  rw [Real.coe_toNNReal _ (integral_nonneg fun _ ↦ sq_nonneg _)] at hlt hM
  -- Invert `u ^ (-1/2) ≤ M` for `u = 1 - 2 δ v > 0`.
  set u := 1 - 2 * δ * ∫ ω, f (S ω) ^ 2 ∂μ
  have hu0 : 0 < u := by linarith
  rw [neg_div, rpow_neg hu0.le, ← sqrt_eq_rpow] at hM
  have hsq := pow_le_pow_left₀ (by positivity) hM 2
  rw [inv_pow, sq_sqrt hu0.le] at hsq
  have := inv_anti₀ (by positivity) hsq
  rw [inv_inv] at this
  linarith

/-- The weak `L²` norm of the first `n` coefficients of a convergent Gaussian series is bounded by
every common upper bound of the variances of the scalar projections `f(S)`, `‖f‖ ≤ 1`. -/
private theorem weakLpNorm_range_sq_le (hi : iIndepFun g μ)
    (hg : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ) (x : ℕ → E) (hr : 0 < r)
    (hS : Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ g i ω • x i) n - S) (.ofReal r) μ) atTop (𝓝 0)) {c : ℝ}
    (hc : ∀ f : StrongDual ℝ E, ‖f‖ ≤ 1 → ∫ ω, f (S ω) ^ 2 ∂μ ≤ c) (n : ℕ) :
    TauCeti.weakLpNorm (𝕜 := ℝ) 2 (fun i : Finset.range n ↦ x i) ^ 2 ≤ c := by
  obtain ⟨f, hf, hfW⟩ :=
    TauCeti.exists_norm_le_one_norm_eval_eq_weakLpNorm (𝕜 := ℝ) 2 fun i : Finset.range n ↦ x i
  rw [← hfW, EuclideanSpace.real_norm_sq_eq,
    Finset.sum_coe_sort (Finset.range n) fun i ↦ f (x i) ^ 2]
  exact (sum_le_hasSum _ (fun i _ ↦ sq_nonneg _)
    (hasSum_sq_apply_of_tendsto_eLpNorm_partialSum_sub hi hg x hr hS f)).trans (hc f hf)

/-- **Sufficiency.** If every scalar projection `f(S)`, `‖f‖ ≤ 1`, of a convergent Gaussian series
has variance at most `c`, then `exp (δ ‖S‖²)` is integrable whenever `2 δ c < 1`. -/
private theorem integrable_exp_mul_norm_sq_of_forall_le (hi : iIndepFun g μ)
    (hg : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ) (x : ℕ → E) (hr : 0 < r)
    (hS : Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ g i ω • x i) n - S) (.ofReal r) μ) atTop (𝓝 0)) {c δ : ℝ}
    (hc : ∀ f : StrongDual ℝ E, ‖f‖ ≤ 1 → ∫ ω, f (S ω) ^ 2 ∂μ ≤ c) (hδc : 2 * δ * c < 1) :
    Integrable (fun ω ↦ exp (δ * ‖S ω‖ ^ 2)) μ := by
  have := hi.isProbabilityMeasure
  have hSm := (memLp_and_tendsto_eLpNorm_partialSum_sub_of_hasLaw_gaussianReal hi hg x hr hr
    hS).1.aestronglyMeasurable
  rcases le_or_gt δ 0 with hδ | hδ
  · exact TauCeti.integrable_exp_mul_of_ge δ 0 hδ (hSm.norm.pow 2).aemeasurable
      (.of_forall fun _ ↦ sq_nonneg _)
  have hc0 : 0 ≤ c := by simpa using hc 0 (by simp)
  -- Split `S` at a weight `θ ∈ (0, 1)` with `2 δ c < θ ^ 2`.
  set θ := (1 + 2 * δ * c) / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by linarith
  have hθc : 2 * δ * c < θ ^ 2 := by nlinarith
  set Z : ℕ → Ω → E := fun i ω ↦ g i ω • x i
  obtain ⟨n, htail⟩ :=
    (eventually_integrable_exp_mul_norm_sq_sub_partialSum hi hg x hr hS (δ / (1 - θ) ^ 2)).exists
  -- The head `Sₙ` is a finite Gaussian sum whose weak `L²` norm is at most `√c`.
  have hhead := ((hi.restrict (Finset.range n)).integrable_exp_mul_norm_sq_sum_smul_gaussianReal_iff
    (fun i ↦ hg i) (fun i ↦ x i) (δ / θ ^ 2)).2 <|
    calc 2 * (δ / θ ^ 2) * _ ≤ 2 * (δ / θ ^ 2) * c := by
          gcongr
          exact weakLpNorm_range_sq_le hi hg x hr hS hc n
      _ = 2 * δ * c / θ ^ 2 := by ring
      _ < 1 := (div_lt_one (by positivity)).2 hθc
  have hsum (ω : Ω) : ∑ i : Finset.range n, g i ω • x i = partialSum Z n ω := by
    rw [partialSum_apply]
    exact Finset.sum_coe_sort (Finset.range n) fun i ↦ g i ω • x i
  simp only [Finset.restrict_def, hsum] at hhead
  refine ((hhead.const_mul θ).add (htail.const_mul (1 - θ))).mono'
    (continuous_exp.comp_aestronglyMeasurable ((hSm.norm.pow 2).const_mul δ))
    (.of_forall fun ω ↦ ?_)
  rw [norm_of_nonneg (exp_pos _).le]
  -- Convexity of the square and of `exp` bound the whole sum by the head and the tail.
  set a := partialSum Z n ω
  set b := S ω - a
  have hab : ‖S ω‖ ^ 2 ≤ ‖a‖ ^ 2 / θ + ‖b‖ ^ 2 / (1 - θ) := by
    have h1θ : 0 < 1 - θ := by linarith
    calc ‖S ω‖ ^ 2 = ‖a + b‖ ^ 2 := by rw [add_sub_cancel]
      _ ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
      _ ≤ ‖a‖ ^ 2 / θ + ‖b‖ ^ 2 / (1 - θ) := by
        rw [div_add_div _ _ hθ0.ne' h1θ.ne', le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (‖a‖ * (1 - θ) - ‖b‖ * θ)]
  calc exp (δ * ‖S ω‖ ^ 2)
      ≤ exp (θ * (δ / θ ^ 2 * ‖a‖ ^ 2) + (1 - θ) * (δ / (1 - θ) ^ 2 * ‖b‖ ^ 2)) := by
        gcongr
        have h1θ : (1 - θ) ≠ 0 := by linarith
        calc δ * ‖S ω‖ ^ 2 ≤ δ * (‖a‖ ^ 2 / θ + ‖b‖ ^ 2 / (1 - θ)) := by gcongr
          _ = _ := by field_simp
    _ ≤ θ * exp (δ / θ ^ 2 * ‖a‖ ^ 2) + (1 - θ) * exp (δ / (1 - θ) ^ 2 * ‖b‖ ^ 2) :=
        convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hθ0.le (by linarith) (by ring)

end Threshold

/-- **Exact exponential square integrability of Gaussian series.** Let the partial sums of
`∑ i, gᵢ xᵢ`, with independent real standard Gaussian coefficients, converge to `S` in some
positive finite moment. Then `exp (δ ‖S‖²)` is integrable exactly when `2 δ σ² < 1`, where
`σ² = sup {𝔼 f(S)² : ‖f‖ ≤ 1}` is the largest variance of a scalar projection of `S`. -/
theorem integrable_exp_mul_norm_sq_iff_of_tendsto_eLpNorm_partialSum_sub (hi : iIndepFun g μ)
    (hg : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ) (x : ℕ → E) (hr : 0 < r)
    (hS : Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ g i ω • x i) n - S) (.ofReal r) μ) atTop (𝓝 0)) (δ : ℝ) :
    Integrable (fun ω ↦ exp (δ * ‖S ω‖ ^ 2)) μ ↔
      2 * δ * (⨆ f : {f : StrongDual ℝ E // ‖f‖ ≤ 1}, ∫ ω, f.val (S ω) ^ 2 ∂μ) < 1 := by
  have := hi.isProbabilityMeasure
  have : Nonempty {f : StrongDual ℝ E // ‖f‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  have hS2 := (memLp_and_tendsto_eLpNorm_partialSum_sub_of_hasLaw_gaussianReal hi hg x hr two_pos
    hS).1
  rw [ENNReal.ofReal_ofNat] at hS2
  -- Pointwise, `f(S)² ≤ ‖S‖²` for `‖f‖ ≤ 1`.
  have hpt (f : StrongDual ℝ E) (hf : ‖f‖ ≤ 1) (ω : Ω) : f (S ω) ^ 2 ≤ ‖S ω‖ ^ 2 := by
    rw [← sq_abs, ← norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((f.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hf)) 2
  have hbdd : BddAbove (Set.range fun f : {f : StrongDual ℝ E // ‖f‖ ≤ 1} ↦
      ∫ ω, f.val (S ω) ^ 2 ∂μ) := by
    refine ⟨∫ ω, ‖S ω‖ ^ 2 ∂μ, ?_⟩
    rintro _ ⟨f, rfl⟩
    exact integral_mono (f.val.comp_memLp' hS2).integrable_sq (hS2.integrable_norm_pow two_ne_zero)
      (hpt f.val f.property)
  constructor
  · intro hint
    have hσ0 : 0 ≤ ⨆ f : {f : StrongDual ℝ E // ‖f‖ ≤ 1}, ∫ ω, f.val (S ω) ^ 2 ∂μ :=
      le_ciSup_of_le hbdd ⟨0, by simp⟩ (by simp)
    rcases le_or_gt δ 0 with hδ | hδ
    · nlinarith
    set M := ∫ ω, exp (δ * ‖S ω‖ ^ 2) ∂μ
    have hM : 0 < M := integral_exp_pos hint
    -- Each scalar variance `v` satisfies `2 δ v ≤ 1 - M⁻²`.
    have hle : (⨆ f : {f : StrongDual ℝ E // ‖f‖ ≤ 1}, ∫ ω, f.val (S ω) ^ 2 ∂μ) ≤
        (1 - (M ^ 2)⁻¹) / (2 * δ) :=
      ciSup_le fun f ↦ (le_div_iff₀ (by positivity)).2 <| by
        simpa only [mul_comm] using
          two_mul_mul_integral_sq_apply_le hi hg x hr hS hδ hint f.val f.property
    have := (le_div_iff₀ (by positivity)).1 hle
    have : 0 < (M ^ 2)⁻¹ := by positivity
    linarith
  · exact fun h ↦ integrable_exp_mul_norm_sq_of_forall_le hi hg x hr hS
      (fun f hf ↦ le_ciSup hbdd ⟨f, hf⟩) h

end ProbabilityTheory.iIndepFun
