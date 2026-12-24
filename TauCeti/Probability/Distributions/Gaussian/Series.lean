/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess
import TauCeti.Probability.Distributions.Gaussian.Limit
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Sum.Real
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Gaussian series and Gaussian random power series

Let `a k`, for `k` in a countable type, be real random variables with Gaussian laws. For
coefficients `b k`, the series `∑ k, a k * b k` is a *Gaussian series*. If the `a k` are jointly
Gaussian, then wherever the series converges almost surely its sum is again Gaussian; if they are
moreover independent, its variances and covariances are the series of the variances and covariances
of its terms:

* `ProbabilityTheory.IsGaussianProcess.tsum_mul`: if `∑ k, a k * b t k` converges almost surely
  for every index `t`, the sums form a Gaussian process indexed by `t`;
* `TauCeti.Probability.hasSum_variance_tsum_mul`: the variance of the sum is
  `∑ k, Var[a k] * b k ^ 2`;
* `TauCeti.Probability.hasSum_covariance_tsum_mul`: the covariance of two such sums is
  `∑ k, Var[a k] * b k * b' k`.

No moment assumption is made on the sums: almost sure limits of Gaussian variables are Gaussian,
and their variances are the limits of the variances
(`ProbabilityTheory.tendsto_variance_of_ae_tendsto`).

Convergence in measure suffices for real Gaussian series. Let `gᵢ` be independent real standard
Gaussian variables and `bᵢ` real coefficients. If the partial sums of `∑ i, bᵢ gᵢ` converge in
measure to `Y`, then:

* `ProbabilityTheory.iIndepFun.hasLaw_of_tendstoInMeasure_sum_mul_gaussianReal`: `Y` is a centred
  real Gaussian variable with variance `𝔼 Y²`;
* `ProbabilityTheory.iIndepFun.hasSum_sq_of_tendstoInMeasure_sum_mul_gaussianReal`: this variance
  is the sum of the series `∑ i, bᵢ²`.

Applied to `bᵢ = f(xᵢ)` and `Y = f(S)`, these describe the scalar projections of a series
`∑ i, gᵢ xᵢ` of vectors whose partial sums `Sₙ` satisfy `f(Sₙ) → f(S)` in measure.

For a power series `∑ k, a k * t ^ k` whose second moments satisfy `∑ k, E[a k ²] r ^ (2 k) < ∞`
for every `r < R`, the series converges almost surely, for all `|t| < R` at once
(`MeasureTheory.ae_summable_mul_pow`); independence is not needed for this. For independent
centred Gaussian coefficients `a k` of variances `c k`, the sum is therefore a Gaussian process on
`{t | |t| < R}` with covariance `∑ k, c k (s t) ^ k`
(`TauCeti.Probability.randomPowerSeries_isGaussianProcess`). Random power series of this kind are
the Gaussian random functions whose mean number of real zeros is computed by Edelman and Kostlan.

Counting zeros needs the derivatives of the sum as well:

* `TauCeti.Probability.ae_analyticOnNhd_tsum_mul_pow`: under the same moment condition, almost
  surely the sum `F(t) = ∑' k, a k t ^ k` is analytic on `{t | |t| < R}`;
* `TauCeti.Probability.ae_hasSum_iteratedDeriv_tsum_mul_pow`: almost surely, each derivative
  `F⁽ʲ⁾(t)` is the sum of the termwise differentiated series;
* `TauCeti.Probability.isGaussianProcess_iteratedDeriv_randomPowerSeries`: for independent
  centred Gaussian coefficients, the derivatives `F⁽ʲ⁾(t)` of all orders `j` at all points
  `|t| < R` are jointly Gaussian;
* `TauCeti.Probability.hasSum_covariance_iteratedDeriv_randomPowerSeries`: their covariances are
  the series of the covariances of the termwise derivatives.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, §3.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.IsGaussianProcess

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {a : ι → Ω → ℝ}

/-- **Gaussian series are Gaussian.** If jointly Gaussian variables `a k` and coefficients `b t k`
are such that `∑ k, a k * b t k` converges almost surely for every `t`, then the sums form a
Gaussian process indexed by `t`. Independent Gaussian variables are jointly Gaussian
(`ProbabilityTheory.iIndepFun.isGaussianProcess_of_hasGaussianLaw`). -/
theorem tsum_mul [Countable ι] {T : Type*} (ha : IsGaussianProcess a P)
    {b : T → ι → ℝ} (hb : ∀ t, ∀ᵐ ω ∂P, Summable fun k ↦ a k ω * b t k) :
    IsGaussianProcess (fun t ω ↦ ∑' k, a k ω * b t k) P := by
  have : (atTop : Filter (Finset ι)).NeBot := atTop_neBot
  refine isGaussianProcess_of_ae_tendsto (l := atTop) (X := fun s t ω ↦ ∑ k ∈ s, a k ω * b t k)
    (fun s ↦ by simpa only [smul_eq_mul] using (ha.comp_right Prod.fst).sum_smul s b) fun t ↦ ?_
  filter_upwards [hb t] with ω hω using hω.hasSum

end ProbabilityTheory.IsGaussianProcess

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : ℕ → Ω → ℝ} {Y : Ω → ℝ}

/-- If the centred Gaussian variables `∑ i < n, bᵢ gᵢ`, of variances `∑ i < n, bᵢ²`, converge in
measure to `Y`, then `Y` is centred Gaussian and these variances converge to its variance. -/
private theorem exists_tendsto_sum_sq_and_hasLaw_gaussianReal (hi : iIndepFun g μ)
    (hg : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ) (b : ℕ → ℝ)
    (hY : TendstoInMeasure μ (fun n ω ↦ ∑ i ∈ Finset.range n, b i * g i ω) atTop Y) :
    ∃ v : ℝ≥0, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, b i ^ 2) atTop (𝓝 (v : ℝ)) ∧
      HasLaw Y (gaussianReal 0 v) μ := by
  have := hi.isProbabilityMeasure
  have hlaw (n : ℕ) : HasLaw (fun ω ↦ ∑ i ∈ Finset.range n, b i * g i ω)
      (gaussianReal 0 (∑ i ∈ Finset.range n, ‖b i‖₊ ^ 2)) μ := by
    simpa using (hi.restrict (Finset.range n)).hasLaw_sum_mul_gaussianReal (fun i _ ↦ hg i) b
  have hdist := hY.tendstoInDistribution fun n ↦ (hlaw n).aemeasurable
  obtain ⟨m₀, v₀, hm, hv, heq⟩ := exists_tendsto_and_eq_gaussianReal_of_tendsto_charFun
    (l := atTop) (μ := μ.map Y) (m := fun _ ↦ 0)
    (v := fun n ↦ ∑ i ∈ Finset.range n, ‖b i‖₊ ^ 2) fun u ↦ by
      simpa only [(hlaw _).map_eq] using hdist.tendsto_charFun u
  obtain rfl : m₀ = 0 := tendsto_nhds_unique hm tendsto_const_nhds
  refine ⟨v₀, ?_, ⟨hdist.aemeasurable_limit, heq⟩⟩
  simpa [NNReal.coe_sum] using NNReal.tendsto_coe.2 hv

/-- **Limits in measure of real Gaussian series are Gaussian.** Let `gᵢ` be independent real
standard Gaussian variables. If the partial sums of `∑ i, bᵢ gᵢ` converge in measure to `Y`, then
`Y` is a centred real Gaussian variable with variance `𝔼 Y²`. -/
theorem hasLaw_of_tendstoInMeasure_sum_mul_gaussianReal (hi : iIndepFun g μ)
    (hg : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ) (b : ℕ → ℝ)
    (hY : TendstoInMeasure μ (fun n ω ↦ ∑ i ∈ Finset.range n, b i * g i ω) atTop Y) :
    HasLaw Y (gaussianReal 0 (∫ ω, Y ω ^ 2 ∂μ).toNNReal) μ := by
  obtain ⟨v, -, hlaw⟩ := exists_tendsto_sum_sq_and_hasLaw_gaussianReal hi hg b hY
  rwa [hlaw.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero, Real.toNNReal_coe]

/-- **Variances of limits in measure of real Gaussian series.** Let `gᵢ` be independent real
standard Gaussian variables. If the partial sums of `∑ i, bᵢ gᵢ` converge in measure to `Y`, then
`∑ i, bᵢ² = 𝔼 Y²`. -/
theorem hasSum_sq_of_tendstoInMeasure_sum_mul_gaussianReal (hi : iIndepFun g μ)
    (hg : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ) (b : ℕ → ℝ)
    (hY : TendstoInMeasure μ (fun n ω ↦ ∑ i ∈ Finset.range n, b i * g i ω) atTop Y) :
    HasSum (fun i ↦ b i ^ 2) (∫ ω, Y ω ^ 2 ∂μ) := by
  obtain ⟨v, hv, hlaw⟩ := exists_tendsto_sum_sq_and_hasLaw_gaussianReal hi hg b hY
  rw [hlaw.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero]
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ sq_nonneg _) _).2 hv

end ProbabilityTheory.iIndepFun

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Series

variable {ι : Type*} {a : ι → Ω → ℝ}

/-- **The variance of a Gaussian series.** If independent Gaussian variables `a k` and
coefficients `b k` are such that `∑ k, a k * b k` converges almost surely, then its sum has
variance `∑ k, Var[a k] * b k ^ 2`, and this series converges. -/
theorem hasSum_variance_tsum_mul [Countable ι] (ha : ∀ k, HasGaussianLaw (a k) P)
    (hind : iIndepFun a P) {b : ι → ℝ} (hb : ∀ᵐ ω ∂P, Summable fun k ↦ a k ω * b k) :
    HasSum (fun k ↦ Var[a k; P] * b k ^ 2) Var[fun ω ↦ ∑' k, a k ω * b k; P] := by
  have := hind.isProbabilityMeasure
  have : (atTop : Filter (Finset ι)).NeBot := atTop_neBot
  have hvar (s : Finset ι) :
      Var[fun ω ↦ ∑ k ∈ s, a k ω * b k; P] = ∑ k ∈ s, Var[a k; P] * b k ^ 2 := by
    simpa only [mul_comm] using variance_weighted_coordinate_sum b (fun k _ ↦ (ha k).memLp_two)
      fun i _ j _ hij ↦ hind.indepFun hij
  have hG := (hind.isGaussianProcess_of_hasGaussianLaw ha).comp_right (Prod.fst : ι × Unit → ι)
  have hlim := tendsto_variance_of_ae_tendsto (l := atTop)
    (X := fun s ω ↦ ∑ k ∈ s, a k ω * b k) (fun s ↦ by
      simpa only [smul_eq_mul] using
        (hG.sum_smul (X := fun k _ ↦ a k) s fun _ ↦ b).hasGaussianLaw_eval ())
    (hb.mono fun ω hω ↦ hω.hasSum)
  simp only [hvar] at hlim
  exact hlim

/-- **The covariance of two Gaussian series.** If independent Gaussian variables `a k` and
coefficients `b k`, `b' k` are such that `∑ k, a k * b k` and `∑ k, a k * b' k` converge almost
surely, then the covariance of their sums is `∑ k, Var[a k] * (b k * b' k)`, and this series
converges. -/
theorem hasSum_covariance_tsum_mul [Countable ι] (ha : ∀ k, HasGaussianLaw (a k) P)
    (hind : iIndepFun a P) {b b' : ι → ℝ} (hb : ∀ᵐ ω ∂P, Summable fun k ↦ a k ω * b k)
    (hb' : ∀ᵐ ω ∂P, Summable fun k ↦ a k ω * b' k) :
    HasSum (fun k ↦ Var[a k; P] * (b k * b' k))
      cov[fun ω ↦ ∑' k, a k ω * b k, fun ω ↦ ∑' k, a k ω * b' k; P] := by
  have := hind.isProbabilityMeasure
  set X := fun ω ↦ ∑' k, a k ω * b k
  set Y := fun ω ↦ ∑' k, a k ω * b' k
  have hsum : ∀ᵐ ω ∂P, Summable fun k ↦ a k ω * (b k + b' k) := by
    filter_upwards [hb, hb'] with ω hω hω'
    simpa only [mul_add] using hω.add hω'
  -- The sum of the two series is the series with coefficients `b + b'`.
  have hXY : (fun ω ↦ ∑' k, a k ω * (b k + b' k)) =ᵐ[P] fun ω ↦ X ω + Y ω := by
    filter_upwards [hb, hb'] with ω hω hω'
    simp only [X, Y, mul_add, hω.tsum_add hω']
  have hG (c : ι → ℝ) (hc : ∀ᵐ ω ∂P, Summable fun k ↦ a k ω * c k) :
      MemLp (fun ω ↦ ∑' k, a k ω * c k) 2 P :=
    (((hind.isGaussianProcess_of_hasGaussianLaw ha).tsum_mul
      (b := fun (_ : Unit) ↦ c) fun _ ↦ hc).hasGaussianLaw_eval ()).memLp_two
  have hadd := variance_fun_add (hG b hb) (hG b' hb')
  rw [← variance_congr hXY] at hadd
  -- Polarization: `cov[X, Y] = (Var[X + Y] - Var[X] - Var[Y]) / 2`.
  convert (((hasSum_variance_tsum_mul ha hind hsum).sub (hasSum_variance_tsum_mul ha hind hb)).sub
    (hasSum_variance_tsum_mul ha hind hb')).div_const 2 using 1
  · ext k
    ring
  · rw [hadd]
    ring

end Series

section PowerSeries

/-- **Gaussian random power series.** Let `a k` be independent with laws `N(0, c k)`, and let
`R ∈ [0, ∞]` be such that `∑ k, c k r ^ (2 k) < ∞` for every `r < R`. Then almost surely
`∑ k, a k * t ^ k` converges for every `|t| < R`; on `{t | |t| < R}` its sum is a Gaussian process;
and the covariance of its values at `s` and `t` is `∑ k, c k (s t) ^ k`. -/
theorem randomPowerSeries_isGaussianProcess {a : ℕ → Ω → ℝ} {c : ℕ → ℝ≥0}
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P) (hind : iIndepFun a P) {R : ℝ≥0∞}
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k)) :
    (∀ᵐ ω ∂P, ∀ t : ℝ, ENNReal.ofReal |t| < R → Summable fun k ↦ a k ω * t ^ k) ∧
    IsGaussianProcess
      (fun (t : {t : ℝ // ENNReal.ofReal |t| < R}) ω ↦ ∑' k, a k ω * (t : ℝ) ^ k) P ∧
    ∀ s t : ℝ, ENNReal.ofReal |s| < R → ENNReal.ofReal |t| < R →
      cov[fun ω ↦ ∑' k, a k ω * s ^ k, fun ω ↦ ∑' k, a k ω * t ^ k; P] =
        ∑' k, (c k : ℝ) * (s * t) ^ k := by
  have hG (k : ℕ) : HasGaussianLaw (a k) P := (ha k).hasGaussianLaw
  have := hind.isProbabilityMeasure
  have hsq (k : ℕ) : ∫ ω, a k ω ^ 2 ∂P = c k := by simpa using (ha k).integral_sq_gaussianReal
  have h1 := ae_summable_mul_pow (fun k ↦ (hG k).memLp_two) (by simpa only [hsq] using hc)
  refine ⟨h1, (hind.isGaussianProcess_of_hasGaussianLaw hG).tsum_mul
    fun t ↦ h1.mono fun ω hω ↦ hω t t.property, fun s t hs ht ↦ ?_⟩
  refine ((hasSum_covariance_tsum_mul hG hind (h1.mono fun ω hω ↦ hω s hs)
    (h1.mono fun ω hω ↦ hω t ht)).tsum_eq.symm).trans (tsum_congr fun k ↦ ?_)
  rw [(ha k).variance_gaussianReal, mul_pow]

variable {a : ℕ → Ω → ℝ} {R : ℝ≥0∞}

/-- **Random power series are analytic.** If the second moments of real random variables `a k`
satisfy `∑ k, E[a k ²] r ^ (2 k) < ∞` for every `r < R`, then almost surely the sum
`t ↦ ∑' k, a k ω * t ^ k` is analytic on `{t | |t| < R}`. Neither independence nor Gaussianity
is needed. -/
theorem ae_analyticOnNhd_tsum_mul_pow (ha : ∀ k, MemLp (a k) 2 P)
    (hR : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R →
      Summable fun k ↦ (∫ ω, a k ω ^ 2 ∂P) * (r : ℝ) ^ (2 * k)) :
    ∀ᵐ ω ∂P, AnalyticOnNhd ℝ (fun t ↦ ∑' k, a k ω * t ^ k) {t | ENNReal.ofReal |t| < R} := by
  filter_upwards [ae_summable_mul_pow ha hR] with ω hω t ht
  have hR' := FormalMultilinearSeries.le_radius_ofScalars_of_summable (fun k ↦ a k ω)
    fun z _ hz ↦ hω z (by rwa [← Real.eNorm_eq_ofReal_abs])
  exact (hasFPowerSeriesOnBall_tsum_mul_pow _ (zero_le.trans_lt ht) hR').analyticOnNhd t
    (by rwa [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs])

/-- **Termwise derivatives of random power series.** If the second moments of real random
variables `a k` satisfy `∑ k, E[a k ²] r ^ (2 k) < ∞` for every `r < R`, then almost surely, for
every `j` and every `|t| < R`, the `j`-th termwise derivative series
`∑ k, a k ω * (k (k - 1) ⋯ (k - j + 1) t ^ (k - j))` converges to the `j`-th derivative at `t` of
the sum `s ↦ ∑' k, a k ω * s ^ k`. -/
theorem ae_hasSum_iteratedDeriv_tsum_mul_pow (ha : ∀ k, MemLp (a k) 2 P)
    (hR : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R →
      Summable fun k ↦ (∫ ω, a k ω ^ 2 ∂P) * (r : ℝ) ^ (2 * k)) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, ∀ t : ℝ, ENNReal.ofReal |t| < R →
      HasSum (fun k ↦ a k ω * (k.descFactorial j * t ^ (k - j)))
        (iteratedDeriv j (fun s ↦ ∑' k, a k ω * s ^ k) t) := by
  filter_upwards [ae_summable_mul_pow ha hR] with ω hω j t ht
  have hR' := FormalMultilinearSeries.le_radius_ofScalars_of_summable (fun k ↦ a k ω)
    fun z _ hz ↦ hω z (by rwa [← Real.eNorm_eq_ofReal_abs])
  exact hasSum_iteratedDeriv_tsum_mul_pow _ ((Real.eNorm_eq_ofReal_abs t ▸ ht).trans_le hR') j

/-- **The derivatives of a Gaussian random power series are jointly Gaussian.** Let `a k` be
independent with laws `N(0, c k)`, and let `R ∈ [0, ∞]` be such that `∑ k, c k r ^ (2 k) < ∞`
for every `r < R`. Then the iterated derivatives `F⁽ʲ⁾(t)` of the sum `F(t) = ∑' k, a k t ^ k`,
indexed by `j ∈ ℕ` and `|t| < R`, form a Gaussian process. -/
theorem isGaussianProcess_iteratedDeriv_randomPowerSeries {c : ℕ → ℝ≥0}
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P) (hind : iIndepFun a P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k)) :
    IsGaussianProcess (fun (p : ℕ × {t : ℝ // ENNReal.ofReal |t| < R}) ω ↦
      iteratedDeriv p.1 (fun s ↦ ∑' k, a k ω * s ^ k) (p.2 : ℝ)) P := by
  have hG (k : ℕ) : HasGaussianLaw (a k) P := (ha k).hasGaussianLaw
  have hsq (k : ℕ) : ∫ ω, a k ω ^ 2 ∂P = c k := by simpa using (ha k).integral_sq_gaussianReal
  have h := ae_hasSum_iteratedDeriv_tsum_mul_pow (fun k ↦ (hG k).memLp_two)
    (by simpa only [hsq] using hc)
  refine IsGaussianProcess.congr (X := fun (p : ℕ × {t : ℝ // ENNReal.ofReal |t| < R}) ω ↦
      ∑' k, a k ω * (k.descFactorial p.1 * (p.2 : ℝ) ^ (k - p.1)))
    ((hind.isGaussianProcess_of_hasGaussianLaw hG).tsum_mul
      fun p ↦ h.mono fun ω hω ↦ (hω p.1 p.2 p.2.property).summable) fun p ↦ ?_
  filter_upwards [h] with ω hω using (hω p.1 p.2 p.2.property).tsum_eq

/-- **The covariances of the derivatives of a Gaussian random power series.** Let `a k` be
independent with laws `N(0, c k)`, and let `R ∈ [0, ∞]` be such that `∑ k, c k r ^ (2 k) < ∞`
for every `r < R`. For `|s|, |t| < R`, the covariance of the derivatives `F⁽ⁱ⁾(s)` and `F⁽ʲ⁾(t)`
of the sum `F(x) = ∑' k, a k x ^ k` is the sum of the series
`∑ k, c k (k (k - 1) ⋯ (k - i + 1) s ^ (k - i)) (k (k - 1) ⋯ (k - j + 1) t ^ (k - j))`, which
converges. -/
theorem hasSum_covariance_iteratedDeriv_randomPowerSeries {c : ℕ → ℝ≥0}
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P) (hind : iIndepFun a P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k))
    (i j : ℕ) {s t : ℝ} (hs : ENNReal.ofReal |s| < R) (ht : ENNReal.ofReal |t| < R) :
    HasSum (fun k ↦ (c k : ℝ) *
        ((k.descFactorial i * s ^ (k - i)) * (k.descFactorial j * t ^ (k - j))))
      cov[fun ω ↦ iteratedDeriv i (fun x ↦ ∑' k, a k ω * x ^ k) s,
        fun ω ↦ iteratedDeriv j (fun x ↦ ∑' k, a k ω * x ^ k) t; P] := by
  have hG (k : ℕ) : HasGaussianLaw (a k) P := (ha k).hasGaussianLaw
  have hsq (k : ℕ) : ∫ ω, a k ω ^ 2 ∂P = c k := by simpa using (ha k).integral_sq_gaussianReal
  have h := ae_hasSum_iteratedDeriv_tsum_mul_pow (fun k ↦ (hG k).memLp_two)
    (by simpa only [hsq] using hc)
  rw [TauCeti.covariance_congr_ae (h.mono fun ω hω ↦ (hω i s hs).tsum_eq.symm)
    (h.mono fun ω hω ↦ (hω j t ht).tsum_eq.symm)]
  refine (hasSum_covariance_tsum_mul hG hind (h.mono fun ω hω ↦ (hω i s hs).summable)
    (h.mono fun ω hω ↦ (hω j t ht).summable)).congr_fun fun k ↦ ?_
  rw [(ha k).variance_gaussianReal]

end PowerSeries

end TauCeti.Probability
