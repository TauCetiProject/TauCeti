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
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess
import TauCeti.Probability.Distributions.Gaussian.Limit
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Sum.Real
import TauCeti.Probability.Independence.DisjointBlocks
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
* `TauCeti.Probability.hasSum_integral_tsum_mul`: the mean of the sum is `∑ k, E[a k] * b k`,
  without independence;
* `TauCeti.Probability.hasSum_variance_tsum_mul`: the variance of the sum is
  `∑ k, Var[a k] * b k ^ 2`;
* `TauCeti.Probability.hasSum_covariance_tsum_mul`: the covariance of two such sums is
  `∑ k, Var[a k] * b k * b' k`.

No moment assumption is made on the sums: almost sure limits of Gaussian variables are Gaussian,
and their means and variances are the limits of the means and variances
(`ProbabilityTheory.tendsto_integral_of_ae_tendsto` and
`ProbabilityTheory.tendsto_variance_of_ae_tendsto`).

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

Counting zeros needs the derivatives of the sum as well. Under the same moment condition, almost
surely each derivative `F⁽ʲ⁾(t)` of `F(t) = ∑' k, a k t ^ k` is the sum of the termwise
differentiated series (`MeasureTheory.ae_hasSum_iteratedDeriv_tsum_mul_pow`), and hence:

* `TauCeti.Probability.isGaussianProcess_iteratedDeriv_randomPowerSeries`: for independent
  centred Gaussian coefficients, the derivatives `F⁽ʲ⁾(t)` of all orders `j` at all points
  `|t| < R` are jointly Gaussian;
* `TauCeti.Probability.hasSum_covariance_iteratedDeriv_randomPowerSeries`: their covariances are
  the series of the covariances of the termwise derivatives;
* `TauCeti.Probability.integral_iteratedDeriv_randomPowerSeries`: their means are `0`.

The constant coefficient `a 0` is independent of the other coefficients
(`ProbabilityTheory.iIndepFun.indepFun_compl_singleton`), so `F(t) = 0` says that
`G(t) = ∑' k, a (k + 1) t ^ (k + 1)` attains the independent random level `-a 0`. For counting zeros
in this way, the last section describes `G`:

* `TauCeti.Probability.ae_tsum_mul_pow_eq_add_tsum_succ`: almost surely `F(t) = a 0 + G(t)` for all
  `|t| < R` at once;
* `TauCeti.Probability.ae_map_analyticOnNhd_tsum_mul_pow_succ`: `G` is analytic on
  `{t | |t| < R}` for almost every sequence of coefficients;
* `TauCeti.Probability.hasGaussianLaw_tsum_mul_pow_succ_deriv`: `G(t)` and `G'(t)` are jointly
  Gaussian, with means `0` (`TauCeti.Probability.integral_tsum_mul_pow_succ` and
  `TauCeti.Probability.integral_deriv_tsum_mul_pow_succ`);
* `TauCeti.Probability.add_variance_tsum_mul_pow_succ` and
  `TauCeti.Probability.covariance_tsum_mul_pow_succ_deriv`: `c 0 + Var G(t) = Var F(t)` and
  `cov(G(t), G'(t)) = cov(F(t), F'(t))`, while `G' = F'` almost surely
  (`TauCeti.Probability.ae_deriv_tsum_mul_pow_succ_eq`).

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

/-- **The mean of a Gaussian series.** If jointly Gaussian variables `a k` and coefficients `b k`
are such that `∑ k, a k * b k` converges almost surely, then its sum has mean `∑ k, E[a k] * b k`,
and this series converges. -/
theorem hasSum_integral_tsum_mul [Countable ι] (ha : IsGaussianProcess a P) {b : ι → ℝ}
    (hb : ∀ᵐ ω ∂P, Summable fun k ↦ a k ω * b k) :
    HasSum (fun k ↦ P[a k] * b k) (∫ ω, ∑' k, a k ω * b k ∂P) := by
  have := ha.isProbabilityMeasure
  have : (atTop : Filter (Finset ι)).NeBot := atTop_neBot
  have hG := ha.comp_right (Prod.fst : ι × Unit → ι)
  have hlim := tendsto_integral_of_ae_tendsto (l := atTop)
    (X := fun s ω ↦ ∑ k ∈ s, a k ω * b k) (fun s ↦ by
      simpa only [smul_eq_mul] using
        (hG.sum_smul (X := fun k _ ↦ a k) s fun _ ↦ b).hasGaussianLaw_eval ())
    (hb.mono fun ω hω ↦ hω.hasSum)
  refine hlim.congr fun s ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ (ha.hasGaussianLaw_eval k).integrable.mul_const _]
  simp only [integral_mul_const]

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

/-- **The derivatives of a Gaussian random power series are centred.** Let `a k` be independent with
laws `N(0, c k)`, and let `R ∈ [0, ∞]` be such that `∑ k, c k r ^ (2 k) < ∞` for every `r < R`.
For `|t| < R`, the derivatives of all orders at `t` of the sum `F(x) = ∑' k, a k x ^ k`, in
particular `F(t)` itself, have mean `0`. -/
theorem integral_iteratedDeriv_randomPowerSeries {c : ℕ → ℝ≥0}
    (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P) (hind : iIndepFun a P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k))
    (j : ℕ) {t : ℝ} (ht : ENNReal.ofReal |t| < R) :
    ∫ ω, iteratedDeriv j (fun x ↦ ∑' k, a k ω * x ^ k) t ∂P = 0 := by
  have hG (k : ℕ) : HasGaussianLaw (a k) P := (ha k).hasGaussianLaw
  have hsq (k : ℕ) : ∫ ω, a k ω ^ 2 ∂P = c k := by simpa using (ha k).integral_sq_gaussianReal
  have h := ae_hasSum_iteratedDeriv_tsum_mul_pow (fun k ↦ (hG k).memLp_two)
    (by simpa only [hsq] using hc)
  have hmean (k : ℕ) : P[a k] = 0 := by simpa using (ha k).integral_eq
  rw [integral_congr_ae (h.mono fun ω hω ↦ (hω j t ht).tsum_eq.symm),
    ← (hasSum_integral_tsum_mul (hind.isGaussianProcess_of_hasGaussianLaw hG)
      (h.mono fun ω hω ↦ (hω j t ht).summable)).tsum_eq]
  simp [hmean]

end PowerSeries

/-! ### Splitting off the constant coefficient -/

section ConstantCoefficient

variable {a : ℕ → Ω → ℝ} {c : ℕ → ℝ≥0} {R : ℝ≥0∞}

/-- **The series without its constant coefficient is almost surely analytic.** Let `a k` have laws
`N(0, c k)`, and let `R ∈ [0, ∞]` be such that `∑ k, c k r ^ (2 k) < ∞` for every `r < R`. Then for
almost every value `x` of the random sequence `(a 1, a 2, …)` the sum `t ↦ ∑' k, x k * t ^ (k + 1)`
is analytic on `{t | |t| < R}`. The statement is about the law of the sequence on `ℕ → ℝ`, so it can
be used without checking that the set of sequences with this property is measurable. -/
theorem ae_map_analyticOnNhd_tsum_mul_pow_succ (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k)) :
    ∀ᵐ x ∂P.map (fun ω k ↦ a (k + 1) ω),
      AnalyticOnNhd ℝ (fun t ↦ ∑' k, x k * t ^ (k + 1)) {t | ENNReal.ofReal |t| < R} := by
  -- Under the law of the sequence, the coordinates have laws `N(0, c (k + 1))`.
  have hx (k : ℕ) : HasLaw (fun x : ℕ → ℝ ↦ x k) (gaussianReal 0 (c (k + 1)))
      (P.map fun ω k ↦ a (k + 1) ω) := by
    refine ⟨(measurable_pi_apply k).aemeasurable, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply k).aemeasurable
      (.of_eval fun k ↦ (ha (k + 1)).aemeasurable)]
    exact (ha (k + 1)).map_eq
  have hsum (r : ℝ≥0) (hr : (r : ℝ≥0∞) < R) :
      Summable fun k ↦ (∫ x : ℕ → ℝ, x k ^ 2 ∂P.map fun ω k ↦ a (k + 1) ω) * (r : ℝ) ^ (2 * k) := by
    rcases eq_or_ne r 0 with rfl | hr0
    · exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp_all
    · refine (((summable_nat_add_iff 1).2 (hc r hr)).mul_right ((r : ℝ) ^ 2)⁻¹).congr fun k ↦ ?_
      have hr0' : (r : ℝ) ≠ 0 := by exact_mod_cast hr0
      rw [show ∫ x : ℕ → ℝ, x k ^ 2 ∂P.map (fun ω k ↦ a (k + 1) ω) = c (k + 1) by
        simpa using (hx k).integral_sq_gaussianReal]
      field_simp
      ring
  filter_upwards [ae_analyticOnNhd_tsum_mul_pow (fun k ↦ (hx k).hasGaussianLaw.memLp_two) hsum]
    with x hx
  have hfac (t : ℝ) : ∑' k, x k * t ^ (k + 1) = t * ∑' k, x k * t ^ k := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  simpa only [hfac] using analyticOnNhd_id.mul hx

/-- **The constant coefficient of a random power series splits off.** Let `a k` have laws
`N(0, c k)`, and let `R ∈ [0, ∞]` be such that `∑ k, c k r ^ (2 k) < ∞` for every `r < R`. Then
almost surely `∑' k, a k t ^ k = a 0 + ∑' k, a (k + 1) t ^ (k + 1)` for every `|t| < R` at once. -/
theorem ae_tsum_mul_pow_eq_add_tsum_succ (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, ENNReal.ofReal |t| < R →
      ∑' k, a k ω * t ^ k = a 0 ω + ∑' k, a (k + 1) ω * t ^ (k + 1) := by
  have hsq (k : ℕ) : ∫ ω, a k ω ^ 2 ∂P = c k := by simpa using (ha k).integral_sq_gaussianReal
  filter_upwards [ae_summable_mul_pow (fun k ↦ (ha k).hasGaussianLaw.memLp_two)
    (by simpa only [hsq] using hc)] with ω hω t ht
  simpa using (hω t ht).tsum_eq_zero_add

/-- Almost surely the series without its constant coefficient has the same derivative as the whole
series at every `|t| < R`. -/
theorem ae_deriv_tsum_mul_pow_succ_eq (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, ENNReal.ofReal |t| < R →
      deriv (fun s ↦ ∑' k, a (k + 1) ω * s ^ (k + 1)) t =
        deriv (fun s ↦ ∑' k, a k ω * s ^ k) t := by
  have hopen : IsOpen {t : ℝ | ENNReal.ofReal |t| < R} :=
    isOpen_lt (ENNReal.continuous_ofReal.comp continuous_abs) continuous_const
  filter_upwards [ae_tsum_mul_pow_eq_add_tsum_succ ha hc] with ω hω t ht
  have h : (fun s ↦ ∑' k, a k ω * s ^ k) =ᶠ[𝓝 t]
      fun s ↦ a 0 ω + ∑' k, a (k + 1) ω * s ^ (k + 1) :=
    Filter.mem_of_superset (hopen.mem_nhds ht) hω
  rw [h.deriv_eq, deriv_const_add]

/-- The value at `t` of the series without its constant coefficient is almost surely `F(t) - F(0)`,
for the whole series `F`. -/
private theorem ae_tsum_mul_pow_succ_eq_sub (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k))
    {t : ℝ} (ht : ENNReal.ofReal |t| < R) :
    (fun ω ↦ ∑' k, a (k + 1) ω * t ^ (k + 1)) =ᵐ[P]
      (fun ω ↦ ∑' k, a k ω * t ^ k) - fun ω ↦ ∑' k, a k ω * (0 : ℝ) ^ k := by
  filter_upwards [ae_tsum_mul_pow_eq_add_tsum_succ ha hc] with ω hω
  simp [hω t ht, hω 0 (by simpa using zero_le.trans_lt ht)]

/-- **The value and the derivative of the series without its constant coefficient are jointly
Gaussian.** Let `a k` be independent with laws `N(0, c k)`, and let `R ∈ [0, ∞]` be such that
`∑ k, c k r ^ (2 k) < ∞` for every `r < R`. For `|t| < R` the value and the derivative at `t` of
`x ↦ ∑' k, a (k + 1) x ^ (k + 1)` have a joint Gaussian law. -/
theorem hasGaussianLaw_tsum_mul_pow_succ_deriv (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hind : iIndepFun a P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k))
    {t : ℝ} (ht : ENNReal.ofReal |t| < R) :
    HasGaussianLaw (fun ω ↦ (∑' k, a (k + 1) ω * t ^ (k + 1),
      deriv (fun s ↦ ∑' k, a (k + 1) ω * s ^ (k + 1)) t)) P := by
  have hG := isGaussianProcess_iteratedDeriv_randomPowerSeries ha hind hc
  have h0 : ENNReal.ofReal |(0 : ℝ)| < R := by simpa using zero_le.trans_lt ht
  -- The pair is `(F(t) - F(0), F'(t))`, a linear combination of `F(t)`, `F(0)` and `F'(t)`.
  let e : Fin 3 → ℕ × {t : ℝ // ENNReal.ofReal |t| < R} :=
    ![(0, ⟨t, ht⟩), (0, ⟨0, h0⟩), (1, ⟨t, ht⟩)]
  have h := (IsGaussianProcess.sum_smul (T := Unit) (X := fun i _ ω ↦
    iteratedDeriv (e i).1 (fun s ↦ ∑' k, a k ω * s ^ k) (e i).2)
    (hG.comp_right fun p : Fin 3 × Unit ↦ e p.1) Finset.univ
    fun _ ↦ ![((1 : ℝ), (0 : ℝ)), (-1, 0), (0, 1)]).hasGaussianLaw_eval ()
  refine h.congr ?_
  filter_upwards [ae_tsum_mul_pow_succ_eq_sub ha hc ht, ae_deriv_tsum_mul_pow_succ_eq ha hc]
    with ω hω hω'
  simp [e, Fin.sum_univ_three, hω, hω' t ht, sub_eq_add_neg]

/-- The series without its constant coefficient has mean `0` at every `|t| < R`. -/
theorem integral_tsum_mul_pow_succ (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hind : iIndepFun a P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k))
    {t : ℝ} (ht : ENNReal.ofReal |t| < R) :
    ∫ ω, ∑' k, a (k + 1) ω * t ^ (k + 1) ∂P = 0 := by
  have hG := isGaussianProcess_iteratedDeriv_randomPowerSeries ha hind hc
  have h0 : ENNReal.ofReal |(0 : ℝ)| < R := by simpa using zero_le.trans_lt ht
  have hF {s : ℝ} (hs : ENNReal.ofReal |s| < R) := (hG.hasGaussianLaw_eval (0, ⟨s, hs⟩)).integrable
  have hm {s : ℝ} (hs : ENNReal.ofReal |s| < R) :=
    integral_iteratedDeriv_randomPowerSeries ha hind hc 0 hs
  simp only [iteratedDeriv_zero] at hF hm
  rw [integral_congr_ae (ae_tsum_mul_pow_succ_eq_sub ha hc ht), integral_sub' (hF ht) (hF h0),
    hm ht, hm h0, sub_zero]

/-- The derivative of the series without its constant coefficient has mean `0` at every
`|t| < R`. -/
theorem integral_deriv_tsum_mul_pow_succ (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hind : iIndepFun a P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k))
    {t : ℝ} (ht : ENNReal.ofReal |t| < R) :
    ∫ ω, deriv (fun s ↦ ∑' k, a (k + 1) ω * s ^ (k + 1)) t ∂P = 0 := by
  rw [integral_congr_ae ((ae_deriv_tsum_mul_pow_succ_eq ha hc).mono fun ω hω ↦ hω t ht)]
  simpa only [iteratedDeriv_one] using integral_iteratedDeriv_randomPowerSeries ha hind hc 1 ht

/-- **The constant coefficient carries variance `c 0`.** For `|t| < R`, the variance `c 0` of the
constant coefficient plus the variance at `t` of the series without it is the variance at `t` of the
whole series. -/
theorem add_variance_tsum_mul_pow_succ (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hind : iIndepFun a P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k))
    {t : ℝ} (ht : ENNReal.ofReal |t| < R) :
    c 0 + Var[fun ω ↦ ∑' k, a (k + 1) ω * t ^ (k + 1); P] =
      Var[fun ω ↦ ∑' k, a k ω * t ^ k; P] := by
  have hG := hasGaussianLaw_tsum_mul_pow_succ_deriv ha hind hc ht
  have hφ : Measurable fun x : {j : ℕ // j ≠ 0} → ℝ ↦
      ∑' k, x ⟨k + 1, k.succ_ne_zero⟩ * t ^ (k + 1) := by
    fun_prop
  have hi : IndepFun (a 0) (fun ω ↦ ∑' k, a (k + 1) ω * t ^ (k + 1)) P :=
    ((hind.indepFun_compl_singleton (fun k ↦ (ha k).aemeasurable) 0).comp hφ measurable_id).symm
  have h : (fun ω ↦ ∑' k, a k ω * t ^ k) =ᵐ[P]
      a 0 + fun ω ↦ ∑' k, a (k + 1) ω * t ^ (k + 1) := by
    filter_upwards [ae_tsum_mul_pow_eq_add_tsum_succ ha hc] with ω hω using hω t ht
  rw [variance_congr h, hi.variance_add (ha 0).hasGaussianLaw.memLp_two hG.fst.memLp_two,
    (ha 0).variance_gaussianReal]

/-- For `|t| < R`, the covariance of the value and the derivative at `t` is the same for the series
without its constant coefficient as for the whole series. -/
theorem covariance_tsum_mul_pow_succ_deriv (ha : ∀ k, HasLaw (a k) (gaussianReal 0 (c k)) P)
    (hind : iIndepFun a P)
    (hc : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R → Summable fun k ↦ (c k : ℝ) * (r : ℝ) ^ (2 * k))
    {t : ℝ} (ht : ENNReal.ofReal |t| < R) :
    cov[fun ω ↦ ∑' k, a (k + 1) ω * t ^ (k + 1),
        fun ω ↦ deriv (fun s ↦ ∑' k, a (k + 1) ω * s ^ (k + 1)) t; P] =
      cov[fun ω ↦ ∑' k, a k ω * t ^ k, fun ω ↦ deriv (fun s ↦ ∑' k, a k ω * s ^ k) t; P] := by
  have := hind.isProbabilityMeasure
  have hG := isGaussianProcess_iteratedDeriv_randomPowerSeries ha hind hc
  have h0 : ENNReal.ofReal |(0 : ℝ)| < R := by simpa using zero_le.trans_lt ht
  have hL (j : ℕ) {s : ℝ} (hs : ENNReal.ofReal |s| < R) :=
    (hG.hasGaussianLaw_eval (j, ⟨s, hs⟩)).memLp_two
  have hL0 := @hL 0
  have hL1 := hL 1 ht
  -- `F(0)` is uncorrelated with `F'(t)`: every term of the covariance series vanishes.
  have hcov := (hasSum_covariance_iteratedDeriv_randomPowerSeries ha hind hc 0 1 h0 ht).unique
    (hasSum_zero.congr_fun fun k ↦ by rcases k with _ | k <;> simp)
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at hL0 hL1 hcov
  rw [covariance_congr_ae (ae_tsum_mul_pow_succ_eq_sub ha hc ht)
    ((ae_deriv_tsum_mul_pow_succ_eq ha hc).mono fun ω hω ↦ hω t ht),
    covariance_sub_left (hL0 ht) (hL0 h0) hL1, hcov, sub_zero]

end ConstantCoefficient

end TauCeti.Probability
