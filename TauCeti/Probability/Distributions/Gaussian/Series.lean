/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess
import TauCeti.Probability.Distributions.Gaussian.Limit

/-!
# Gaussian series and Gaussian random power series

Let `a k`, for `k` in a countable type, be independent real random variables with Gaussian laws.
For coefficients `b k`, the series `∑ k, a k * b k` is a *Gaussian series*. Wherever it converges
almost surely its sum is again Gaussian, and its variances and covariances are the series of the
variances and covariances of its terms:

* `TauCeti.Probability.isGaussianProcess_tsum_mul`: if `∑ k, a k * b t k` converges almost surely
  for every index `t`, the sums form a Gaussian process indexed by `t`;
* `TauCeti.Probability.hasSum_variance_tsum_mul`: the variance of the sum is
  `∑ k, Var[a k] * b k ^ 2`;
* `TauCeti.Probability.hasSum_covariance_tsum_mul`: the covariance of two such sums is
  `∑ k, Var[a k] * b k * b' k`.

No moment assumption is made on the sums: almost sure limits of Gaussian variables are Gaussian,
and their variances are the limits of the variances
(`ProbabilityTheory.tendsto_variance_of_ae_tendsto`).

For a power series `∑ k, a k * t ^ k` whose second moments satisfy `∑ k, E[a k ²] r ^ (2 k) < ∞`
for every `r < R`, the series converges almost surely, for all `|t| < R` at once
(`TauCeti.Probability.ae_summable_mul_pow`); independence is not needed for this. For independent
centred Gaussian coefficients `a k` of variances `c k`, the sum is therefore a Gaussian process on
`{t | |t| < R}` with covariance `∑ k, c k (s t) ^ k`
(`TauCeti.Probability.randomPowerSeries_isGaussianProcess`). Random power series of this kind are
the Gaussian random functions whose mean number of real zeros is computed by Edelman and Kostlan.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, §3.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Series

variable {ι : Type*} {a : ι → Ω → ℝ}

/-- Finite linear combinations of independent Gaussian variables form a Gaussian process. -/
private lemma isGaussianProcess_sum_mul {T : Type*} (ha : ∀ k, HasGaussianLaw (a k) P)
    (hind : iIndepFun a P) (b : T → ι → ℝ) (s : Finset ι) :
    IsGaussianProcess (fun t ω ↦ ∑ k ∈ s, a k ω * b t k) P := by
  simpa only [smul_eq_mul] using ((hind.isGaussianProcess_of_hasGaussianLaw ha).comp_right
    (fun p : ι × T ↦ p.1)).sum_smul (X := fun k _ ↦ a k) s b

/-- **Gaussian series are Gaussian.** If independent Gaussian variables `a k` and coefficients
`b t k` are such that `∑ k, a k * b t k` converges almost surely for every `t`, then the sums form
a Gaussian process indexed by `t`. -/
theorem isGaussianProcess_tsum_mul [Countable ι] {T : Type*}
    (ha : ∀ k, HasGaussianLaw (a k) P) (hind : iIndepFun a P) {b : T → ι → ℝ}
    (hb : ∀ t, ∀ᵐ ω ∂P, Summable fun k ↦ a k ω * b t k) :
    IsGaussianProcess (fun t ω ↦ ∑' k, a k ω * b t k) P := by
  have : (atTop : Filter (Finset ι)).NeBot := atTop_neBot
  refine isGaussianProcess_of_ae_tendsto (l := atTop)
    (X := fun s t ω ↦ ∑ k ∈ s, a k ω * b t k) (isGaussianProcess_sum_mul ha hind b) fun t ↦ ?_
  filter_upwards [hb t] with ω hω using hω.hasSum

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
    have hfun : (fun ω ↦ ∑ k ∈ s, a k ω * b k) = ∑ k ∈ s, fun ω ↦ a k ω * b k := by
      ext ω
      simp [Finset.sum_apply]
    rw [hfun, IndepFun.variance_sum (fun k _ ↦ (ha k).memLp_two.mul_const (b k))
      fun i _ j _ hij ↦ (hind.indepFun hij).comp (measurable_id.mul_const _)
        (measurable_id.mul_const _)]
    exact Finset.sum_congr rfl fun k _ ↦ variance_mul_const _ _ _
  have hlim := tendsto_variance_of_ae_tendsto (l := atTop)
    (X := fun s ω ↦ ∑ k ∈ s, a k ω * b k)
    (fun s ↦ (isGaussianProcess_sum_mul ha hind (fun (_ : Unit) ↦ b) s).hasGaussianLaw_eval ())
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
    ((isGaussianProcess_tsum_mul ha hind (b := fun (_ : Unit) ↦ c) fun _ ↦ hc).hasGaussianLaw_eval
      ()).memLp_two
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

/-- If `∑ k, E[a k ²] r ^ (2 k) < ∞`, then almost surely `∑ k, (a k r ^ k) ^ 2 < ∞`: the series
of the squares has a finite mean. -/
private lemma ae_summable_sq_mul_pow {a : ℕ → Ω → ℝ} (ha : ∀ k, MemLp (a k) 2 P) {r : ℝ}
    (hr : Summable fun k ↦ (∫ ω, a k ω ^ 2 ∂P) * r ^ (2 * k)) :
    ∀ᵐ ω ∂P, Summable fun k ↦ (a k ω * r ^ k) ^ 2 := by
  have hmeas (k : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal ((a k ω * r ^ k) ^ 2)) P :=
    (((ha k).aemeasurable.mul_const _).pow_const 2).ennreal_ofReal
  have hterm (k : ℕ) : ∫⁻ ω, ENNReal.ofReal ((a k ω * r ^ k) ^ 2) ∂P =
      ENNReal.ofReal ((∫ ω, a k ω ^ 2 ∂P) * r ^ (2 * k)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((ha k).mul_const _).integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _), ← integral_mul_const]
    congr 2 with ω
    ring
  have hfin : ∫⁻ ω, ∑' k, ENNReal.ofReal ((a k ω * r ^ k) ^ 2) ∂P ≠ ∞ := by
    rw [lintegral_tsum hmeas]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (by rw [pow_mul]; positivity)) hr]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hfin] with ω hω
  simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hω.ne

/-- If the second moments of the coefficients satisfy `∑ k, E[a k ²] r ^ (2 k) < ∞` for every
`r < R`, then almost surely the power series `∑ k, a k * t ^ k` converges for every `|t| < R` at
once. The coefficients need not be independent or Gaussian. -/
theorem ae_summable_mul_pow {a : ℕ → Ω → ℝ} (ha : ∀ k, MemLp (a k) 2 P) {R : ℝ≥0∞}
    (hR : ∀ r : ℝ≥0, (r : ℝ≥0∞) < R →
      Summable fun k ↦ (∫ ω, a k ω ^ 2 ∂P) * (r : ℝ) ^ (2 * k)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, ENNReal.ofReal |t| < R → Summable fun k ↦ a k ω * t ^ k := by
  -- Rational radii suffice, and there are countably many of them.
  have hall : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 ≤ (q : ℝ) → ENNReal.ofReal q < R →
      Summable fun k ↦ (a k ω * (q : ℝ) ^ k) ^ 2 := by
    refine ae_all_iff.2 fun q ↦ ?_
    by_cases hq : 0 ≤ (q : ℝ) ∧ ENNReal.ofReal q < R
    · filter_upwards [ae_summable_sq_mul_pow ha
        (by simpa only [Real.coe_toNNReal _ hq.1] using hR _ hq.2)] with ω hω _ _ using hω
    · exact Eventually.of_forall fun _ h₀ h ↦ absurd ⟨h₀, h⟩ hq
  filter_upwards [hall] with ω hω t ht
  obtain ⟨q, hq0, htq, hqR⟩ := ENNReal.lt_iff_exists_rat_btwn.1 ht
  have htr : |t| < q := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg t)).1 htq
  have hq : (0 : ℝ) < q := (abs_nonneg t).trans_lt htr
  have hρ : (t / q) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (by positivity), sq_lt_sq, abs_of_pos hq]
    exact htr
  -- `|a k t ^ k| ≤ (a k q ^ k) ^ 2 + ((t / q) ^ 2) ^ k`, a sum of two summable sequences.
  refine Summable.of_norm_bounded ((hω q (by exact_mod_cast hq0) hqR).add
    (summable_geometric_of_lt_one (sq_nonneg _) hρ)) fun k ↦ ?_
  have heq : a k ω * t ^ k = (a k ω * (q : ℝ) ^ k) * (t / q) ^ k := by
    rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hq.ne')]
  have h2 := two_mul_le_add_sq |a k ω * (q : ℝ) ^ k| |(t / q) ^ k|
  rw [sq_abs, sq_abs] at h2
  rw [heq, Real.norm_eq_abs, abs_mul, ← pow_mul, mul_comm 2 k, pow_mul]
  nlinarith [abs_nonneg (a k ω * (q : ℝ) ^ k), abs_nonneg ((t / q) ^ k)]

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
  have hvar (k : ℕ) : Var[a k; P] = c k := by
    rw [(ha k).variance_eq, variance_id_gaussianReal]
  have hsq (k : ℕ) : ∫ ω, a k ω ^ 2 ∂P = c k := by
    have h := variance_eq_sub (hG k).memLp_two
    rw [hvar, (ha k).integral_eq, integral_id_gaussianReal] at h
    simpa using h.symm
  have h1 := ae_summable_mul_pow (fun k ↦ (hG k).memLp_two) (by simpa only [hsq] using hc)
  refine ⟨h1, isGaussianProcess_tsum_mul hG hind fun t ↦ h1.mono fun ω hω ↦ hω t t.property,
    fun s t hs ht ↦ ?_⟩
  refine ((hasSum_covariance_tsum_mul hG hind (h1.mono fun ω hω ↦ hω s hs)
    (h1.mono fun ω hω ↦ hω t ht)).tsum_eq.symm).trans (tsum_congr fun k ↦ ?_)
  rw [hvar, mul_pow]

end PowerSeries

end TauCeti.Probability
