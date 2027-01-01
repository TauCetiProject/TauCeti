/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Distributions.Zipf.Basic
public import TauCeti.Probability.GaltonWatson.KestenStigum
import TauCeti.Analysis.PSeries.LogPower
import TauCeti.MeasureTheory.Integral.Entropy.Basic
import TauCeti.MeasureTheory.Measure.Weighted
import TauCeti.Probability.Distributions.Zipf.Moments
import TauCeti.Probability.GaltonWatson.BranchingNumber
import TauCeti.Probability.GaltonWatson.Transience
import TauCeti.Probability.HasLaw

/-!
# Examples: the Kesten–Stigum theorem and its hypotheses

Let `Z` be a Galton–Watson process with offspring law `ν` of mean `1 < m < ∞` and extinction
probability `q`. The Kesten–Stigum theorem `MeasureTheory.Measure.IsGaltonWatson.kestenStigum` says
that the limit `W` of `Z n / m ^ n` has mean `1`, and vanishes with probability exactly `q`, if and
only if `E[L log L] < ∞` for `L` of law `ν`. This file evaluates it for some offspring laws, and
shows by examples that `1 < m` and the `L log L` condition cannot be dropped, while a finite second
moment is not needed.

* *Bounded offspring.* In binary splitting each individual has two children with probability `a`
  and none with probability `1 - a`. For `a > 1 / 2`, `W` has mean `1` and vanishes with
  probability `(1 - a) / a`.
* *The mean has to exceed `1`.* For binary splitting with `a ≤ 1 / 2` the `L log L` moment is still
  finite, but `Z n / m ^ n → 0` almost surely.
* *A second moment is not needed.* The Zipf law of exponent `s > 2`, with masses proportional to
  `k ^ (-s)`, has a finite `L log L` moment, so `W` has mean `1`, and it is almost surely positive.
  For `s ≤ 3` the offspring law has infinite variance.
* *The `L log L` condition can fail.* The offspring law `invSqMulLogSq`, with masses proportional to
  `1 / (k² log² k)` for `k ≥ 2`, has a finite mean `m` but an infinite `L log L` moment. Every
  individual has at least two children, and `Z n ^ (1 / n) → m` almost surely; nevertheless
  `Z n / m ^ n → 0` almost surely.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  §5.1.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology unitInterval

namespace TauCeti.Examples.GaltonWatsonKestenStigum

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

/-! ### Bounded offspring -/

/-- **The Kesten–Stigum theorem for binary splitting.** If each individual has two children with
probability `a > 1 / 2` and none otherwise, then `Z n / (2 a) ^ n` converges almost surely to a
limit `W` which has mean `1` and vanishes with probability `(1 - a) / a`, the probability of
extinction. -/
theorem kestenStigum_bernoulliMeasure_two_zero {a : I}
    (h : IsGaltonWatson (bernoulliMeasure 2 0 a) Z μ) (ha : 1 / 2 < (a : ℝ)) :
    ∃ W : Ω → ℝ, Measurable W ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ (Z n ω : ℝ) / (2 * a) ^ n) atTop (𝓝 (W ω))) ∧
      ∫ ω, W ω ∂μ = 1 ∧ μ.real {ω | W ω = 0} = (1 - a) / a := by
  have hint (g : ℕ → ℝ) : Integrable g (bernoulliMeasure 2 0 a) :=
    integrable_bernoulliMeasure 2 0 a g
  have hm : (bernoulliMeasure 2 0 a).offspringMean = ENNReal.ofReal (2 * a) := by
    rw [offspringMean_eq_ofReal_integral (hint _), integral_bernoulliMeasure]
    simp [mul_comm]
  obtain ⟨W, hWm, hW, hmean, hzero, -⟩ := h.kestenStigum
    (by rw [hm, ENNReal.one_lt_ofReal]; linarith) (by rw [hm]; exact ENNReal.ofReal_ne_top)
  rw [hm, ENNReal.toReal_ofReal (by linarith)] at hW
  exact ⟨W, hWm, hW, hmean.1 (hint _),
    (hzero.1 (hint _)).trans (extinctionProb_bernoulliMeasure_two_zero_of_half_le ha.le)⟩

-- If every individual has exactly two children, then `Z n / 2 ^ n = 1` for every `n`.
example (h : IsGaltonWatson (dirac 2) Z μ) : ∀ᵐ ω ∂μ, ∀ n, (Z n ω : ℝ) / 2 ^ n = 1 := by
  have := h.isProbabilityMeasure
  have hL2 : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (dirac 2) := memLp_dirac (by simp)
  refine ae_all_iff.2 fun n ↦ ?_
  have hvar : Var[fun ω ↦ (Z n ω : ℝ); μ] = 0 := by simp [h.variance_eq hL2, variance_dirac]
  filter_upwards [ae_eq_integral_of_variance_eq_zero (h.memLp hL2 n) hvar] with ω hω
  rw [hω, h.integral_eq_pow]
  simp

-- If an individual has no child, one child or two children with probabilities `1 / 4`, `1 / 4` and
-- `1 / 2`, then the mean is `5 / 4`, and the limit vanishes with probability `1 / 2`.
example {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : ν = (4⁻¹ : ℝ≥0) • dirac 0 + (4⁻¹ : ℝ≥0) • dirac 1 + (2⁻¹ : ℝ≥0) • dirac 2)
    (h : IsGaltonWatson ν Z μ) :
    ∃ W : Ω → ℝ, Measurable W ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ (Z n ω : ℝ) / (5 / 4) ^ n) atTop (𝓝 (W ω))) ∧
      ∫ ω, W ω ∂μ = 1 ∧ μ.real {ω | W ω = 0} = 1 / 2 := by
  have hd (g : ℕ → ℝ) (c : ℝ≥0) (k : ℕ) : Integrable g (c • dirac k) :=
    (integrable_dirac (by simp)).smul_measure_nnreal
  have hint (g : ℕ → ℝ) : Integrable g ν :=
    hν ▸ ((hd g _ 0).add_measure (hd g _ 1)).add_measure (hd g _ 2)
  have hint_eq (g : ℕ → ℝ) : ∫ k, g k ∂ν = 4⁻¹ * g 0 + 4⁻¹ * g 1 + 2⁻¹ * g 2 := by
    rw [hν, integral_add_measure ((hd g _ 0).add_measure (hd g _ 1)) (hd g _ 2),
      integral_add_measure (hd g _ 0) (hd g _ 1)]
    simp [integral_smul_nnreal_measure, NNReal.smul_def]
  have hm : ν.offspringMean = ENNReal.ofReal (5 / 4) := by
    rw [offspringMean_eq_ofReal_integral (hint _), hint_eq]
    norm_num
  have hq : 1 / 2 = ν.extinctionProb := by
    refine eq_extinctionProb_of_pgf_eq_self (fun h1 ↦ ?_) (by norm_num) (by norm_num) ?_
    · rw [eq_dirac_of_measure_singleton_eq_one h1, offspringMean_dirac, Nat.cast_one] at hm
      exact (ENNReal.one_lt_ofReal.2 (by norm_num)).ne hm
    · rw [pgf_def, hint_eq]
      norm_num
  obtain ⟨W, hWm, hW, hmean, hzero, -⟩ := h.kestenStigum
    (by rw [hm, ENNReal.one_lt_ofReal]; norm_num) (by rw [hm]; exact ENNReal.ofReal_ne_top)
  rw [hm, ENNReal.toReal_ofReal (by norm_num)] at hW
  exact ⟨W, hWm, hW, hmean.1 (hint _), (hzero.1 (hint _)).trans hq.symm⟩

/-! ### The mean has to exceed one -/

/-- **The Kesten–Stigum theorem needs `m > 1`.** For binary splitting with `a ≤ 1 / 2`, whose mean
is `2 a ≤ 1`, the offspring law is bounded, so that its `L log L` moment is finite, but
`Z n / (2 a) ^ n → 0` almost surely. -/
theorem ae_tendsto_div_pow_zero_bernoulliMeasure_two_zero {a : I}
    (h : IsGaltonWatson (bernoulliMeasure 2 0 a) Z μ) (ha : (a : ℝ) ≤ 1 / 2) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (Z n ω : ℝ) / (2 * a) ^ n) atTop (𝓝 0) := by
  have hq : (bernoulliMeasure 2 0 a).extinctionProb = 1 := by
    rw [extinctionProb_bernoulliMeasure_two_zero, max_eq_right (by linarith),
      div_self (by linarith)]
  generalize 2 * (a : ℝ) = c
  have hmeas : MeasurableSet {x : ℕ → ℕ | Tendsto (fun n ↦ (x n : ℝ) / c ^ n) atTop (𝓝 0)} :=
    measurableSet_tendsto _ fun n ↦ by fun_prop
  have h1 := (isGaltonWatson_coord (ν := bernoulliMeasure 2 0 a)
    ).measureReal_setOf_tendsto_div_pow_zero_eq_extinctionProb_or_eq_one c
  rw [hq, or_self, measureReal_def, ENNReal.toReal_eq_one_iff] at h1
  exact (isGaltonWatson_iff.1 h).ae ((mem_ae_iff_prob_eq_one hmeas).2 h1)

/-! ### A second moment is not needed -/

/-- **The Kesten–Stigum theorem for the Zipf laws.** If each individual has `k` children with
probability `k ^ (-s) / ζ(s)`, where `s > 2`, then the population divided by the `n`-th power of the
offspring mean `ζ(s - 1) / ζ(s)` converges almost surely to a limit `W` which has mean `1` and is
almost surely positive. -/
theorem kestenStigum_zipfMeasure {s : ℝ} [IsProbabilityMeasure (zipfMeasure s)]
    (h : IsGaltonWatson (zipfMeasure s) Z μ) (hs : 2 < s) :
    ∃ W : Ω → ℝ, Measurable W ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ (Z n ω : ℝ) /
        ((riemannZeta (s - 1 : ℝ)).re / (riemannZeta s).re) ^ n) atTop (𝓝 (W ω))) ∧
      ∫ ω, W ω ∂μ = 1 ∧ ∀ᵐ ω ∂μ, 0 < W ω := by
  have := h.isProbabilityMeasure
  have hs1 : 1 < s := one_lt_two.trans hs
  have hL := (integrable_mul_log_zipfMeasure_iff hs1).2 hs
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) (zipfMeasure s) :=
    (measurable_of_countable _).aestronglyMeasurable.integrable_of_integrable_mul_log hL
  have hm : (zipfMeasure s).offspringMean.toReal =
      (riemannZeta (s - 1 : ℝ)).re / (riemannZeta s).re := by
    rw [offspringMean_def, ← integral_natCast_eq_toReal_lintegral]
    exact HasLaw.id.integral_zipfMeasure hs
  have hm1 : 1 < (zipfMeasure s).offspringMean := by
    by_contra! hle
    have h2 := (zipfMeasure_singleton_ne_zero_iff hs1 2).2 two_ne_zero
    rw [eq_dirac_one_of_offspringMean_le_one hle (zipfMeasure_singleton_zero s)] at h2
    simp at h2
  obtain ⟨W, hWm, hW, hmean, hzero, -⟩ :=
    h.kestenStigum hm1 (offspringMean_lt_top_iff.2 hint).ne
  have hW0 : ∀ᵐ ω ∂μ, W ω ≠ 0 := by
    have h0 := hzero.1 hL
    rw [extinctionProb_eq_zero_iff.2 (zipfMeasure_singleton_zero s),
      measureReal_eq_zero_iff] at h0
    simpa [ae_iff] using h0
  refine ⟨W, hWm, hm ▸ hW, hmean.1 hL, ?_⟩
  filter_upwards [hW, hW0] with ω hω hne
  exact (ge_of_tendsto' hω fun n ↦ by positivity).lt_of_ne' hne

-- For `s ≤ 3` the offspring law has no second moment; for `2 < s ≤ 3` the theorem still applies.
example {s : ℝ} (hs1 : 1 < s) (hs : s ≤ 3) : ¬ MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (zipfMeasure s) := by
  rw [← Nat.cast_ofNat (R := ℝ≥0∞), memLp_natCast_zipfMeasure_iff hs1]
  norm_num
  exact hs

/-! ### An offspring law without `L log L` moment -/

/-- The weight `(k² log² k)⁻¹` of a natural number; it vanishes at `k = 0, 1`. -/
private noncomputable def weight (k : ℕ) : ℝ≥0 := Real.toNNReal (((k : ℝ) * Real.log k) ^ 2)⁻¹

private theorem coe_weight (k : ℕ) : (weight k : ℝ) = (((k : ℝ) * Real.log k) ^ 2)⁻¹ :=
  Real.coe_toNNReal _ (by positivity)

/-- The offspring law on `ℕ` with masses proportional to `(k² log² k)⁻¹` for `k ≥ 2`, and no mass at
`0` and `1`; see `TauCeti.Examples.GaltonWatsonKestenStigum.exists_invSqMulLogSq_real_singleton`. -/
noncomputable def invSqMulLogSq : Measure ℕ := count.weighted weight

private theorem natCast_mul_weight (k : ℕ) :
    (k : ℝ) * weight k = ((k : ℝ) * Real.log k ^ 2)⁻¹ := by
  rcases eq_or_ne (k : ℝ) 0 with hk | hk
  · simp [hk]
  · rw [coe_weight]
    field_simp

private theorem summable_natCast_mul_weight : Summable fun k : ℕ ↦ (k : ℝ) * weight k := by
  simpa only [natCast_mul_weight] using
    (Real.summable_inv_natCast_mul_log_pow_iff 2).2 one_lt_two

private theorem lintegral_weight_ne_top : ∫⁻ k, (weight k : ℝ≥0∞) ∂count ≠ ∞ := by
  rw [lintegral_count, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  refine summable_natCast_mul_weight.of_nonneg_of_le (fun k ↦ NNReal.coe_nonneg _) fun k ↦ ?_
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [coe_weight]
  · exact le_mul_of_one_le_left (NNReal.coe_nonneg _) (by exact_mod_cast hk)

private theorem invSqMulLogSq_singleton (k : ℕ) :
    invSqMulLogSq {k} = (∫⁻ k, (weight k : ℝ≥0∞) ∂count)⁻¹ * weight k := by
  rw [invSqMulLogSq, weighted_apply _ _ (measurableSet_singleton k), lintegral_singleton,
    count_singleton, mul_one]

private theorem integrable_invSqMulLogSq_iff {g : ℕ → ℝ} :
    Integrable g invSqMulLogSq ↔ Summable fun k ↦ (weight k : ℝ) * |g k| := by
  rw [invSqMulLogSq, integrable_weighted_iff (measurable_of_countable _).aemeasurable
    lintegral_weight_ne_top, integrable_count_iff]
  simp [NNReal.smul_def]

private theorem lintegral_weight_pos : 0 < ∫⁻ k, (weight k : ℝ≥0∞) ∂count := by
  have h2 : 0 < weight 2 := by
    rw [← NNReal.coe_pos, coe_weight]
    have := Real.log_pos one_lt_two
    positivity
  rw [lintegral_count]
  exact (ENNReal.coe_pos.2 h2).trans_le (le_tsum (fun k ↦ (weight k : ℝ≥0∞)) 2)

instance : IsProbabilityMeasure invSqMulLogSq :=
  isProbabilityMeasure_weighted_iff.2 ⟨lintegral_weight_pos, lintegral_weight_ne_top⟩

/-- `invSqMulLogSq` gives each natural number `k` mass `c (k² log² k)⁻¹` for a constant `c > 0`. -/
theorem exists_invSqMulLogSq_real_singleton :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, invSqMulLogSq.real {k} = c * (((k : ℝ) * Real.log k) ^ 2)⁻¹ :=
  ⟨(∫⁻ k, (weight k : ℝ≥0∞) ∂count).toReal⁻¹,
    inv_pos.2 (ENNReal.toReal_pos lintegral_weight_pos.ne' lintegral_weight_ne_top), fun k ↦ by
    rw [measureReal_def, invSqMulLogSq_singleton, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.coe_toReal, coe_weight]⟩

/-- Under the offspring law `invSqMulLogSq`, no individual is childless. -/
@[simp]
theorem invSqMulLogSq_singleton_zero : invSqMulLogSq {0} = 0 := by
  simp [invSqMulLogSq_singleton, weight]

/-- Under the offspring law `invSqMulLogSq`, no individual has exactly one child. -/
@[simp]
theorem invSqMulLogSq_singleton_one : invSqMulLogSq {1} = 0 := by
  simp [invSqMulLogSq_singleton, weight]

/-- The offspring law `invSqMulLogSq` has a finite mean. -/
theorem offspringMean_invSqMulLogSq_ne_top : invSqMulLogSq.offspringMean ≠ ∞ := by
  refine (offspringMean_lt_top_iff.2 (integrable_invSqMulLogSq_iff.2 ?_)).ne
  simpa [mul_comm] using summable_natCast_mul_weight

/-- The offspring law `invSqMulLogSq` is supercritical. -/
theorem one_lt_offspringMean_invSqMulLogSq : 1 < invSqMulLogSq.offspringMean := by
  by_contra! hle
  have h1 := invSqMulLogSq_singleton_one
  rw [eq_dirac_one_of_offspringMean_le_one hle invSqMulLogSq_singleton_zero] at h1
  simp at h1

/-- **The `L log L` condition can fail for an offspring law of finite mean**: the `L log L` moment
of `invSqMulLogSq` is a multiple of the divergent series `∑ 1 / (k log k)`. -/
theorem not_integrable_mul_log_invSqMulLogSq :
    ¬ Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) invSqMulLogSq := by
  rw [integrable_invSqMulLogSq_iff]
  refine mt (fun h ↦ h.congr fun k ↦ ?_) ((Real.summable_inv_natCast_mul_log_pow_iff 1).not.2
    (lt_irrefl 1))
  rw [coe_weight, pow_one, abs_of_nonneg (mul_nonneg k.cast_nonneg (Real.log_natCast_nonneg k))]
  rcases eq_or_ne ((k : ℝ) * Real.log k) 0 with h0 | _
  · simp [h0]
  · field_simp

/-- **The Kesten–Stigum theorem needs the `L log L` condition.** For the offspring law
`invSqMulLogSq`, of finite mean `m > 1`, the population almost surely tends to infinity, with
`Z n ^ (1 / n) → m`, but it is almost surely negligible with respect to `m ^ n`. -/
theorem ae_tendsto_atTop_and_div_pow_zero_invSqMulLogSq (h : IsGaltonWatson invSqMulLogSq Z μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Z n ω) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (Z n ω : ℝ≥0∞) ^ (n : ℝ)⁻¹) atTop (𝓝 invSqMulLogSq.offspringMean) ∧
      Tendsto (fun n ↦ (Z n ω : ℝ) / invSqMulLogSq.offspringMean.toReal ^ n) atTop (𝓝 0) := by
  have := h.isProbabilityMeasure
  have hne : ∀ᵐ ω ∂μ, ¬ ∃ n, Z n ω = 0 := by
    have h0 := h.measureReal_exists_eq_zero
    rw [extinctionProb_eq_zero_iff.2 invSqMulLogSq_singleton_zero, measureReal_eq_zero_iff] at h0
    simpa only [ae_iff, not_not] using h0
  filter_upwards [hne, h.ae_extinct_or_tendsto_atTop (by simp), h.ae_tendsto_rpow_inv,
    h.ae_tendsto_div_pow_zero_of_not_integrable_mul_log not_integrable_mul_log_invSqMulLogSq]
    with ω h0 htop hroot hzero
  exact ⟨htop.resolve_left h0, hroot (not_exists.1 h0), hzero⟩

-- So the limit `W ≡ 0` vanishes with probability `1`, while the process never dies out.
example : invSqMulLogSq.extinctionProb = 0 := by simp

end TauCeti.Examples.GaltonWatsonKestenStigum
