/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.CriticalPGF
public import TauCeti.Probability.GaltonWatson.Extinction
import TauCeti.Analysis.SpecificLimits.Cesaro.ENNReal

/-!
# Kolmogorov's estimate for critical Galton–Watson processes

Let `ν` be an offspring law of mean one, with generating function `f = pgf id ν` and extended
variance `σ² = E (L - 1)² ∈ [0, ∞]`. A Galton–Watson process `Z` with offspring law `ν` survives
to generation `n` with probability `P(Z n > 0) = 1 - f^[n] 0`, and **Kolmogorov's estimate** says
that `n P(Z n > 0) → 2 / σ²` in `[0, ∞]`. No moment beyond the mean is assumed: the limit is `0`
when `σ² = ∞`, and it is `∞` for the point mass at one, where `σ² = 0` and `Z n = 1`.

The proof is the classical generating-function argument. With
`φ(s) = (1 - f s)⁻¹ - (1 - s)⁻¹`, the identity `(1 - f^[n] 0)⁻¹ = 1 + ∑ k < n, φ(f^[k] 0)`
telescopes. Unless `ν` is the point mass at one, `f^[k] 0` increases to the extinction
probability `1`, so `φ(f^[k] 0) → σ² / 2`, and so do the Cesàro means of these terms; inverting
gives the estimate.

## Main results

* `TauCeti.Probability.tendsto_natCast_mul_one_sub_iterate_pgf_zero`: for a mean-one offspring
  law, `n (1 - f^[n] 0) → 2 / σ²` in `[0, ∞]`.
* `MeasureTheory.Measure.IsGaltonWatson.tendsto_mul_measure_pos`: Kolmogorov's estimate
  `n P(Z n > 0) → 2 / σ²` for a critical Galton–Watson process.

## References

* H. Kesten, P. Ney and F. Spitzer, *The Galton–Watson process with mean one and finite
  variance*, Theory Probab. Appl. 11 (1966), 513–540, §2.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  Theorem 12.7 (i).
* A. N. Kolmogorov, *Zur Lösung einer biologischen Aufgabe*, Izv. NII Mat. Mekh. Tomsk. Univ. 2
  (1938), 1–6.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory

namespace TauCeti.Probability

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- For a law of positive mean, the iterates `f^[n] 0` of its generating function lie in
`[0, 1)`. -/
private theorem iterate_pgf_zero_mem_Ico (hmean : ν.offspringMean ≠ 0) (n : ℕ) :
    (pgf id ν)^[n] 0 ∈ Ico (0 : ℝ) 1 := by
  have h0 (n : ℕ) : 0 ≤ (pgf id ν)^[n] 0 := ((mapsTo_pgf_Icc ν).iterate n ⟨le_rfl, zero_le_one⟩).1
  refine ⟨h0 n, ?_⟩
  induction n with
  | zero => exact zero_lt_one
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact pgf_lt_one_of_offspringMean_ne_zero hmean (abs_lt.mpr ⟨by linarith [h0 n], ih⟩)

/-- For a mean-one offspring law, the reciprocal defects `(1 - f (f^[k] 0))⁻¹ - (1 - f^[k] 0)⁻¹`
along the iterates of the generating function tend to half the extended variance. -/
private theorem tendsto_ofReal_inv_one_sub_pgf_iterate_sub (hmean : ν.offspringMean = 1) :
    Tendsto (fun k ↦ ENNReal.ofReal ((1 - pgf id ν ((pgf id ν)^[k] 0))⁻¹ -
      (1 - (pgf id ν)^[k] 0)⁻¹)) atTop (𝓝 (eVar[(fun k : ℕ ↦ (k : ℝ)); ν] / 2)) := by
  have hlim := tendsto_ofReal_inv_one_sub_pgf_sub_inv_one_sub_of_offspringMean_eq_one hmean
  by_cases h1 : ν {1} = 1
  · -- The point mass at one: `f` is the identity, so every defect vanishes, and so does `σ²`.
    have h0 : ν {0} = 0 :=
      measure_mono_null (by simp) ((prob_compl_eq_zero_iff (measurableSet_singleton 1)).2 h1)
    have hf (t : ℝ) : pgf id ν t = t := by
      simpa [measureReal_def, h0, h1] using pgf_eq_of_add_eq_one ν (by simp [h0, h1]) t
    have hσ : eVar[(fun k : ℕ ↦ (k : ℝ)); ν] / 2 = 0 :=
      tendsto_nhds_unique hlim (by simp [hf])
    simp [hf, hσ]
  · -- Otherwise `f^[k] 0` increases to the extinction probability `1` from below.
    have hq : (Measure.extinctionProb ν) = 1 :=
      Measure.extinctionProb_eq_one_iff.2 ⟨hmean.le, h1⟩
    have hiter := tendsto_iterate_pgf_zero ν
    rw [← Measure.extinctionProb_eq_iSup, hq] at hiter
    exact hlim.comp (tendsto_nhdsWithin_iff.2 ⟨hiter, Eventually.of_forall fun k ↦
      (iterate_pgf_zero_mem_Ico (hmean.trans_ne one_ne_zero) k).2⟩)

/-- **Kolmogorov's estimate**, generating-function form. For an offspring law `ν` of mean one with
generating function `f`, `n (1 - f^[n] 0)` tends to `2 / σ²` in `[0, ∞]`, where `σ²` is the
extended variance of `ν`. The limit is `0` when `σ² = ∞` and `∞` when `ν` is the point mass at
one. -/
theorem tendsto_natCast_mul_one_sub_iterate_pgf_zero (hmean : ν.offspringMean = 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) * ENNReal.ofReal (1 - (pgf id ν)^[n] 0)) atTop
      (𝓝 (2 / eVar[(fun k : ℕ ↦ (k : ℝ)); ν])) := by
  set a : ℕ → ℝ := fun n ↦ (pgf id ν)^[n] 0 with ha_def
  have ha := iterate_pgf_zero_mem_Ico (ν := ν) (hmean.trans_ne one_ne_zero)
  set φ : ℕ → ℝ := fun k ↦ (1 - pgf id ν (a k))⁻¹ - (1 - a k)⁻¹ with hφ_def
  have hφ (k : ℕ) : 0 ≤ φ k :=
    inv_one_sub_pgf_sub_inv_one_sub_nonneg_of_offspringMean_eq_one hmean
      ⟨by linarith [(ha k).1], (ha k).2.le⟩
  -- The telescoping identity `(1 - f^[n] 0)⁻¹ = 1 + ∑ k < n, φ k`, read in `ℝ≥0∞`.
  have htel (n : ℕ) : (ENNReal.ofReal (1 - a n))⁻¹ =
      1 + ∑ k ∈ Finset.range n, ENNReal.ofReal (φ k) := by
    have hsum : ∑ k ∈ Finset.range n, φ k = (1 - a n)⁻¹ - (1 - a 0)⁻¹ := by
      simpa only [hφ_def, ha_def, ← Function.iterate_succ_apply' (pgf id ν)] using
        Finset.sum_range_sub (fun k ↦ (1 - a k)⁻¹) n
    rw [← ENNReal.ofReal_inv_of_pos (sub_pos.2 (ha n).2),
      ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hφ k, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun k _ ↦ hφ k), hsum]
    simp [ha_def]
  -- The Cesàro means of `φ k` tend to `σ² / 2`, and so does `(1 - f^[n] 0)⁻¹ / n`.
  have hmeans := ENNReal.tendsto_sum_range_div_of_tendsto (fun k ↦ ENNReal.ofReal_ne_top)
    (tendsto_ofReal_inv_one_sub_pgf_iterate_sub hmean)
  have hinv : Tendsto (fun n : ℕ ↦ (ENNReal.ofReal (1 - a n))⁻¹ / n) atTop
      (𝓝 (eVar[(fun k : ℕ ↦ (k : ℝ)); ν] / 2)) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ≥0∞)) atTop (𝓝 0) := by
      simpa only [one_div] using ENNReal.tendsto_inv_nat_nhds_zero
    simpa only [htel, ENNReal.add_div, zero_add] using h0.add hmeans
  rw [← ENNReal.inv_div (Or.inl ENNReal.ofNat_ne_top) (Or.inl two_ne_zero)]
  refine hinv.inv.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [ENNReal.inv_div (Or.inl (ENNReal.natCast_ne_top n)) (Or.inl (Nat.cast_ne_zero.2 hn)),
    div_eq_mul_inv, inv_inv]

end TauCeti.Probability

namespace MeasureTheory.Measure

open TauCeti.Probability

variable {ν : Measure ℕ} [IsProbabilityMeasure ν] {Ω : Type*} [MeasurableSpace Ω]
  {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

/-- A Galton–Watson process with offspring generating function `f` survives to generation `n`
with probability `1 - f^[n] 0`. -/
theorem IsGaltonWatson.measure_pos (h : IsGaltonWatson ν Z μ) (n : ℕ) :
    μ {ω | 0 < Z n ω} = ENNReal.ofReal (1 - (pgf id ν)^[n] 0) := by
  have := h.isProbabilityMeasure
  have hnull : NullMeasurableSet {ω | Z n ω = 0} μ :=
    (h.hasLaw n).aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton 0)
  have hcompl : {ω | 0 < Z n ω} = {ω | Z n ω = 0}ᶜ := by
    ext ω
    simp [Nat.pos_iff_ne_zero]
  rw [hcompl, prob_compl_eq_one_sub₀ hnull, ← ofReal_measureReal, h.measureReal_eq_zero,
    ENNReal.ofReal_sub _ ((mapsTo_pgf_Icc ν).iterate n ⟨le_rfl, zero_le_one⟩).1,
    ENNReal.ofReal_one]

/-- **Kolmogorov's estimate.** For a critical Galton–Watson process `Z`, whose offspring law `ν`
has mean one, `n P(Z n > 0)` tends to `2 / σ²` in `[0, ∞]`, where `σ² = E (L - 1)²` is the extended
variance of `ν`. No moment beyond the mean is assumed: the limit is `0` when `σ² = ∞`, and `∞`
when `ν` is the point mass at one. -/
theorem IsGaltonWatson.tendsto_mul_measure_pos (h : IsGaltonWatson ν Z μ)
    (hmean : ν.offspringMean = 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) * μ {ω | 0 < Z n ω}) atTop
      (𝓝 (2 / eVar[(fun k : ℕ ↦ (k : ℝ)); ν])) := by
  simpa only [h.measure_pos] using tendsto_natCast_mul_one_sub_iterate_pgf_zero hmean

end MeasureTheory.Measure
