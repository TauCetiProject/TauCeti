/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Probability.GaltonWatson.CriticalPGF
public import TauCeti.Probability.GaltonWatson.Extinction
public import TauCeti.Probability.GaltonWatson.Tree
import TauCeti.Probability.GaltonWatson.GenerationSize
import TauCeti.Analysis.SpecificLimits.Cesaro.ENNReal
import TauCeti.Topology.Instances.ENNReal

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
  `n P(Z n > 0) → 2 / σ²` for a critical Galton–Watson process;
  `MeasureTheory.Measure.IsGaltonWatson.tendsto_mul_measureReal_pos` is its real-valued form.
* `MeasureTheory.Measure.exists_mul_bgwLaw_real_generationSize_ne_zero_le`: a BGW tree of critical
  offspring law, other than the point mass at one, reaches generation `h` with probability
  `O(1 / h)`. In particular `√n` times the probability that it reaches generation `⌈δ √n⌉` stays
  bounded (`MeasureTheory.Measure.isBoundedUnder_sqrt_mul_bgwLaw`).

## References

* H. Kesten, P. Ney and F. Spitzer, *The Galton–Watson process with mean one and finite
  variance*, Theory Probab. Appl. 11 (1966), 513–540, §2.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  Theorem 12.7 (i).
* A. N. Kolmogorov, *Zur Lösung einer biologischen Aufgabe*, Izv. NII Mat. Mekh. Tomsk. Univ. 2
  (1938), 1–6.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology ProbabilityTheory

namespace TauCeti.Probability

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- For a mean-one offspring law, the reciprocal defects `(1 - f (f^[k] 0))⁻¹ - (1 - f^[k] 0)⁻¹`
along the iterates of the generating function tend to half the extended variance. -/
private theorem tendsto_ofReal_inv_one_sub_pgf_iterate_sub (hmean : ν.offspringMean = 1) :
    Tendsto (fun k ↦ ENNReal.ofReal ((1 - pgf id ν ((pgf id ν)^[k] 0))⁻¹ -
      (1 - (pgf id ν)^[k] 0)⁻¹)) atTop (𝓝 (eVar[(fun k : ℕ ↦ (k : ℝ)); ν] / 2)) := by
  have hlim := tendsto_ofReal_inv_one_sub_pgf_sub_inv_one_sub_of_offspringMean_eq_one hmean
  by_cases h1 : ν {1} = 1
  · -- The point mass at one: `f` is the identity, so every defect vanishes, and so does `σ²`.
    have hf (t : ℝ) : pgf id ν t = t := pgf_apply_eq_self_of_measure_singleton_eq_one h1 t
    have hσ : eVar[(fun k : ℕ ↦ (k : ℝ)); ν] / 2 = 0 :=
      tendsto_nhds_unique hlim (by simp [hf])
    simp [hf, hσ]
  · -- Otherwise `f^[k] 0` increases to the extinction probability `1` from below.
    exact hlim.comp (tendsto_iterate_pgf_zero_nhdsLT_one
      (hmean.trans_ne one_ne_zero) hmean.le h1)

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
    simpa only [htel, ENNReal.add_div, zero_add] using
      (ENNReal.tendsto_const_div_atTop_nhds_zero_nat ENNReal.one_ne_top).add hmeans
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

/-- **Kolmogorov's estimate.** For a critical Galton–Watson process `Z`, whose offspring law `ν`
has mean one, `n P(Z n > 0)` tends to `2 / σ²` in `[0, ∞]`, where `σ² = E (L - 1)²` is the extended
variance of `ν`. No moment beyond the mean is assumed: the limit is `0` when `σ² = ∞`, and `∞`
when `ν` is the point mass at one. -/
theorem IsGaltonWatson.tendsto_mul_measure_pos (h : IsGaltonWatson ν Z μ)
    (hmean : ν.offspringMean = 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) * μ {ω | 0 < Z n ω}) atTop
      (𝓝 (2 / eVar[(fun k : ℕ ↦ (k : ℝ)); ν])) := by
  simpa only [h.measure_pos] using tendsto_natCast_mul_one_sub_iterate_pgf_zero hmean

/-- **Kolmogorov's estimate**, real-valued form. For a critical Galton–Watson process `Z` whose
offspring law `ν` is not the point mass at one, `n P(Z n > 0)` tends to `2 / σ²`, where `σ²` is the
variance of `ν`. When `ν` has infinite variance, `Var` takes the value `0` and the limit is
`2 / 0 = 0`. -/
theorem IsGaltonWatson.tendsto_mul_measureReal_pos (h : IsGaltonWatson ν Z μ)
    (hmean : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * μ.real {ω | 0 < Z n ω}) atTop
      (𝓝 (2 / Var[(fun k : ℕ ↦ (k : ℝ)); ν])) := by
  have h0 : eVar[(fun k : ℕ ↦ (k : ℝ)); ν] ≠ 0 :=
    (evariance_eq_zero_iff_of_offspringMean_eq_one hmean).not.mpr h1
  simpa [Function.comp_def, measureReal_def, variance, ENNReal.toReal_div] using
    (ENNReal.tendsto_toReal (ENNReal.div_ne_top ENNReal.ofNat_ne_top h0)).comp
      (h.tendsto_mul_measure_pos hmean)

omit [IsProbabilityMeasure ν] in
/-- **Kolmogorov's bound for the BGW tree.** For a critical offspring law `ν` other than the point
mass at one, a BGW tree reaches generation `h` with probability at most `C / h`, for some `C > 0`
and all `h ≥ 1`. No moment beyond the mean is assumed. The bound is stated after multiplication by
`h`, and is trivial for `h = 0`. If `ν` is not a probability measure, then `bgwLaw ν = 0` by
convention. -/
theorem exists_mul_bgwLaw_real_generationSize_ne_zero_le (hmean : ν.offspringMean = 1)
    (h1 : ν {1} ≠ 1) :
    ∃ C > (0 : ℝ), ∀ h : ℕ, h * (bgwLaw ν).real {T | T.generationSize h ≠ 0} ≤ C := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · exact ⟨1, one_pos, fun h ↦ by simp [bgwLaw_of_not_isProbabilityMeasure hν]⟩
  obtain ⟨C, hC⟩ :=
    ((isGaltonWatson_generationSize ν).tendsto_mul_measureReal_pos hmean h1).bddAbove_range
  refine ⟨|C| + 1, by positivity, fun h ↦ ?_⟩
  have hCh := hC (Set.mem_range_self h)
  simp only [Nat.pos_iff_ne_zero] at hCh
  linarith [le_abs_self C]

omit [IsProbabilityMeasure ν] in
/-- For a critical offspring law other than the point mass at one, `√n` times the probability that
a tree reaches generation `⌈δ (n / √n)⌉ = ⌈δ √n⌉` stays bounded, for every `δ > 0`. This is the
bound on the survival probabilities at the scale `B n = √n`, written with `n / B n` as the scale of
the height. -/
theorem isBoundedUnder_sqrt_mul_bgwLaw (hcrit : ν.offspringMean = 1)
    (h1 : ν {1} ≠ 1) {δ : ℝ} (hδ : 0 < δ) :
    atTop.IsBoundedUnder (· ≤ ·) fun n : ℕ ↦
      √n * (bgwLaw ν).real {T | T.generationSize ⌈δ * (n / √n)⌉₊ ≠ 0} := by
  obtain ⟨C, -, hC⟩ := exists_mul_bgwLaw_real_generationSize_ne_zero_le hcrit h1
  refine isBoundedUnder_of ⟨C / δ, fun n ↦ ?_⟩
  set h := ⌈δ * (n / √n)⌉₊
  have h2 : δ * √n ≤ h := by
    rw [← Real.div_sqrt (x := (n : ℝ))]
    exact Nat.le_ceil _
  rw [le_div_iff₀ hδ]
  calc _ = δ * √n * (bgwLaw ν).real {T | T.generationSize h ≠ 0} := by ring
    _ ≤ h * (bgwLaw ν).real {T | T.generationSize h ≠ 0} := by gcongr
    _ ≤ C := hC h

end MeasureTheory.Measure
