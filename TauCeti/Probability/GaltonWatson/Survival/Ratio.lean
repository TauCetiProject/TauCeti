/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Extinction
public import TauCeti.Probability.GeneratingFunction.Endpoint
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Ratios of survival probabilities of a Bienaymé–Galton–Watson process

Let `ν` be an offspring law, a probability measure on `ℕ`, with generating function
`f = pgf id ν` and mean `m = ν.offspringMean` in `[0, ∞]`, and let `Z` be a Bienaymé–Galton–Watson
(BGW) process with offspring law `ν` started from one individual. The probability that the
process survives to generation `n` is `q n = P(Z n > 0) = 1 - f^[n] 0`, and these satisfy
`q (n + 1) = 1 - f (1 - q n)`.

When `m ≤ 1`, the successive ratios `q (n + 1) / q n` tend to `m`. If `0 < m ≤ 1` and `ν` is not
the point mass at `1`, the process dies out almost surely, so `q n → 0`, and `q (n + 1) / q n` is
the left secant `(f 1 - f s) / (1 - s)` of `f` at `s = f^[n] 0`, which tends to `m` as `s ↑ 1`.
For the point mass at `0`, the iterates reach `1` at the first step and the formalized ratio is
eventually `0 / 0 = 0` in Lean. When `m > 0`, every `q n` is positive. Under `0 < m ≤ 1`, for each
fixed `k` the ratios `q (n + k) / q n` tend to `m ^ k` and `q n / q (n + k)` to `m ^ (-k)`. This is
the analytic step of the proof of Kesten's theorem on the BGW tree conditioned to survive, critical
or subcritical.

The hypothesis `m ≤ 1` cannot be dropped: for `ν = ½ δ_1 + ½ δ_2` there is no extinction, every
`q n` is `1`, and the ratios tend to `1`, not to `m = 3 / 2`.

## Main results

* `TauCeti.Probability.tendsto_one_sub_iterate_pgf_zero_succ_div`: if `m ≤ 1`, then
  `(1 - f^[n + 1] 0) / (1 - f^[n] 0) → m`.
* `TauCeti.Probability.tendsto_one_sub_iterate_pgf_zero_add_div`: if `0 < m ≤ 1`, then
  `(1 - f^[n + k] 0) / (1 - f^[n] 0) → m ^ k`.
* `MeasureTheory.Measure.IsGaltonWatson.tendsto_measureReal_pos_succ_div`,
  `MeasureTheory.Measure.IsGaltonWatson.tendsto_measureReal_pos_add_div`,
  `MeasureTheory.Measure.IsGaltonWatson.tendsto_measureReal_pos_div_add`: the same limits
  for the survival probabilities `P(Z n > 0)` of a BGW process.
* `TauCeti.Probability.tendsto_one_sub_iterate_pgf_zero_pow_div`: if `0 < m ≤ 1` and `ν` is not
  the point mass at `1`, then `(1 - (f^[n] 0) ^ z) / (1 - f^[h + n] 0) → z m^(-h)`.

## References

* H. Kesten, *Subdiffusive behavior of random walk on a random cluster*, Ann. Inst. H. Poincaré
  Probab. Statist. 22 (1986), 425–487, (1.13)–(1.15), pp. 429–430.
* R. Abraham and J.-F. Delmas, *An introduction to Bienaymé–Galton–Watson trees and their local
  limits*, arXiv:1506.05571v3, §3.3.1, Lemma 3.13 (with `n₁ = +∞`) and its proof, p. 21.
* The ratio limit is ported from random-trees-lean v1.0.1
  (https://github.com/igor-kortchemski/random-trees-lean), modules
  `BGW.LocallyFinite.SubcriticalSurvival` (`survival_ratio_tendsto`, `offspringSlope_tendsto`),
  `BGW.LocallyFinite.CriticalSurvival` and `BGW.StableTrees.SurvivalDynamics`
  (`tendsto_survivalProb_succ_div`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace TauCeti.Probability

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- If the offspring mean is `0`, the successive survival ratio tends to `0`. -/
private theorem tendsto_one_sub_iterate_pgf_zero_succ_div_of_offspringMean_zero
    (hm0 : ν.offspringMean = 0) :
    Tendsto (fun n ↦ (1 - (pgf id ν)^[n + 1] 0) / (1 - (pgf id ν)^[n] 0)) atTop
      (𝓝 ν.offspringMean.toReal) := by
  have hν : ν = Measure.dirac 0 := Measure.eq_dirac_zero_of_offspringMean_eq_zero hm0
  have hpgf : pgf id ν = fun _ ↦ 1 := by
    rw [hν]
    funext z
    simp
  have hs (n : ℕ) : (pgf id ν)^[n + 1] 0 = 1 := by
    rw [Function.iterate_succ_apply', hpgf]
  rw [hm0, ENNReal.toReal_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp [hs]

/-- **Ratio of successive survival probabilities.** If the offspring mean `m` is at most `1`, then
`(1 - f^[n + 1] 0) / (1 - f^[n] 0)` tends to `m`. -/
theorem tendsto_one_sub_iterate_pgf_zero_succ_div (hm : ν.offspringMean ≤ 1) :
    Tendsto (fun n ↦ (1 - (pgf id ν)^[n + 1] 0) / (1 - (pgf id ν)^[n] 0)) atTop
      (𝓝 ν.offspringMean.toReal) := by
  by_cases h1 : ν {1} = 1
  · have hν : ν = Measure.dirac 1 := Measure.eq_dirac_of_measure_singleton_eq_one h1
    have hpgf : pgf id ν = id := funext (pgf_apply_eq_self_of_measure_singleton_eq_one h1)
    have hs (n : ℕ) : (pgf id ν)^[n] 0 = 0 := by rw [hpgf]; simp
    rw [hν] at hs ⊢
    simp [hs]
  by_cases hm0 : ν.offspringMean = 0
  · exact tendsto_one_sub_iterate_pgf_zero_succ_div_of_offspringMean_zero hm0
  · have hm_top : ν.offspringMean ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hm
    have hs_lim : Tendsto (fun n ↦ (pgf id ν)^[n] 0) atTop (𝓝[<] 1) :=
      tendsto_iterate_pgf_zero_nhdsLT_one hm0 hm h1
    have hsec := (tendsto_ofReal_pgf_secant_nhdsLT_one ν).comp hs_lim
    rw [pgf_one, probReal_univ, ← Measure.offspringMean_def] at hsec
    have ht := (ENNReal.tendsto_toReal hm_top).comp hsec
    have hnonneg (n : ℕ) :
        0 ≤ (1 - pgf id ν ((pgf id ν)^[n] 0)) / (1 - (pgf id ν)^[n] 0) := by
      exact div_nonneg
        (sub_nonneg.2 (mapsTo_pgf_Icc ν (iterate_pgf_zero_mem_Icc ν n)).2)
        (sub_nonneg.2 (iterate_pgf_zero_mem_Icc ν n).2)
    refine ht.congr' (.of_forall fun n ↦ ?_)
    simp only [Function.comp_def]
    rw [ENNReal.toReal_ofReal (hnonneg n), Function.iterate_succ_apply']

/-- **Ratio of survival probabilities `k` generations apart.** If the offspring mean `m`
satisfies `0 < m ≤ 1`, then `(1 - f^[n + k] 0) / (1 - f^[n] 0)` tends to `m ^ k`. -/
theorem tendsto_one_sub_iterate_pgf_zero_add_div (hm0 : ν.offspringMean ≠ 0)
    (hm : ν.offspringMean ≤ 1) (k : ℕ) :
    Tendsto (fun n ↦ (1 - (pgf id ν)^[n + k] 0) / (1 - (pgf id ν)^[n] 0)) atTop
      (𝓝 (ν.offspringMean.toReal ^ k)) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, pow_zero]
    refine tendsto_const_nhds.congr' (.of_forall fun n ↦ ?_)
    exact (div_self (one_sub_iterate_pgf_zero_pos hm0 n).ne').symm
  | succ k ih =>
    have hlim := ((tendsto_one_sub_iterate_pgf_zero_succ_div hm).comp
      (tendsto_add_atTop_nat k)).mul ih
    rw [pow_succ']
    refine hlim.congr' (.of_forall fun n ↦ ?_)
    simp only [Function.comp_def]
    rw [← Nat.add_assoc,
      div_mul_div_cancel₀ (one_sub_iterate_pgf_zero_pos hm0 (n + k)).ne']

end TauCeti.Probability

namespace MeasureTheory.Measure

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]
  {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

/-- **Ratio of successive survival probabilities** of a BGW process: if the offspring mean `m` is
at most `1`, then `P(Z (n + 1) > 0) / P(Z n > 0)` tends to `m`. -/
theorem IsGaltonWatson.tendsto_measureReal_pos_succ_div (h : IsGaltonWatson ν Z μ)
    (hm : ν.offspringMean ≤ 1) :
    Tendsto (fun n ↦ μ.real {ω | 0 < Z (n + 1) ω} / μ.real {ω | 0 < Z n ω}) atTop
      (𝓝 ν.offspringMean.toReal) := by
  simpa only [h.measureReal_pos] using tendsto_one_sub_iterate_pgf_zero_succ_div hm

/-- **Ratio of survival probabilities `k` generations apart** of a BGW process: if the offspring
mean `m` satisfies `0 < m ≤ 1`, then `P(Z (n + k) > 0) / P(Z n > 0)` tends to `m ^ k`. -/
theorem IsGaltonWatson.tendsto_measureReal_pos_add_div (h : IsGaltonWatson ν Z μ)
    (hm0 : ν.offspringMean ≠ 0) (hm : ν.offspringMean ≤ 1) (k : ℕ) :
    Tendsto (fun n ↦ μ.real {ω | 0 < Z (n + k) ω} / μ.real {ω | 0 < Z n ω}) atTop
      (𝓝 (ν.offspringMean.toReal ^ k)) := by
  simpa only [h.measureReal_pos] using
    tendsto_one_sub_iterate_pgf_zero_add_div hm0 hm k

/-- **The survival ratio in Kesten's theorem**: if the offspring mean `m` of a BGW process
satisfies `0 < m ≤ 1`, then `P(Z n > 0) / P(Z (n + k) > 0)` tends to `m ^ (-k)`. -/
theorem IsGaltonWatson.tendsto_measureReal_pos_div_add (h : IsGaltonWatson ν Z μ)
    (hm0 : ν.offspringMean ≠ 0) (hm : ν.offspringMean ≤ 1) (k : ℕ) :
    Tendsto (fun n ↦ μ.real {ω | 0 < Z n ω} / μ.real {ω | 0 < Z (n + k) ω}) atTop
      (𝓝 (ν.offspringMean.toReal ^ k)⁻¹) := by
  have hm_top : ν.offspringMean ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hm
  have hm_toReal : 0 < ν.offspringMean.toReal := ENNReal.toReal_pos hm0 hm_top
  have hlim := (h.tendsto_measureReal_pos_add_div hm0 hm k).inv₀
    (pow_ne_zero k hm_toReal.ne')
  simpa only [inv_div] using hlim

end MeasureTheory.Measure

namespace TauCeti.Probability

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- The analytic step of Kesten's theorem. Let `s n = f^[n] 0` be the probability that generation
`n` is empty. For an offspring law of mean `0 < m ≤ 1` other than the point mass at `1`,
`(1 - s n ^ z) / (1 - s (h + n)) → z m^(-h)`: since `s n → 1`, the numerator is `(1 - s n) z` to
first order, and `(1 - s n) / (1 - s (h + n)) → m^(-h)`. -/
theorem tendsto_one_sub_iterate_pgf_zero_pow_div (hm0 : ν.offspringMean ≠ 0)
    (hm : ν.offspringMean ≤ 1) (h1 : ν {1} ≠ 1) (h z : ℕ) :
    Tendsto (fun n ↦ (1 - ((pgf id ν)^[n] 0) ^ z) / (1 - (pgf id ν)^[h + n] 0)) atTop
      (𝓝 (z * (ν.offspringMean.toReal ^ h)⁻¹)) := by
  have hs : Tendsto (fun n ↦ (pgf id ν)^[n] 0) atTop (𝓝 1) :=
    tendsto_nhds_of_tendsto_nhdsWithin (tendsto_iterate_pgf_zero_nhdsLT_one hm0 hm h1)
  have H := Measure.isGaltonWatson_coord (ν := ν)
  have hratio : Tendsto (fun n ↦ (1 - (pgf id ν)^[n] 0) / (1 - (pgf id ν)^[h + n] 0)) atTop
      (𝓝 (ν.offspringMean.toReal ^ h)⁻¹) := by
    simpa only [H.measureReal_pos, add_comm _ h] using H.tendsto_measureReal_pos_div_add hm0 hm h
  -- `1 - s^z = (1 - s) ∑_{i < z} s^i`, and each `s n ^ i` tends to `1`.
  have hsum : Tendsto (fun n ↦ ∑ i ∈ Finset.range z, ((pgf id ν)^[n] 0) ^ i) atTop (𝓝 z) := by
    simpa using tendsto_finsetSum (Finset.range z) fun i _ ↦ hs.pow i
  exact (hsum.mul hratio).congr fun n ↦ by rw [← mul_div_assoc, geom_sum_mul_neg]

end TauCeti.Probability
