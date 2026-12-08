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

When `m ≤ 1`, the successive ratios `q (n + 1) / q n` tend to `m`. Unless `ν` is the point mass at
`1`, the process dies out almost surely, so `q n → 0`, and `q (n + 1) / q n` is the left secant
`(f 1 - f s) / (1 - s)` of `f` at `s = f^[n] 0`, which tends to `m` as `s ↑ 1`. When moreover
`m > 0`, every `q n` is positive, and for each fixed `k` the ratios `q (n + k) / q n` tend to
`m ^ k` and `q n / q (n + k)` to `m ^ (-k)`. This is the analytic step of the proof of Kesten's
theorem on the BGW tree conditioned to survive, critical or subcritical.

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

## References

* H. Kesten, *Subdiffusive behavior of random walk on a random cluster*, Ann. Inst. H. Poincaré
  Probab. Statist. 22 (1986), 425–487, (1.13)–(1.15), pp. 429–430.
* R. Abraham and J.-F. Delmas, *An introduction to Bienaymé–Galton–Watson trees and their local
  limits*, arXiv:1506.05571v3, proof of Theorem 3.1, p. 15.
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

/-- If the offspring law is concentrated at `1`, the successive survival ratio tends to the
offspring mean. -/
private theorem tendsto_one_sub_iterate_pgf_zero_succ_div_of_singleton_one
    (h1 : ν {1} = 1) :
    Tendsto (fun n ↦ (1 - (pgf id ν)^[n + 1] 0) / (1 - (pgf id ν)^[n] 0)) atTop
      (𝓝 ν.offspringMean.toReal) := by
  have hν : ν = Measure.dirac 1 := Measure.eq_dirac_of_measure_singleton_eq_one h1
  have hpgf : pgf id ν = id := by
    rw [hν]
    funext z
    simp
  have hs (n : ℕ) : (pgf id ν)^[n] 0 = 0 := by rw [hpgf]; simp
  rw [hν] at hs ⊢
  simp [hs]

/-- If the offspring mean is `0`, the successive survival ratio tends to `0`. -/
private theorem tendsto_one_sub_iterate_pgf_zero_succ_div_of_offspringMean_zero
    (hm0 : ν.offspringMean = 0) :
    Tendsto (fun n ↦ (1 - (pgf id ν)^[n + 1] 0) / (1 - (pgf id ν)^[n] 0)) atTop
      (𝓝 ν.offspringMean.toReal) := by
  have hint : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν = 0 := by
    rw [← Measure.offspringMean_def, hm0]
  have hae : ∀ᵐ k : ℕ ∂ν, k = 0 := by
    filter_upwards [(lintegral_eq_zero_iff (by fun_prop)).1 hint] with k hk
    simpa using hk
  have hcompl : ν {0}ᶜ = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hae] with k hk
    simp [hk]
  have hν0 : ν {0} = 1 := (prob_compl_eq_zero_iff (measurableSet_singleton 0)).1 hcompl
  have hν : ν = Measure.dirac 0 := Measure.eq_dirac_of_measure_singleton_eq_one hν0
  have hpgf : pgf id ν = fun _ ↦ 1 := by
    rw [hν]
    funext z
    simp
  have hs (n : ℕ) : (pgf id ν)^[n + 1] 0 = 1 := by
    induction n with
    | zero => simp [hpgf]
    | succ n ih => rw [Function.iterate_succ_apply', ih, hpgf]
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
  classical
  by_cases h1 : ν {1} = 1
  · exact tendsto_one_sub_iterate_pgf_zero_succ_div_of_singleton_one h1
  by_cases hm0 : ν.offspringMean = 0
  · exact tendsto_one_sub_iterate_pgf_zero_succ_div_of_offspringMean_zero hm0
  · have hm_top : ν.offspringMean ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hm
    have hext : ν.extinctionProb = 1 := Measure.extinctionProb_eq_one_iff.2 ⟨hm, h1⟩
    have hs_top : Tendsto (fun n ↦ (pgf id ν)^[n] 0) atTop (𝓝 1) := by
      have ht := tendsto_iterate_pgf_zero ν
      rwa [← Measure.extinctionProb_eq_iSup, hext] at ht
    have hs_lt (n : ℕ) : (pgf id ν)^[n] 0 < 1 :=
      (iterate_pgf_zero_mem_Ico hm0 n).2
    have hs_lim : Tendsto (fun n ↦ (pgf id ν)^[n] 0) atTop (𝓝[<] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨hs_top, .of_forall hs_lt⟩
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
    rw [show n + (k + 1) = n + k + 1 by omega,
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
