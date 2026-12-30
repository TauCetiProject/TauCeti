/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Extinction
public import TauCeti.Probability.MarkovChain.Recurrence
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Extinction or escape to infinity for the Galton–Watson process

Unless each individual has exactly one child, the expected number of visits to every positive
population size is finite from any initial size. The first Borel–Cantelli lemma then gives the
extinction or escape dichotomy, without a moment assumption.

Write `f` for the offspring generating function. Choose two distinct consecutive iterates in
the unit interval and call them `a > b`. Then `a ^ k - b ^ k` is positive for every positive `k`.
Starting with `j` individuals, its expectation at generation `n` is the difference of the
`j`-th powers of two successive iterates of `f`, in decreasing order. The sum telescopes.

## Main results

* `MeasureTheory.Measure.tsum_gwKernel_pow_apply_singleton_ne_top`: the sum of the probabilities
  of occupying a fixed positive state is finite.
* `MeasureTheory.Measure.gwKernel_isTransient`: every positive population size is transient.
* `MeasureTheory.Measure.IsGaltonWatson.ae_extinct_or_tendsto_atTop`: almost every path hits
  zero or tends to infinity.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  Proposition 5.1.
-/

public section

open Filter Set ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace MeasureTheory.Measure

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

private theorem exists_consecutive_pgf_ne (h1 : ν {1} ≠ 1) :
    ∃ a b : ℝ, 0 ≤ b ∧ b < a ∧ a ≤ 1 ∧ (pgf id ν a = b ∨ pgf id ν b = a) := by
  obtain ⟨s, hs, hne⟩ :=
    (Ioo_infinite (show (0 : ℝ) < 1 from zero_lt_one)).nontrivial.exists_ne ν.extinctionProb
  have hf := mapsTo_pgf_Icc ν ⟨hs.1.le, hs.2.le⟩
  have hfs : pgf id ν s ≠ s := fun he ↦
    hne (eq_extinctionProb_of_pgf_eq_self h1 hs.1.le hs.2 he)
  rcases hfs.lt_or_gt with hlt | hgt
  · exact ⟨s, _, hf.1, hlt, hs.2.le, .inl rfl⟩
  · exact ⟨_, s, hs.1.le, hgt, hf.2, .inr rfl⟩

private theorem summable_integral_sub_pow_gwKernel (j : ℕ)
    {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1)
    (hf : pgf id ν a = b ∨ pgf id ν b = a) :
    Summable (fun n : ℕ ↦ ∫ k, a ^ k - b ^ k ∂(ν.gwKernel ^ n) j) := by
  have ha' : |a| ≤ 1 := by rwa [abs_of_nonneg (hb.trans hba)]
  have hb' : |b| ≤ 1 := by rw [abs_of_nonneg hb]; exact hba.trans ha
  have he (n : ℕ) : ∫ k, a ^ k - b ^ k ∂(ν.gwKernel ^ n) j =
      (pgf id ν)^[n] a ^ j - (pgf id ν)^[n] b ^ j := by
    rw [integral_sub (integrable_pow_of_abs_le_one (μ := (ν.gwKernel ^ n) j) aemeasurable_id' ha')
      (integrable_pow_of_abs_le_one aemeasurable_id' hb')]
    rw [← pgf_gwKernel_pow_apply n j ha', ← pgf_gwKernel_pow_apply n j hb', pgf_def, pgf_def]
    simp only [id_eq]
  refine summable_of_sum_range_le (c := 1)
    (fun n ↦ integral_nonneg fun ω ↦ sub_nonneg.mpr (pow_le_pow_left₀ hb hba _)) ?_
  intro N
  simp_rw [he]
  rcases hf with hf | hf
  · have hN := (mapsTo_pgf_Icc ν).iterate N (show a ∈ Icc 0 1 from ⟨hb.trans hba, ha⟩)
    simp_rw [← hf, ← Function.iterate_succ_apply]
    rw [Finset.sum_range_sub' (fun n ↦ (pgf id ν)^[n] a ^ j)]
    exact (sub_le_self _ (pow_nonneg hN.1 j)).trans (pow_le_one₀ (hb.trans hba) ha)
  · have hN := (mapsTo_pgf_Icc ν).iterate N (show b ∈ Icc 0 1 from ⟨hb, hba.trans ha⟩)
    simp_rw [← hf, ← Function.iterate_succ_apply]
    rw [Finset.sum_range_sub (fun n ↦ (pgf id ν)^[n] b ^ j)]
    exact (sub_le_self _ (pow_nonneg hb j)).trans (pow_le_one₀ hN.1 hN.2)

/-- Every positive population size has finite expected occupation time, unless the
offspring distribution is concentrated at one. -/
theorem tsum_gwKernel_pow_apply_singleton_ne_top (h1 : ν {1} ≠ 1) (j : ℕ) {k : ℕ} (hk : k ≠ 0) :
    (∑' n : ℕ, (ν.gwKernel ^ n) j {k}) ≠ ∞ := by
  obtain ⟨a, b, hb, hba, ha, hf⟩ := exists_consecutive_pgf_ne h1
  let d := a ^ k - b ^ k
  have hd : 0 < d := sub_pos.mpr (pow_lt_pow_left₀ hba hb hk)
  have hs := summable_integral_sub_pow_gwKernel j hb hba.le ha hf
  refine (lt_of_le_of_lt (tsum_le_tsum fun n ↦ ?_) (hs.div_const d).tsum_ofReal_lt_top).ne
  have hi (t : ℝ) (ht : t ∈ Icc 0 1) :
      Integrable (fun i : ℕ ↦ t ^ i) ((ν.gwKernel ^ n) j) :=
    integrable_pow_of_abs_le_one aemeasurable_id' (by rw [abs_of_nonneg ht.1]; exact ht.2)
  have hD := (hi a ⟨hb.trans hba.le, ha⟩).sub (hi b ⟨hb, hba.le.trans ha⟩)
  rw [← integral_div]
  refine (hD.div_const d).measure_le_integral
    (.of_forall fun ω ↦ div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb hba.le _)) hd.le) ?_
  rintro i (rfl : i = k)
  exact (div_self hd.ne').ge

/-- For a Galton–Watson chain each positive state is transient unless every individual
has exactly one child. -/
theorem gwKernel_isTransient (h1 : ν {1} ≠ 1) {k : ℕ} (hk : k ≠ 0) :
    ν.gwKernel.IsTransient k := by
  rw [Kernel.isTransient_iff, Kernel.isRecurrent_iff_tsum_eq_top]
  exact tsum_gwKernel_pow_apply_singleton_ne_top h1 k hk

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

/-- **Extinction or escape.** Except for deterministic one-child reproduction, almost
every Galton–Watson population either dies out or tends to infinity. -/
theorem IsGaltonWatson.ae_extinct_or_tendsto_atTop (h : IsGaltonWatson ν Z μ)
    (h1 : ν {1} ≠ 1) :
    ∀ᵐ ω ∂μ, (∃ n, Z n ω = 0) ∨ Tendsto (fun n ↦ Z n ω) atTop atTop := by
  have hne (k : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Z n ω ≠ k + 1 :=
    ae_eventually_notMem (s := fun n ↦ {ω | Z n ω = k + 1}) (by
      have he (n : ℕ) : μ {ω | Z n ω = k + 1} = (ν.gwKernel ^ n) 1 {k + 1} :=
        (h.hasLaw n).measure_eq (p := (· = k + 1)) (measurableSet_singleton _)
      simp_rw [he]
      exact tsum_gwKernel_pow_apply_singleton_ne_top h1 1 (Nat.succ_ne_zero k))
  filter_upwards [ae_all_iff.2 hne] with ω hw
  by_cases he : ∃ n, Z n ω = 0
  · exact .inl he
  right
  refine (show Tendsto (fun n ↦ Z n ω) atTop Filter.cofinite from ?_).mono_right
    Nat.cofinite_eq_atTop.le
  refine le_cofinite_iff_eventually_ne.mpr ?_
  rintro (_ | k)
  · exact eventually_map.mpr (.of_forall fun n hn ↦ he ⟨n, hn⟩)
  · exact eventually_map.mpr (hw k)

end MeasureTheory.Measure
