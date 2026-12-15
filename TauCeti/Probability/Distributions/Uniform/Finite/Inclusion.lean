/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Probability.UniformOn
import Mathlib.Basic.ENNReal.Inv

/-!
# Inclusion probabilities for uniform finite samples

The uniform measure on `s.powersetCard n` assigns a sample the same weight as any other
sample of size `n`. The probability of including a prescribed subset is the ratio of
the binomial counts. The count formula includes unattainable sample sizes, for which the
uniform measure is zero.

The counting argument is adapted from [Axiom Math's `CycleCutoff`](https://github.com/AxiomMath/CycleCutoff/blob/4e849131d4de455192aaae9ef510b90a1e81fb2b/CycleCutoff/FiniteProbability/SampleSumVariance.lean#L31-L95),
using Mathlib's native uniform measure and subset counting lemma.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {α : Type*} [MeasurableSpace (Finset α)]

namespace Finset

open Classical in
/-- The probability of containing `t` in a uniform sample of size `n` from `s`.
Only the support and the part of it in the event need to be measurable. -/
theorem uniformOn_powersetCard_subset_of_measurable (s t : Finset α) (n : ℕ)
    (hs : MeasurableSet (s.powersetCard n : Set (Finset α)))
    (ht : MeasurableSet ((s.powersetCard n : Set (Finset α)) ∩ {u | t ⊆ u})) :
    uniformOn (s.powersetCard n : Set (Finset α)) {u | t ⊆ u} =
      if t ⊆ s ∧ t.card ≤ n then
        ((s.card - t.card).choose (n - t.card) : ℝ≥0∞) / s.card.choose n
      else 0 := by
  let f := (s.powersetCard n).filter (t ⊆ ·)
  have he : (s.powersetCard n : Set (Finset α)) ∩ {u | t ⊆ u} = (f : Set (Finset α)) := by
    ext u
    simp [f]
  rw [uniformOn, cond_apply hs, he, Measure.count_apply_finset' hs,
    Measure.count_apply_finset' (he ▸ ht), card_powersetCard, ← ENNReal.div_eq_inv_mul]
  by_cases h : t ⊆ s ∧ t.card ≤ n
  · rw [ite_eq_left h, card_filter_powersetCard_subset t s n h.1 h.2]
  · have hf : f = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨hu₁, hu₂⟩ := mem_filter.mp hu
      obtain ⟨hus, huc⟩ := mem_powersetCard.mp hu₁
      exact h ⟨hu₂.trans hus, huc ▸ card_le_card hu₂⟩
    simp [h, hf]

open Classical in
/-- The subset-inclusion formula on a measurable space with measurable singletons. -/
theorem uniformOn_powersetCard_subset [MeasurableSingletonClass (Finset α)]
    (s t : Finset α) (n : ℕ) :
    uniformOn (s.powersetCard n : Set (Finset α)) {u | t ⊆ u} =
      if t ⊆ s ∧ t.card ≤ n then
        ((s.card - t.card).choose (n - t.card) : ℝ≥0∞) / s.card.choose n
      else 0 :=
  s.uniformOn_powersetCard_subset_of_measurable t n (s.powersetCard n).measurableSet
    ((s.powersetCard n).finite_toSet.subset Set.inter_subset_left).measurableSet

end Finset

namespace TauCeti.Probability

open Finset

/-- For an attainable sample size, the probability of including `t` is the ratio of
the counts of `t.card`-subsets of a sample and of the population. -/
theorem uniformOn_powersetCard_subset_eq_choose_div [MeasurableSingletonClass (Finset α)]
    {s t : Finset α} (ht : t ⊆ s) {n : ℕ} (hn : n ≤ s.card) :
    uniformOn (s.powersetCard n : Set (Finset α)) {u | t ⊆ u} =
      (n.choose t.card : ℝ≥0∞) / s.card.choose t.card := by
  rw [Finset.uniformOn_powersetCard_subset]
  by_cases h : t.card ≤ n
  · rw [ite_eq_left ⟨ht, h⟩]
    rw [ENNReal.div_eq_div_iff
      (by exact_mod_cast (Nat.choose_pos (card_le_card ht)).ne') (ENNReal.natCast_ne_top _)
      (by exact_mod_cast (Nat.choose_pos hn).ne') (ENNReal.natCast_ne_top _)]
    exact_mod_cast (Nat.choose_mul h).symm
  · rw [ite_eq_right (not_and_of_not_right _ h), Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
    simp

/-- Any population unit is included in an attainable sample with probability
`n / s.card`. This includes the empty sample. -/
theorem uniformOn_powersetCard_mem [MeasurableSingletonClass (Finset α)]
    {s : Finset α} {a : α} (ha : a ∈ s) {n : ℕ} (hn : n ≤ s.card) :
    uniformOn (s.powersetCard n : Set (Finset α)) {u | a ∈ u} =
      (n : ℝ≥0∞) / s.card := by
  simpa only [singleton_subset_iff, card_singleton, Nat.choose_one_right] using
    (uniformOn_powersetCard_subset_eq_choose_div (t := {a}) (singleton_subset_iff.mpr ha) hn)

open Classical in
/-- Two distinct population units are both included with probability
`n(n-1) / (s.card * (s.card - 1))`. The two subtractions are in `ℕ`. -/
theorem uniformOn_powersetCard_pair [MeasurableSingletonClass (Finset α)]
    {s : Finset α} {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    {n : ℕ} (hn : n ≤ s.card) :
    uniformOn (s.powersetCard n : Set (Finset α)) {u | a ∈ u ∧ b ∈ u} =
      ((n : ℝ≥0∞) * ((n - 1 : ℕ) : ℝ≥0∞)) /
        ((s.card : ℝ≥0∞) * ((s.card - 1 : ℕ) : ℝ≥0∞)) := by
  have hp : ({a, b} : Finset α) ⊆ s := insert_subset ha (singleton_subset_iff.mpr hb)
  have he : uniformOn (s.powersetCard n : Set (Finset α)) {u | a ∈ u ∧ b ∈ u} =
      (n.choose 2 : ℝ≥0∞) / s.card.choose 2 := by
    simpa [hab, insert_subset_iff] using uniformOn_powersetCard_subset_eq_choose_div hp hn
  have hcount (m : ℕ) : (m.choose 2 : ℝ≥0∞) * 2 = (m : ℝ≥0∞) * ((m - 1 : ℕ) : ℝ≥0∞) := by
    have hchoose : m.choose 2 * 2 = m * (m - 1) := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel m.even_mul_pred_self.two_dvd]
    exact_mod_cast hchoose
  rw [he, ← hcount, ← hcount, ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]

end TauCeti.Probability
