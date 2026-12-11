/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.IntegerSpan
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Probability.Process.HittingTime
public import TauCeti.Probability.RandomWalk.FirstPassage

/-!
# Examples of integer laws of maximal span `d`

* The Rademacher-type law `Ber(1, -1, p)` on `{-1, 1}` with `0 < p < 1` has maximal span `2`, on
  the coset `1 + 2ℤ` and on the same coset written `-1 + 2ℤ`. It has no maximal span `1`, for any
  offset.
* The uniform law on `{0, 2, 3}` has maximal span `1` on `ℤ`.
* The law of the first time at which the simple random walk reaches `1` has maximal span `2` on
  `1 + 2ℤ`: this time is finite and odd almost surely, and it takes the values `1` and `3` with
  probabilities `1 / 2` and `1 / 8`.
-/

open MeasureTheory Measure ProbabilityTheory TauCeti.Probability unitInterval

namespace TauCeti.Examples.IntegerSpan

variable {p : I}

/-- For `0 < p < 1`, the law `Ber(1, -1, p)` has maximal span `2` on `1 + 2ℤ` and on `-1 + 2ℤ`,
and no maximal span `1`. -/
example (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (c : ℤ) :
    (Ber((1 : ℤ), -1, p)).HasMaximalSpan 1 2 ∧ (Ber((1 : ℤ), -1, p)).HasMaximalSpan (-1) 2 ∧
      ¬ (Ber((1 : ℤ), -1, p)).HasMaximalSpan c 1 := by
  have h : (Ber((1 : ℤ), -1, p)).HasMaximalSpan 1 2 :=
    hasMaximalSpan_of_measure_singleton_ne_zero_of_measure_singleton_add_ne_zero (k := -1)
      two_pos (bernoulliMeasure_apply_of_notMem_of_notMem p MeasurableSet.of_discrete
        (by norm_num) (by norm_num))
      (bernoulliMeasure_singleton_right_ne_zero hp₁)
      (by
        rw [show (-1 : ℤ) + ((2 : ℕ) : ℤ) = 1 by norm_num]
        exact bernoulliMeasure_singleton_left_ne_zero hp₀)
  exact ⟨h, h.hasMaximalSpan_iff_eq_and_dvd_sub.2 ⟨rfl, by norm_num⟩,
    fun h₁ ↦ absurd (h.span_eq h₁) (by norm_num)⟩

/-- The uniform law on `{0, 2, 3}` has maximal span `1` on `ℤ`. -/
example : (uniformOn ({0, 2, 3} : Set ℤ)).HasMaximalSpan 0 1 :=
  hasMaximalSpan_one_iff.2 <|
    hasMaximalSpanOne_of_measure_singleton_ne_zero_of_measure_singleton_add_one_ne_zero (k := 2)
      (by simp [uniformOn_eq_zero_iff (Set.toFinite _)])
      (by norm_num [uniformOn_eq_zero_iff (Set.toFinite _)])

/-- The law of the first time at which the simple random walk reaches `1` has maximal span `2`
on `1 + 2ℤ`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}
    (h : IsSimpleRandomWalk P ξ) :
    (P.map fun ω ↦ (((hittingAfter (partialSum ξ) {1} 0 ω).untopD 0 : ℕ) : ℤ)).HasMaximalSpan
      1 2 := by
  have hτ : AEMeasurable (fun ω ↦ (((hittingAfter (partialSum ξ) {1} 0 ω).untopD 0 : ℕ) : ℤ)) P :=
    (Measurable.of_discrete (f := fun x : WithTop ℕ ↦ ((x.untopD 0 : ℕ) : ℤ))).comp_aemeasurable
      (aemeasurable_hittingAfter_of_isClosed (X := partialSum ξ)
        (fun t ↦ aestronglyMeasurable_partialSum fun i _ ↦
          (h.hasLaw i).aemeasurable.aestronglyMeasurable)
        (ae_of_all _ fun _ ↦ continuous_of_discreteTopology) isClosed_singleton 0)
  have hpt (k : ℕ) (hk : k ≠ 0) :
      (P.map fun ω ↦ (((hittingAfter (partialSum ξ) {1} 0 ω).untopD 0 : ℕ) : ℤ)) {(k : ℤ)} =
        P {ω | hittingAfter (partialSum ξ) {1} 0 ω = k} := by
    rw [Measure.map_apply_of_aemeasurable hτ (measurableSet_singleton _)]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    cases hittingAfter (partialSum ξ) {1} 0 ω with
    | top => simpa [eq_comm] using hk
    | coe n =>
      rw [WithTop.untopD_coe]
      simp
  refine hasMaximalSpan_of_measure_singleton_ne_zero_of_measure_singleton_add_ne_zero (k := 1)
    two_pos ?_ ?_ ?_
  · rw [Measure.map_apply_of_aemeasurable hτ MeasurableSet.of_discrete]
    refine measure_mono_null (t := {ω | hittingAfter (partialSum ξ) {1} 0 ω = ⊤} ∪
      ⋃ n : ℕ, ⋃ (_ : Even n), {ω | hittingAfter (partialSum ξ) {1} 0 ω = n}) ?_
      (measure_union_null ?_ (measure_iUnion_null fun n ↦ measure_iUnion_null fun hn ↦
        h.measure_hittingAfter_eq_of_even hn))
    · intro ω hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion] at hω ⊢
      by_cases htop : hittingAfter (partialSum ξ) {1} 0 ω = ⊤
      · exact Or.inl htop
      · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 htop
        rw [← hn, WithTop.untopD_coe] at hω
        push_cast at hω
        exact Or.inr ⟨n, Nat.even_iff.2 (by omega), hn.symm⟩
    · simpa using ae_iff.1 h.ae_hittingAfter_ne_top
  · have h1 := hpt 1 one_ne_zero
    simp only [Nat.cast_one] at h1
    rw [h1, h.measure_hittingAfter_eq_one]
    simp
  · have h3 := hpt 3 (by norm_num)
    simp only [Nat.cast_ofNat] at h3
    rw [show (1 : ℤ) + ((2 : ℕ) : ℤ) = 3 by norm_num, h3, h.measure_hittingAfter_eq_three]
    simp

end TauCeti.Examples.IntegerSpan
