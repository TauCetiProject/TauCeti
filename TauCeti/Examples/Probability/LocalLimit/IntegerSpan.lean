/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.IntegerSpan
public import TauCeti.Probability.RandomWalk.FirstPassage

/-!
# The first passage of the simple random walk has maximal span `2`

The law of the first time at which the simple random walk reaches `1` has maximal span `2` on
`1 + 2ℤ`: this time is finite and odd almost surely, and it takes the values `1` and `3` with
probabilities `1 / 2` and `1 / 8`.
-/

open MeasureTheory Measure TauCeti.Probability

namespace TauCeti.Examples.IntegerSpan

/-- The law of the first time at which the simple random walk reaches `1` has maximal span `2`
on `1 + 2ℤ`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}
    (h : IsSimpleRandomWalk P ξ) :
    (P.map fun ω ↦
      (((Function.hittingAfter (partialSum ξ · ω) {1} 0).untopD 0 : ℕ) : ℤ)).HasMaximalSpan
        1 2 := by
  have hτ : AEMeasurable
      (fun ω ↦ (((Function.hittingAfter (partialSum ξ · ω) {1} 0).untopD 0 : ℕ) : ℤ)) P :=
    (Measurable.of_discrete (f := fun x : WithTop ℕ ↦ ((x.untopD 0 : ℕ) : ℤ))).comp_aemeasurable
      (h.aemeasurable_hittingAfter {1} 0)
  have hpt (k : ℕ) (hk : k ≠ 0) :
      (P.map fun ω ↦ (((Function.hittingAfter (partialSum ξ · ω) {1} 0).untopD 0 : ℕ) : ℤ))
        {(k : ℤ)} =
        P {ω | Function.hittingAfter (partialSum ξ · ω) {1} 0 = k} := by
    rw [Measure.map_apply_of_aemeasurable hτ (measurableSet_singleton _)]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    cases Function.hittingAfter (partialSum ξ · ω) {1} 0 with
    | top => simpa [eq_comm] using hk
    | coe n =>
      rw [WithTop.untopD_coe]
      simp
  refine hasMaximalSpan_of_measure_singleton_ne_zero_of_measure_singleton_add_ne_zero (k := 1)
    two_pos ?_ ?_ ?_
  · rw [Measure.map_apply_of_aemeasurable hτ MeasurableSet.of_discrete]
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 h.ae_exists_odd_hittingAfter_eq)
    rintro ⟨n, ⟨r, rfl⟩, hτ⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hτ, Nat.cast_withTop,
      WithTop.untopD_coe] at hω
    exact hω ⟨r, by push_cast; ring⟩
  · have h1 := hpt 1 one_ne_zero
    simp only [Nat.cast_one] at h1
    rw [h1, h.measure_hittingAfter_eq_one_eq_inv_two]
    simp
  · have h3 := hpt 3 (by norm_num)
    simp only [Nat.cast_ofNat] at h3
    simpa only [Nat.cast_ofNat, Int.reduceAdd, h3, h.measure_hittingAfter_eq_three_eq_inv_eight]
      using ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top 8)

end TauCeti.Examples.IntegerSpan
