/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Counting measure under bijections and on countable or measurable sets

A bijection of countable types with measurable singletons preserves counting measure
(`Equiv.measurePreserving_count`). With measurable singletons, the counting measure restricted to
a countable set is the countable sum of the Dirac masses at its points, so it is s-finite
(`MeasureTheory.Measure.sFinite_count_restrict`).

In a space with measurable singletons, the counting measure on a measurable set `s` gives every set
`t` the number of points of `s` in `t` (`MeasureTheory.Measure.restrict_count_apply`), and so it
does for any `s` when `t` is measurable
(`MeasureTheory.Measure.restrict_count_apply_of_measurableSet`). For a finite
set `s`, a bound on its mass in `t` by its total mass is thus a bound on that number by the number
of points of `s` (`MeasureTheory.Measure.mul_ncard_inter_le_of_mul_restrict_count_le`).

## References

`Equiv.measurePreserving_count` is adapted from grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic PBC), `src/Lib/Adelic/QuotientMeasure/UnfoldingInStages.lean`.
-/

public section

open MeasureTheory Measure

/-- A bijection of countable spaces with measurable singletons preserves counting measure. -/
theorem Equiv.measurePreserving_count {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [MeasurableSingletonClass α] (e : α ≃ β) : MeasurePreserving e count count := by
  refine ⟨measurable_of_countable _,
    (Measure.map_sum (measurable_of_countable _).aemeasurable).trans ?_⟩
  simp only [Measure.map_dirac' (measurable_of_countable e)]
  exact sum_comp_equiv e (fun b ↦ dirac b)

/-- With measurable singletons, the counting measure restricted to a countable set is s-finite. -/
theorem MeasureTheory.Measure.sFinite_count_restrict {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {S : Set α} (hS : S.Countable) : SFinite (count.restrict S) := by
  have : Countable S := hS.to_subtype
  have hS' : S = ⋃ x : S, {(x : α)} := by simp
  have (x : S) : IsFiniteMeasure (count.restrict {(x : α)}) :=
    isFiniteMeasure_restrict.2 (by simp)
  rw [hS', restrict_iUnion (fun x y hxy ↦ Set.disjoint_singleton.2 (Subtype.coe_ne_coe.2 hxy))
    fun _ ↦ MeasurableSet.singleton _]
  infer_instance

/-- With measurable singletons, counting measure gives every set its extended cardinality. -/
theorem MeasureTheory.Measure.count_eq_encard {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) : count s = s.encard := by
  rcases s.finite_or_infinite with h | h
  · exact count_apply h.measurableSet
  · rw [count_apply_infinite h, h.encard_eq, ENat.toENNReal_top]

/-- In a measurable space in which points are measurable, the counting measure on a measurable set
`s` gives each set `t`, measurable or not, the number of points of `s` that lie in `t`, which is
`∞` when there are infinitely many. -/
theorem MeasureTheory.Measure.restrict_count_apply {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {s : Set α} (hs : MeasurableSet s) (t : Set α) :
    count.restrict s t = (s ∩ t).encard := by
  rw [restrict_apply' hs, Set.inter_comm, count_eq_encard]

/-- In a measurable space in which points are measurable, the counting measure on a set `s`,
measurable or not, gives each measurable set `t` the number of points of `s` that lie in `t`, which
is `∞` when there are infinitely many. -/
theorem MeasureTheory.Measure.restrict_count_apply_of_measurableSet {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) {t : Set α} (ht : MeasurableSet t) :
    count.restrict s t = (s ∩ t).encard := by
  rw [restrict_apply ht, Set.inter_comm, count_eq_encard]

/-- In a measurable space in which points are measurable, let `S` be a finite set, `t` a set and
`c` a natural number. If `c` times the mass that the counting measure on `S` gives to `t` is at
most its total mass, then `c` times the number of points of `S` in `t` is at most the number of
points of `S`. -/
theorem MeasureTheory.Measure.mul_ncard_inter_le_of_mul_restrict_count_le {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] {S : Finset α} {t : Set α} {c : ℕ}
    (h : c * count.restrict (S : Set α) t ≤ count.restrict (S : Set α) Set.univ) :
    c * ((S : Set α) ∩ t).ncard ≤ S.card := by
  rw [restrict_count_apply S.measurableSet, ← (S.finite_toSet.inter_of_left t).cast_ncard_eq,
    restrict_apply_univ, count_apply_finset] at h
  exact_mod_cast h
