/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Counting measure under bijections and on finite sets

A bijection of countable types with measurable singletons preserves counting measure
(`Equiv.measurePreserving_count`).

In a space with measurable singletons, the counting measure on a finite set `s` gives every set `t`
the number of points of `s` in `t` (`MeasureTheory.Measure.restrict_count_apply_of_finite`), so a
bound on its mass in `t` by its total mass is a bound on that number by the number of points of `s`
(`MeasureTheory.Measure.mul_ncard_inter_le_of_mul_restrict_count_le`).

## References

The statement on bijections is adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache
2.0, Copyright 2026 Anthropic PBC), `src/Lib/Adelic/QuotientMeasure/UnfoldingInStages.lean`.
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

/-- In a measurable space in which points are measurable, the counting measure on a finite set
`s` gives each set `t`, measurable or not, the number of points of `s` that lie in `t`. -/
theorem MeasureTheory.Measure.restrict_count_apply_of_finite {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {s : Set α} (hs : s.Finite) (t : Set α) :
    count.restrict s t = (s ∩ t).ncard := by
  have hfin : (s ∩ t).Finite := hs.inter_of_left t
  rw [restrict_apply' hs.measurableSet, Set.inter_comm, count_apply hfin.measurableSet,
    ← hfin.cast_ncard_eq, ENat.toENNReal_coe]

/-- In a measurable space in which points are measurable, let `S` be a finite set, `t` a set and
`c` a natural number. If `c` times the mass that the counting measure on `S` gives to `t` is at
most its total mass, then `c` times the number of points of `S` in `t` is at most the number of
points of `S`. -/
theorem MeasureTheory.Measure.mul_ncard_inter_le_of_mul_restrict_count_le {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] {S : Finset α} {t : Set α} {c : ℕ}
    (h : c * count.restrict (S : Set α) t ≤ count.restrict (S : Set α) Set.univ) :
    c * ((S : Set α) ∩ t).ncard ≤ S.card := by
  rw [restrict_count_apply_of_finite S.finite_toSet, restrict_apply_univ, count_apply_finset] at h
  exact_mod_cast h
