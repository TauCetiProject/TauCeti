/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable

/-!
# Generated sigma algebras modulo a filter

Eventually equal maps generate the same sigma algebra modulo a countably complete filter.
For an almost-everywhere filter, this compares observation sigma algebras after adjoining
ambient null sets, even when the observations themselves are not ambient measurable.

This file also records the defining property of an `EventuallyMeasurableSet`
(`TauCeti.eventuallyMeasurableSet_iff`) and its closure under countable unions
(`EventuallyMeasurableSet.iUnion`), so that callers need not unfold the definition to the
underlying `eventuallyMeasurableSpace`.

Two sigma algebras agree modulo `l`, each set of one being eventually equal to a set of the
other, exactly when they determine the same sets up to eventual equality
(`TauCeti.forall_exists_eventuallyEq_iff`).
-/

public section

open MeasureTheory MeasurableSpace

namespace TauCeti

/-- A set is measurable modulo the filter `l` if and only if it is eventually equal along `l` to
a measurable set. -/
theorem eventuallyMeasurableSet_iff {α : Type*} {m : MeasurableSpace α} {l : Filter α}
    [CountableInterFilter l] {s : Set α} :
    EventuallyMeasurableSet m l s ↔ ∃ t, MeasurableSet[m] t ∧ s =ᶠ[l] t :=
  Iff.rfl

/-- Eventually equal maps generate the same sigma algebra modulo the given filter. -/
theorem eventuallyMeasurableSpace_comap_congr {α β : Type*} [MeasurableSpace β]
    (X Y : α → β) {l : Filter α} [CountableInterFilter l] (hXY : X =ᶠ[l] Y) :
    eventuallyMeasurableSpace (MeasurableSpace.comap X inferInstance) l =
      eventuallyMeasurableSpace (MeasurableSpace.comap Y inferInstance) l := by
  -- An eventually measurable set has a measurable representative; comap representatives
  -- are preimages, and eventual equality of maps gives eventual equality of these preimages.
  apply le_antisymm <;> rintro s ⟨t, ht, hst⟩
  · obtain ⟨u, hu, rfl⟩ := measurableSet_comap.mp ht
    exact ⟨Y ⁻¹' u, measurableSet_comap.mpr ⟨u, hu, rfl⟩, hst.trans (hXY.preimage u)⟩
  · obtain ⟨u, hu, rfl⟩ := measurableSet_comap.mp ht
    exact ⟨X ⁻¹' u, measurableSet_comap.mpr ⟨u, hu, rfl⟩, hst.trans (hXY.symm.preimage u)⟩

/-- Two sigma algebras agree modulo the filter `l`, in the sense that each set of one is
eventually equal along `l` to a set of the other, exactly when a set is eventually equal to a
set of the first one if and only if it is eventually equal to a set of the second one. -/
theorem forall_exists_eventuallyEq_iff {α : Type*} {m₁ m₂ : MeasurableSpace α}
    {l : Filter α} :
    ((∀ s, MeasurableSet[m₁] s → ∃ t, MeasurableSet[m₂] t ∧ s =ᶠ[l] t) ∧
      ∀ s, MeasurableSet[m₂] s → ∃ t, MeasurableSet[m₁] t ∧ s =ᶠ[l] t) ↔
      ∀ s, (∃ t, MeasurableSet[m₁] t ∧ t =ᶠ[l] s) ↔ ∃ t, MeasurableSet[m₂] t ∧ t =ᶠ[l] s := by
  constructor
  · rintro ⟨h₁, h₂⟩ s
    constructor <;> rintro ⟨A, hA, hAs⟩
    · obtain ⟨t, ht, hAt⟩ := h₁ A hA
      exact ⟨t, ht, hAt.symm.trans hAs⟩
    · obtain ⟨t, ht, hAt⟩ := h₂ A hA
      exact ⟨t, ht, hAt.symm.trans hAs⟩
  · intro h
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · obtain ⟨t, ht, hts⟩ := (h s).1 ⟨s, hs, .rfl⟩
      exact ⟨t, ht, hts.symm⟩
    · obtain ⟨t, ht, hts⟩ := (h s).2 ⟨s, hs, .rfl⟩
      exact ⟨t, ht, hts.symm⟩

end TauCeti

/-- A countable union of sets that are measurable modulo the filter `l` is measurable modulo
`l`. -/
theorem EventuallyMeasurableSet.iUnion {α ι : Type*} [Countable ι] {m : MeasurableSpace α}
    {l : Filter α} [CountableInterFilter l] {s : ι → Set α}
    (hs : ∀ i, EventuallyMeasurableSet m l (s i)) : EventuallyMeasurableSet m l (⋃ i, s i) :=
  MeasurableSet.iUnion (m := eventuallyMeasurableSpace m l) hs
