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
ambient null sets, even when the observations themselves are not ambient measurable
(`TauCeti.eventuallyMeasurableSpace_comap_congr`).

Passing to the sets measurable modulo the filter is a closure operator on sigma algebras
(`Filter.eventuallyMeasurableClosureOperator`), and the closed sigma algebras are those that contain
every set of the filter (`TauCeti.eventuallyMeasurableSpace_eq_self_iff`). It therefore commutes
with the join of two sigma algebras (`MeasurableSpace.eventuallyMeasurableSpace_sup`), so the
comparison above persists when further observations are adjoined. One inclusion is Mathlib's
`ClosureOperator.closure_sup_closure_le`. The other follows from the minimality of the closure,
`ClosureOperator.closure_min`, since the join of two closed sigma algebras is closed.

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

/-- A set is measurable modulo the filter `l` if and only if it is eventually equal along `l` to
a measurable set. -/
theorem TauCeti.eventuallyMeasurableSet_iff {α : Type*} {m : MeasurableSpace α} {l : Filter α}
    [CountableInterFilter l] {s : Set α} :
    EventuallyMeasurableSet m l s ↔ ∃ t, MeasurableSet[m] t ∧ s =ᶠ[l] t :=
  Iff.rfl

namespace Filter

variable {α : Type*} (l : Filter α) [CountableInterFilter l]

/-- The closure operator on sigma algebras that sends `m` to the sigma algebra of sets measurable
modulo `l` with respect to `m`. -/
def eventuallyMeasurableClosureOperator : ClosureOperator (MeasurableSpace α) :=
  .mk₂ (eventuallyMeasurableSpace · l) (fun _ ↦ le_eventuallyMeasurableSpace) fun _ _ h _ hs ↦
    have ⟨t, ht, hst⟩ := TauCeti.eventuallyMeasurableSet_iff.1 hs
    EventuallyMeasurableSet.congr (h t ht) hst

/-- Applying the closure operator gives the sigma algebra of sets measurable modulo `l`. -/
@[simp]
theorem eventuallyMeasurableClosureOperator_apply (m : MeasurableSpace α) :
    l.eventuallyMeasurableClosureOperator m = eventuallyMeasurableSpace m l :=
  (rfl)

/-- A sigma algebra is closed if and only if adjoining the sets measurable modulo `l` does not
change it. By `TauCeti.eventuallyMeasurableSpace_eq_self_iff`, this means that it contains every set
of `l`. -/
@[simp]
theorem isClosed_eventuallyMeasurableClosureOperator_iff {m : MeasurableSpace α} :
    l.eventuallyMeasurableClosureOperator.IsClosed m ↔ eventuallyMeasurableSpace m l = m := by
  rw [ClosureOperator.isClosed_iff_closure_le, eventuallyMeasurableClosureOperator_apply]
  exact ⟨fun h ↦ h.antisymm le_eventuallyMeasurableSpace, fun h ↦ h.le⟩

end Filter

namespace TauCeti

/-- Every set measurable modulo `l` is already measurable if and only if every set of `l` is
measurable. -/
@[simp]
theorem eventuallyMeasurableSpace_eq_self_iff {α : Type*} {m : MeasurableSpace α} {l : Filter α}
    [CountableInterFilter l] :
    eventuallyMeasurableSpace m l = m ↔ ∀ s ∈ l, MeasurableSet[m] s := by
  refine ⟨fun h s hs ↦ h.le s (eventuallyMeasurableSet_of_mem_filter hs),
    fun h ↦ le_antisymm (fun s hs ↦ ?_) le_eventuallyMeasurableSpace⟩
  obtain ⟨t, ht, hst⟩ := eventuallyMeasurableSet_iff.1 hs
  -- The set on which `s` and `t` agree belongs to `l`, so it is measurable.
  have hE : MeasurableSet[m] {x | x ∈ s ↔ x ∈ t} := h _ (Filter.eventually_iff.1 hst.mem_iff)
  have hs_eq : s = t ∩ {x | x ∈ s ↔ x ∈ t} ∪ tᶜ ∩ {x | x ∈ s ↔ x ∈ t}ᶜ := by
    ext x
    by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> simp [hxs, hxt]
  rw [hs_eq]
  exact (ht.inter hE).union (ht.compl.inter hE.compl)

/-- Passing to the sets measurable modulo `l` twice is the same as passing to them once. -/
@[simp]
theorem _root_.MeasurableSpace.eventuallyMeasurableSpace_idem {α : Type*} (m : MeasurableSpace α)
    (l : Filter α) [CountableInterFilter l] :
    eventuallyMeasurableSpace (eventuallyMeasurableSpace m l) l =
      eventuallyMeasurableSpace m l := by
  simpa only [Filter.eventuallyMeasurableClosureOperator_apply] using
    l.eventuallyMeasurableClosureOperator.idempotent m

/-- Eventually equal maps generate the same sigma algebra modulo the given filter. -/
theorem eventuallyMeasurableSpace_comap_congr {α β : Type*} [MeasurableSpace β]
    (X Y : α → β) {l : Filter α} [CountableInterFilter l] (hXY : X =ᶠ[l] Y) :
    eventuallyMeasurableSpace (MeasurableSpace.comap X inferInstance) l =
      eventuallyMeasurableSpace (MeasurableSpace.comap Y inferInstance) l := by
  -- An eventually measurable set has a measurable representative; comap representatives
  -- are preimages, and eventual equality of maps gives eventual equality of these preimages.
  apply le_antisymm <;> intro s hs <;> obtain ⟨t, ht, hst⟩ := eventuallyMeasurableSet_iff.1 hs
  · obtain ⟨u, hu, rfl⟩ := measurableSet_comap.mp ht
    exact ⟨Y ⁻¹' u, measurableSet_comap.mpr ⟨u, hu, rfl⟩, hst.trans (hXY.preimage u)⟩
  · obtain ⟨u, hu, rfl⟩ := measurableSet_comap.mp ht
    exact ⟨X ⁻¹' u, measurableSet_comap.mpr ⟨u, hu, rfl⟩, hst.trans (hXY.symm.preimage u)⟩

/-- The sets measurable modulo `l` with respect to the join of two sigma algebras form the join of
the sigma algebras of sets measurable modulo `l` with respect to each of them. -/
theorem _root_.MeasurableSpace.eventuallyMeasurableSpace_sup {α : Type*}
    (m₁ m₂ : MeasurableSpace α) (l : Filter α) [CountableInterFilter l] :
    eventuallyMeasurableSpace (m₁ ⊔ m₂) l =
      eventuallyMeasurableSpace m₁ l ⊔ eventuallyMeasurableSpace m₂ l := by
  have hclosed : l.eventuallyMeasurableClosureOperator.IsClosed
      (eventuallyMeasurableSpace m₁ l ⊔ eventuallyMeasurableSpace m₂ l) := by
    rw [Filter.isClosed_eventuallyMeasurableClosureOperator_iff,
      eventuallyMeasurableSpace_eq_self_iff]
    exact fun s hs ↦ (le_sup_left : eventuallyMeasurableSpace m₁ l ≤ _) s
      (eventuallyMeasurableSet_of_mem_filter hs)
  apply le_antisymm
  · simpa only [Filter.eventuallyMeasurableClosureOperator_apply] using
      ClosureOperator.closure_min (x := m₁ ⊔ m₂)
        (sup_le_sup le_eventuallyMeasurableSpace le_eventuallyMeasurableSpace) hclosed
  · simpa only [Filter.eventuallyMeasurableClosureOperator_apply] using
      l.eventuallyMeasurableClosureOperator.closure_sup_closure_le m₁ m₂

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
