/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Order.Disjointed

/-!
# Disjoint measurable covers subordinate to neighbourhoods

If every point `x` of a nonempty Lindelöf set `S` (for instance any set in a hereditarily
Lindelöf space) has a measurable neighbourhood `N x`, then countably many of the `N x` already
cover `S`, and making them disjoint gives a countable cover of `S` by pairwise disjoint
measurable sets, each contained in one of the chosen neighbourhoods
(`TauCeti.exists_disjoint_measurableSet_cover_of_mem_nhds`). This is the usual way to pass from
a statement proved near every point of a set to the whole set, when the statement is additive
over disjoint measurable pieces.
-/

public section

open Function Set
open scoped Topology

namespace TauCeti

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]

/-- A disjoint measurable refinement needs only relative neighbourhoods in the set
being covered. The set itself need not be measurable. -/
theorem exists_disjoint_measurableSet_cover_of_mem_nhdsWithin {S : Set α} (hS : S.Nonempty)
    (hSL : IsLindelof S) (N : α → Set α) (hN : ∀ x ∈ S, N x ∈ 𝓝[S] x)
    (hNm : ∀ x ∈ S, MeasurableSet (N x)) :
    ∃ D : ℕ → Set α, (∀ n, MeasurableSet (D n)) ∧ Pairwise (Disjoint on D) ∧
      S ⊆ ⋃ n, D n ∧ ∀ n, ∃ x ∈ S, D n ⊆ N x := by
  have : Nonempty S := hS.to_subtype
  have hrel (x : S) : ∃ U ∈ 𝓝 (x : α), U ∩ S ⊆ N x :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hN x x.property)
  choose U hU hsub using hrel
  obtain ⟨f, hf⟩ := hSL.indexed_countable_subcover
    (fun x : S ↦ interior (U x)) (fun _ ↦ isOpen_interior)
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hU ⟨x, hx⟩)⟩
  refine ⟨disjointed fun n ↦ N (f n), MeasurableSet.disjointed fun n ↦ hNm _ (f n).property,
    disjoint_disjointed _, ?_, fun n ↦ ⟨f n, (f n).property, disjointed_subset _ n⟩⟩
  rw [iUnion_disjointed]
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hf hx)
  exact mem_iUnion.mpr ⟨n, hsub (f n) ⟨interior_subset hn, hx⟩⟩

/-- If every point of a nonempty Lindelöf set `S` has a measurable neighbourhood `N x`, then `S`
is covered by countably many pairwise disjoint measurable sets, each contained in one of these
neighbourhoods. In a hereditarily Lindelöf space every set is Lindelöf
(`HereditarilyLindelofSpace.isLindelof`). -/
theorem exists_disjoint_measurableSet_cover_of_mem_nhds {S : Set α} (hS : S.Nonempty)
    (hSL : IsLindelof S) (N : α → Set α) (hN : ∀ x ∈ S, N x ∈ 𝓝 x)
    (hNm : ∀ x ∈ S, MeasurableSet (N x)) :
    ∃ D : ℕ → Set α, (∀ n, MeasurableSet (D n)) ∧ Pairwise (Disjoint on D) ∧
      S ⊆ ⋃ n, D n ∧ ∀ n, ∃ x ∈ S, D n ⊆ N x :=
  exists_disjoint_measurableSet_cover_of_mem_nhdsWithin hS hSL N
    (fun x hx ↦ mem_nhdsWithin_of_mem_nhds (hN x hx)) hNm

end TauCeti
