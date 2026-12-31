/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Topology.Connected.PathConnected
import TauCeti.Topology.Order.IntermediateValue

/-!
# Examples: compact connected spaces with at most two non-cut points

A compact connected T₁ space without non-cut points other than `a` and `b` has the order topology of
a linear order
(`TauCeti.exists_linearOrder_orderTopology_of_forall_isPreconnected_compl_singleton`).

* In a connected linear order with a least and a greatest element, with the order topology, the
  non-cut points are exactly these two elements.
* The T₁ property cannot be dropped from the theorem. On `{0, 1, 2}` let the open sets be the whole
  space and the sets that do not contain `1`. This space is compact and connected, and its non-cut
  points are exactly `0` and `2`. But `{0}` is not closed, so the space is not T₁, and its topology
  is not the order topology of any linear order.
-/

open Set

example {X : Type*} [TopologicalSpace X] [LinearOrder X] [BoundedOrder X] [OrderTopology X]
    [PreconnectedSpace X] (x : X) : IsPreconnected {x}ᶜ ↔ x = ⊥ ∨ x = ⊤ := by
  simp

-- The open sets are the whole space and the sets that do not contain `1`.
example : ∃ _ : TopologicalSpace (Fin 3), CompactSpace (Fin 3) ∧ PreconnectedSpace (Fin 3) ∧
    (∀ x : Fin 3, IsPreconnected {x}ᶜ ↔ x = 0 ∨ x = 2) ∧ ¬ T1Space (Fin 3) ∧
    ∀ L : LinearOrder (Fin 3), ¬ @OrderTopology (Fin 3) _ L.toPreorder := by
  let _ : TopologicalSpace (Fin 3) := nhdsAdjoint 1 ⊤
  -- The point `1` lies in the closure of every other point, so every set that contains it is
  -- path-connected.
  have h1 (y : Fin 3) : y ⤳ 1 := by simp [Specializes, nhds_nhdsAdjoint_same]
  have hs {s : Set (Fin 3)} (hs : 1 ∈ s) : IsPreconnected s :=
    IsPathConnected.isConnected ⟨1, hs, fun _ hy ↦ ((h1 _).joinedIn hy hs).symm⟩ |>.isPreconnected
  have hT1 : ¬ T1Space (Fin 3) := fun _ ↦ absurd (h1 0).eq (by decide)
  refine ⟨_, inferInstance, ⟨hs (mem_univ 1)⟩, fun x ↦ ⟨fun h ↦ ?_, fun h ↦ hs ?_⟩, hT1,
    fun L _ ↦ hT1 (@OrderClosedTopology.to_t2Space _ _ L.toPartialOrder _).t1Space⟩
  · -- The complement of `1` is the union of the disjoint open sets `{0}` and `{2}`.
    by_contra hx
    obtain rfl : x = 1 := by omega
    have h0 : ({1}ᶜ : Set (Fin 3)) ⊆ {0} := h.subset_left_of_subset_union
      (isOpen_singleton_nhdsAdjoint _ (by decide)) (isOpen_singleton_nhdsAdjoint _ (by decide))
      (disjoint_singleton.2 (by decide : (0 : Fin 3) ≠ 2)) (fun y hy ↦ by simp at hy ⊢; omega)
      ⟨0, by simp⟩
    exact absurd (h0 (by simp : (2 : Fin 3) ∈ ({1}ᶜ : Set (Fin 3)))) (by simp)
  · rcases h with rfl | rfl <;> simp
