/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Sum
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# Disjoint sums of forests and trees

A disjoint sum of graphs is acyclic exactly when both summands are, and joining two trees by one
edge gives a tree.

## Main results

* `SimpleGraph.isAcyclic_sum_iff`: `G ⊕g H` is acyclic exactly when `G` and `H` are.
* `SimpleGraph.IsTree.sum_sup_edge`: two trees joined by an edge form a tree.
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A disjoint sum of graphs is acyclic exactly when both summands are. -/
@[simp]
theorem isAcyclic_sum_iff : (G ⊕g H).IsAcyclic ↔ G.IsAcyclic ∧ H.IsAcyclic := by
  refine ⟨fun h ↦ ⟨h.embedding .sumInl, h.embedding .sumInr⟩, fun ⟨hG, hH⟩ ↦ ?_⟩
  -- No edge leaves the left summand, and each side induces a copy of its summand.
  refine (isAcyclic_iff_induce_and_induce_compl (s := Set.range Sum.inl) ?_).2 ⟨?_, ?_⟩
  · rintro _ ⟨v, rfl⟩ (w | w) hw <;> simp_all
  · rw [← Set.image_univ]
    exact ((Embedding.isoInduceImage (Embedding.sumInl (G := G) (H := H)) _).isAcyclic_iff).1
      (hG.induce _)
  · rw [Set.compl_range_inl, ← Set.image_univ]
    exact ((Embedding.isoInduceImage (Embedding.sumInr (G := G) (H := H)) _).isAcyclic_iff).1
      (hH.induce _)

/-- **Joining two trees by an edge gives a tree.** -/
theorem IsTree.sum_sup_edge {v : V} {w : W} (hG : G.IsTree) (hH : H.IsTree) :
    ((G ⊕g H) ⊔ edge (.inl v) (.inr w)).IsTree :=
  ⟨hG.connected.sum_sup_edge hH.connected,
    (isAcyclic_sum_iff.2 ⟨hG.isAcyclic, hH.isAcyclic⟩).sup_edge_of_not_reachable
      (not_reachable_sum_inl_inr v w)⟩

end SimpleGraph
