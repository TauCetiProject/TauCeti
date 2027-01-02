/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Sum
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.EdgeSum

/-!
# Disjoint sums of forests and trees

A disjoint sum of graphs is acyclic exactly when both summands are, and joining two trees by one
edge gives a tree. Conversely, every edge of a tree cuts it into two trees that it joins.

## Main results

* `SimpleGraph.isAcyclic_sum_iff`: `G ⊕g H` is acyclic exactly when `G` and `H` are.
* `SimpleGraph.IsTree.sum_sup_edge`: two trees joined by an edge form a tree.
* `SimpleGraph.IsTree.exists_iso_sum_sup_edge`: a tree is obtained by joining the two trees into
  which one of its edges cuts it.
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
  · exact (Embedding.sumInl (G := G) (H := H)).isoInduceRange.isAcyclic_iff.1 hG
  · rw [Set.compl_range_inl]
    exact (Embedding.sumInr (G := G) (H := H)).isoInduceRange.isAcyclic_iff.1 hH

/-- **Joining two trees by an edge gives a tree.** -/
theorem IsTree.sum_sup_edge {v : V} {w : W} (hG : G.IsTree) (hH : H.IsTree) :
    ((G ⊕g H) ⊔ edge (.inl v) (.inr w)).IsTree :=
  ⟨hG.connected.sum_sup_edge hH.connected,
    (isAcyclic_sum_iff.2 ⟨hG.isAcyclic, hH.isAcyclic⟩).sup_edge_of_not_reachable
      (not_reachable_sum_inl_inr v w)⟩

/-- **Cutting a tree at an edge.** Let `ab` be an edge of a tree `G`. Then the vertices split into a
set `S` containing `a` and its complement, containing `b`, such that both induce trees and `G` is
obtained from these by joining them by the edge `ab`. -/
theorem IsTree.exists_iso_sum_sup_edge {a b : V} (hG : G.IsTree) (hab : G.Adj a b) :
    ∃ (S : Set V) (ha : a ∈ S) (hb : b ∈ Sᶜ), (G.induce S).IsTree ∧ (G.induce Sᶜ).IsTree ∧
      ∃ φ : (G.induce S ⊕g G.induce Sᶜ) ⊔ edge (.inl ⟨a, ha⟩) (.inr ⟨b, hb⟩) ≃g G,
        ∀ x, φ x = x.elim Subtype.val Subtype.val := by
  obtain ⟨S, ha, hb, hS, hS', φ, hφ⟩ := (isAcyclic_iff_forall_adj_isBridge.1 hG.isAcyclic
    hab).exists_iso_sum_sup_edge hG.connected.preconnected
  exact ⟨S, ha, hb, ⟨hS, hG.isAcyclic.induce S⟩, ⟨hS', hG.isAcyclic.induce Sᶜ⟩, φ, hφ⟩

end SimpleGraph
