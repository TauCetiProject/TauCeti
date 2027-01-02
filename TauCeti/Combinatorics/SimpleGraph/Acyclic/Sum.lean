/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Sum
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide

/-!
# Disjoint sums of forests and trees

A disjoint sum of graphs is acyclic exactly when both summands are, and joining two trees by one
edge gives a tree. Conversely, cutting any edge of a tree leaves two trees, from which the tree is
recovered by joining them along that edge. Together with
`SimpleGraph.Iso.exists_iso_left_of_sumSupEdge`, which says the two pieces are determined up to
isomorphism by the tree and the oriented edge, this is how a tree with a distinguished edge is split
into a pair of rooted trees.

## Main results

* `SimpleGraph.isAcyclic_sum_iff`: `G ⊕g H` is acyclic exactly when `G` and `H` are.
* `SimpleGraph.IsTree.sum_sup_edge`: two trees joined by an edge form a tree.
* `SimpleGraph.IsTree.exists_iso_sumSupEdge`: a tree is obtained by joining the two trees left
  after cutting one of its edges.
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

/-- **Cutting an edge of a tree** leaves two trees, the vertices on the side of `u` and those on the
side of `v`, and the tree is obtained by joining them by the edge between `u` and `v`. -/
theorem IsTree.exists_iso_sumSupEdge (hG : G.IsTree) {u v : V} (h : G.Adj u v) :
    ∃ (S : Set V) (hu : u ∈ S) (hv : v ∉ S), (G.induce S).IsTree ∧ (G.induce Sᶜ).IsTree ∧
      ∃ φ : (G.induce S ⊕g G.induce Sᶜ) ⊔ edge (Sum.inl ⟨u, hu⟩) (Sum.inr ⟨v, hv⟩) ≃g G,
        φ (Sum.inl ⟨u, hu⟩) = u ∧ φ (Sum.inr ⟨v, hv⟩) = v := by
  classical
  set G' := G.deleteEdges {s(u, v)}
  set S := (G'.connectedComponentMk u).supp
  have hu : u ∈ S := ConnectedComponent.mem_supp_connectedComponentMk_iff.2 .rfl
  -- The edge is a bridge, so `v` is on the other side.
  have hbridge : ¬G'.Reachable u v :=
    isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hG.isAcyclic h)
  have hv : v ∉ S := fun hv ↦ hbridge (ConnectedComponent.mem_supp_connectedComponentMk_iff.1 hv)
  -- Every vertex is on the side of `u` or on the side of `v`.
  have hSc : Sᶜ = (G'.connectedComponentMk v).supp := by
    ext w
    rw [Set.mem_compl_iff, ConnectedComponent.mem_supp_connectedComponentMk_iff,
      ConnectedComponent.mem_supp_connectedComponentMk_iff]
    exact ⟨((hG.connected.preconnected u w).reachable_deleteEdges_or_reachable_deleteEdges
      (v := v)).resolve_left, fun hw hu ↦ hbridge (hu.trans hw.symm)⟩
  have htree (c : V) : (G.induce (G'.connectedComponentMk c).supp).IsTree := by
    have hle : G'.induce (G'.connectedComponentMk c).supp ≤
        G.induce (G'.connectedComponentMk c).supp :=
      fun _ _ hab ↦ deleteEdges_le (G := G) {s(u, v)} hab
    exact ⟨(G'.connectedComponentMk c).connected_toSimpleGraph.mono hle, hG.isAcyclic.induce _⟩
  -- An edge from the side of `u` to the side of `v` is the edge between `u` and `v`.
  have hcross {a b : V} (ha : a ∈ S) (hb : b ∉ S) (hab : G.Adj a b) : a = u ∧ b = v := by
    by_cases he : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.1 he with hab' | ⟨rfl, -⟩
      · exact hab'
      · exact (hv ha).elim
    · exact (hb (ConnectedComponent.mem_supp_connectedComponentMk_iff.2
        ((ConnectedComponent.mem_supp_connectedComponentMk_iff.1 ha).trans
          ((deleteEdges_adj ..).2 ⟨hab, he⟩).reachable))).elim
  refine ⟨S, hu, hv, htree u, hSc ▸ htree v, ⟨Equiv.Set.sumCompl S, fun {a b} ↦ ?_⟩, rfl, rfl⟩
  rcases a with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases b with ⟨b, hb⟩ | ⟨b, hb⟩
  · simp [edge_adj]
  · suffices G.Adj a b ↔ a = u ∧ b = v by simpa [edge_adj]
    exact ⟨hcross ha hb, fun ⟨hau, hbv⟩ ↦ hau ▸ hbv ▸ h⟩
  · suffices G.Adj a b ↔ a = v ∧ b = u by simpa [edge_adj]
    exact ⟨fun hab ↦ (hcross hb ha hab.symm).symm, fun ⟨hav, hbu⟩ ↦ hav ▸ hbu ▸ h.symm⟩
  · simp [edge_adj]

end SimpleGraph
