/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Sum
import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide
import TauCeti.Combinatorics.SimpleGraph.DeleteEdges
import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Joining two graphs by an edge

For graphs `G` and `H` with vertices `v` and `w`, the graph `(G ⊕g H) ⊔ edge (.inl v) (.inr w)` is
the disjoint sum of `G` and `H` with an edge added between `v` and `w`. If `G` and `H` are
connected, that edge is a bridge, and `G` and `H` are the two sides that remain when it is deleted.
This file makes that precise in both directions: every connected graph with a bridge arises in this
way, and the joined graph together with the oriented edge determines `G` with `v` and `H` with `w`
up to isomorphism.

## Main results

* `SimpleGraph.exists_iso_sum_sup_edge_iff`: two joined graphs are isomorphic, compatibly with the
  oriented joining edges, exactly when the summands with their distinguished vertices are.
* `SimpleGraph.IsBridge.exists_iso_sum_sup_edge`: a connected graph with a bridge is obtained by
  joining the two sides of the bridge.
-/

public section

namespace SimpleGraph

variable {V V' W W' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} {H : SimpleGraph W}
  {H' : SimpleGraph W'} {v : V} {v' : V'} {w : W} {w' : W'}

/-- The edge added between the two summands of a disjoint sum joins its endpoints. -/
theorem sum_sup_edge_adj_inl_inr (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (w : W) :
    ((G ⊕g H) ⊔ edge (.inl v) (.inr w)).Adj (.inl v) (.inr w) := by
  simp [edge_adj]

/-- Deleting the edge that joins the two summands of `(G ⊕g H) ⊔ edge (.inl v) (.inr w)` leaves the
disjoint sum. -/
theorem deleteEdges_sum_sup_edge (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (w : W) :
    ((G ⊕g H) ⊔ edge (.inl v) (.inr w)).deleteEdges {s(.inl v, .inr w)} = G ⊕g H := by
  rw [deleteEdges_sup, deleteEdges_edge (Set.mem_singleton _), sup_bot_eq, deleteEdges_eq_self]
  simp

/-- **Isomorphisms of joined graphs.** Let `G` and `G'` be preconnected graphs. Join `G` to `H` by
an edge from `v` to `w`, and `G'` to `H'` by an edge from `v'` to `w'`. The joined graphs are
isomorphic by a map taking `v` to `v'` and `w` to `w'` if and only if there are isomorphisms from
`G` to `G'` taking `v` to `v'` and from `H` to `H'` taking `w` to `w'`. -/
theorem exists_iso_sum_sup_edge_iff (hG : G.Preconnected) (hG' : G'.Preconnected) :
    (∃ φ : (G ⊕g H) ⊔ edge (.inl v) (.inr w) ≃g (G' ⊕g H') ⊔ edge (.inl v') (.inr w'),
      φ (.inl v) = .inl v' ∧ φ (.inr w) = .inr w') ↔
      (∃ α : G ≃g G', α v = v') ∧ ∃ β : H ≃g H', β w = w' := by
  constructor
  · rintro ⟨φ, hv, hw⟩
    -- the isomorphism restricts to the graphs with the joining edge deleted
    have h : ∃ ψ : _ ≃g _, ∀ x, ψ x = φ x :=
      ⟨φ.deleteEdges {s(.inl v, .inr w)}, φ.deleteEdges_apply _⟩
    rw [Set.image_singleton, Sym2.map_mk, hv, hw, deleteEdges_sum_sup_edge,
      deleteEdges_sum_sup_edge] at h
    obtain ⟨ψ, hψ⟩ := h
    obtain ⟨α, β, rfl⟩ := ψ.exists_eq_sumCongr fun x ↦ by
      rw [Bool.eq_iff_iff, ← hG'.reachable_sum_inl_iff (H := H') (v := v'), ← hv, ← hψ,
        ψ.reachable_iff, hG.reachable_sum_inl_iff]
    exact ⟨⟨α, by simpa [hv] using hψ (.inl v)⟩, β, by simpa [hw] using hψ (.inr w)⟩
  · rintro ⟨⟨α, rfl⟩, β, rfl⟩
    -- `α.sumCongr β` acts on each summand by definition, as the type of the witness requires
    exact ⟨(α.sumCongr β).supEdge (.inl v) (.inr w), Iso.supEdge_apply .., Iso.supEdge_apply ..⟩

/-- **Cutting a graph at a bridge.** Let `G` be preconnected and let the edge `ab` of `G` be a
bridge. Then the vertices split into a set `S` containing `a` and its complement, containing `b`,
such that both induce connected graphs and `G` is obtained from these by joining them by the edge
`ab`. -/
theorem IsBridge.exists_iso_sum_sup_edge {a b : V} (h : G.IsBridge s(a, b))
    (hG : G.Preconnected) :
    ∃ (S : Set V) (ha : a ∈ S) (hb : b ∈ Sᶜ), (G.induce S).Connected ∧ (G.induce Sᶜ).Connected ∧
      ∃ φ : (G.induce S ⊕g G.induce Sᶜ) ⊔ edge (.inl ⟨a, ha⟩) (.inr ⟨b, hb⟩) ≃g G,
        ∀ x, φ x = x.elim Subtype.val Subtype.val := by
  classical
  have hab : G.Adj a b := h.reachable_iff_adj.1 (hG a b)
  -- the two sides are the components of `a` and of `b` after the edge is deleted
  let D := G.deleteEdges {s(a, b)}
  let S := (D.connectedComponentMk a).supp
  have hDG : D ⊔ edge a b = G := sdiff_sup_cancel (G.edge_le_iff.2 (.inr hab))
  have hcompl : Sᶜ = (D.connectedComponentMk b).supp := h.compl_supp_connectedComponentMk hG
  have ha : a ∈ S := ConnectedComponent.connectedComponentMk_mem
  have hb : b ∈ Sᶜ := by rw [hcompl]; exact ConnectedComponent.connectedComponentMk_mem
  -- the deleted edge joins the two sides, so on each side nothing is deleted
  have hS : D.induce S = G.induce S := G.induce_deleteEdges_singleton fun h ↦ hb h.2
  have hS' : D.induce Sᶜ = G.induce Sᶜ := G.induce_deleteEdges_singleton fun h ↦ h.1 ha
  let ψ := Iso.sumInduceCompl D S fun x hx y hy hxy ↦
    hy (((D.connectedComponentMk a).mem_supp_congr_adj hxy).1 hx)
  have hψ (x : S ⊕ (Sᶜ : Set V)) : ψ x = x.elim Subtype.val Subtype.val := by
    rcases x with x | x <;> simp [ψ]
  have key : ∃ φ : (D.induce S ⊕g D.induce Sᶜ) ⊔ edge (.inl ⟨a, ha⟩) (.inr ⟨b, hb⟩) ≃g
      D ⊔ edge (ψ (.inl ⟨a, ha⟩)) (ψ (.inr ⟨b, hb⟩)), ∀ x, φ x = x.elim Subtype.val Subtype.val :=
    ⟨ψ.supEdge _ _, by simpa using hψ⟩
  rw [hψ, hψ, hS, hS', Sum.elim_inl, Sum.elim_inr, hDG] at key
  refine ⟨S, ha, hb, ?_, ?_, key⟩
  · rw [← hS]
    exact (D.connectedComponentMk a).maximal_connected_induce_supp.prop
  · rw [← hS', hcompl]
    exact (D.connectedComponentMk b).maximal_connected_induce_supp.prop

end SimpleGraph
