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

/-!
# Disjoint sums of forests and trees

A disjoint sum of graphs is acyclic exactly when both summands are, and joining two trees by one
edge gives a tree. Conversely, cutting any edge of a tree leaves two trees, from which the tree is
recovered by joining them along that edge, and the two pieces are determined up to isomorphism by
the tree and the oriented edge. This is how a tree with a distinguished edge is split into a pair
of rooted trees.

## Main definitions

* `SimpleGraph.Iso.sumSupEdgeCongr`: isomorphisms of the summands matching the ends of the joining
  edges give an isomorphism of the joined graphs.
* `SimpleGraph.Iso.sumSupEdgeComm`: the two summands of a joined graph may be exchanged.

## Main results

* `SimpleGraph.isAcyclic_sum_iff`: `G ⊕g H` is acyclic exactly when `G` and `H` are.
* `SimpleGraph.IsTree.sum_sup_edge`: two trees joined by an edge form a tree.
* `SimpleGraph.IsTree.exists_iso_sumSupEdge`: a tree is obtained by joining the two trees left
  after cutting one of its edges.
* `SimpleGraph.Iso.exists_iso_left_of_sumSupEdge`, `SimpleGraph.Iso.exists_iso_right_of_sumSupEdge`:
  connected graphs joined by an edge are determined, up to isomorphism, by the joined graph and
  the joining edge.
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

/-! ### Joining two graphs by an edge -/

variable {V' W' : Type*} {G' : SimpleGraph V'} {H' : SimpleGraph W'}

/-- Isomorphisms of the summands that match the ends of the joining edges give an isomorphism of
the graphs obtained by joining the summands by an edge. -/
def Iso.sumSupEdgeCongr (φ : G ≃g G') (ψ : H ≃g H') {v : V} {w : W} {v' : V'} {w' : W'}
    (hv : φ v = v') (hw : ψ w = w') :
    (G ⊕g H) ⊔ edge (.inl v) (.inr w) ≃g (G' ⊕g H') ⊔ edge (.inl v') (.inr w') where
  toEquiv := Equiv.sumCongr φ.toEquiv ψ.toEquiv
  map_rel_iff' {a b} := by
    subst hv hw
    rcases a with a | a <;> rcases b with b | b <;> simp [edge_adj, Iso.map_adj_iff]

/-- The isomorphism induced by isomorphisms of the summands acts on the left summand by the first
isomorphism. -/
@[simp]
theorem Iso.sumSupEdgeCongr_inl (φ : G ≃g G') (ψ : H ≃g H') {v : V} {w : W} {v' : V'}
    {w' : W'} (hv : φ v = v') (hw : ψ w = w') (x : V) :
    Iso.sumSupEdgeCongr φ ψ hv hw (.inl x) = .inl (φ x) :=
  (rfl)

/-- The isomorphism induced by isomorphisms of the summands acts on the right summand by the second
isomorphism. -/
@[simp]
theorem Iso.sumSupEdgeCongr_inr (φ : G ≃g G') (ψ : H ≃g H') {v : V} {w : W} {v' : V'}
    {w' : W'} (hv : φ v = v') (hw : ψ w = w') (y : W) :
    Iso.sumSupEdgeCongr φ ψ hv hw (.inr y) = .inr (ψ y) :=
  (rfl)

/-- The two summands of a graph obtained by joining them by an edge may be exchanged. -/
def Iso.sumSupEdgeComm (v : V) (w : W) :
    (G ⊕g H) ⊔ edge (.inl v) (.inr w) ≃g (H ⊕g G) ⊔ edge (.inl w) (.inr v) where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' {a b} := by
    rcases a with a | a <;> rcases b with b | b <;> simp [edge_adj, and_comm]

/-- Exchanging the summands sends the left summand to the right one. -/
@[simp]
theorem Iso.sumSupEdgeComm_inl (v : V) (w : W) (x : V) :
    Iso.sumSupEdgeComm (G := G) (H := H) v w (.inl x) = .inr x :=
  (rfl)

/-- Exchanging the summands sends the right summand to the left one. -/
@[simp]
theorem Iso.sumSupEdgeComm_inr (v : V) (w : W) (y : W) :
    Iso.sumSupEdgeComm (G := G) (H := H) v w (.inr y) = .inl y :=
  (rfl)

/-- Exchanging the summands back is the inverse of exchanging them. -/
@[simp]
theorem Iso.sumSupEdgeComm_symm (v : V) (w : W) :
    (Iso.sumSupEdgeComm (G := G) (H := H) v w).symm = Iso.sumSupEdgeComm w v := by
  ext x
  rcases x with x | x <;> rfl

/-- Vertices reachable from a left vertex of a disjoint sum are left vertices. -/
private theorem exists_eq_inl_of_reachable_sum {a : V} {z : V ⊕ W}
    (h : (G ⊕g H).Reachable (.inl a) z) : ∃ x, z = .inl x := by
  rcases z with x | y
  · exact ⟨x, rfl⟩
  · exact (not_reachable_sum_inl_inr a y h).elim

/-- The edges of the disjoint sum are the edges of the joined graph other than the joining one. -/
private theorem sum_adj_iff_sup_edge_adj {v : V} {w : W} {x y : V ⊕ W} :
    (G ⊕g H).Adj x y ↔
      ((G ⊕g H) ⊔ edge (.inl v) (.inr w)).Adj x y ∧ ¬(edge (.inl v) (.inr w)).Adj x y := by
  rcases x with x | x <;> rcases y with y | y <;> simp [edge_adj]

/-- An isomorphism between two graphs obtained by joining connected graphs by an edge, which
matches the ends of the joining edges, restricts to an isomorphism of the left summands that
matches their ends of the joining edges. -/
theorem Iso.exists_iso_left_of_sumSupEdge (hG : G.Preconnected) (hG' : G'.Preconnected)
    {v : V} {w : W} {v' : V'} {w' : W'}
    (φ : (G ⊕g H) ⊔ edge (.inl v) (.inr w) ≃g (G' ⊕g H') ⊔ edge (.inl v') (.inr w'))
    (hv : φ (.inl v) = .inl v') (hw : φ (.inr w) = .inr w') : ∃ ψ : G ≃g G', ψ v = v' := by
  -- The isomorphism matches the joining edges, so it is also an isomorphism of the sums.
  have hedge (a b : V ⊕ W) :
      (edge (.inl v') (.inr w')).Adj (φ a) (φ b) ↔ (edge (.inl v) (.inr w)).Adj a b := by
    simp only [edge_adj, ← hv, ← hw, φ.injective.eq_iff, ne_eq]
  let σ : G ⊕g H ≃g G' ⊕g H' :=
    ⟨φ.toEquiv, fun {a b} ↦ by
      rw [sum_adj_iff_sup_edge_adj, sum_adj_iff_sup_edge_adj]
      exact and_congr φ.map_rel_iff (not_congr (hedge a b))⟩
  have hσ (x : V ⊕ W) : σ x = φ x := rfl
  -- The isomorphism of the sums preserves the left summands, which are connected.
  have hf (x : V) : ∃ x', σ (.inl x) = .inl x' := by
    refine exists_eq_inl_of_reachable_sum (G := G') (H := H') (a := v') ?_
    rw [← hv, ← hσ, Iso.reachable_iff]
    exact (hG v x).map Embedding.sumInl.toHom
  have hg (x' : V') : ∃ x, σ.symm (.inl x') = .inl x := by
    refine exists_eq_inl_of_reachable_sum (G := G) (H := H) (a := v) ?_
    have hv' : σ.symm (.inl v') = .inl v := σ.symm_apply_eq.2 hv.symm
    rw [← hv', Iso.reachable_iff]
    exact (hG' v' x').map Embedding.sumInl.toHom
  choose f hf using hf
  choose g hg using hg
  have hgf (x : V) : g (f x) = x :=
    Sum.inl_injective ((hg (f x)).symm.trans (σ.symm_apply_eq.2 (hf x).symm))
  have hfg (x' : V') : f (g x') = x' :=
    Sum.inl_injective ((hf (g x')).symm.trans ((σ.symm_apply_eq.1 (hg x')).symm))
  refine ⟨⟨⟨f, g, hgf, hfg⟩, fun {a b} ↦ ?_⟩, Sum.inl_injective ((hf v).symm.trans hv)⟩
  rw [Equiv.coe_fn_mk, ← sum_adj_inl (H := H'), ← hf, ← hf, σ.map_rel_iff, sum_adj_inl]

/-- An isomorphism between two graphs obtained by joining connected graphs by an edge, which
matches the ends of the joining edges, restricts to an isomorphism of the right summands that
matches their ends of the joining edges. -/
theorem Iso.exists_iso_right_of_sumSupEdge (hH : H.Preconnected) (hH' : H'.Preconnected)
    {v : V} {w : W} {v' : V'} {w' : W'}
    (φ : (G ⊕g H) ⊔ edge (.inl v) (.inr w) ≃g (G' ⊕g H') ⊔ edge (.inl v') (.inr w'))
    (hv : φ (.inl v) = .inl v') (hw : φ (.inr w) = .inr w') : ∃ χ : H ≃g H', χ w = w' :=
  Iso.exists_iso_left_of_sumSupEdge hH hH'
    (((Iso.sumSupEdgeComm v w).symm.trans φ).trans (Iso.sumSupEdgeComm v' w'))
    (by simp [hw]) (by simp [hv])

/-- **Cutting an edge of a tree** leaves two trees, the vertices on the side of `u` and those on the
side of `v`, and the tree is obtained by joining them by the edge between `u` and `v`. -/
theorem IsTree.exists_iso_sumSupEdge (hG : G.IsTree) {u v : V} (h : G.Adj u v) :
    ∃ (S : Set V) (hu : u ∈ S) (hv : v ∉ S), (G.induce S).IsTree ∧ (G.induce Sᶜ).IsTree ∧
      ∃ φ : (G.induce S ⊕g G.induce Sᶜ) ⊔ edge (Sum.inl ⟨u, hu⟩) (Sum.inr ⟨v, hv⟩) ≃g G,
        φ (Sum.inl ⟨u, hu⟩) = u ∧ φ (Sum.inr ⟨v, hv⟩) = v := by
  classical
  set G' := G.deleteEdges {s(u, v)}
  set S := (G'.connectedComponentMk u).supp
  have hmem {w : V} {c : V} : w ∈ (G'.connectedComponentMk c).supp ↔ G'.Reachable c w := by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm]
  have hu : u ∈ S := hmem.2 .rfl
  -- The edge is a bridge, so `v` is on the other side.
  have hbridge : ¬G'.Reachable u v :=
    isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hG.isAcyclic h)
  have hv : v ∉ S := fun hv ↦ hbridge (hmem.1 hv)
  -- Every vertex is on the side of `u` or on the side of `v`.
  have hside (w : V) : G'.Reachable u w ∨ G'.Reachable v w := by
    refine (hG.connected.preconnected u w).imp_of_adj
      (p := fun w ↦ G'.Reachable u w ∨ G'.Reachable v w) (fun a b hab ha ↦ ?_) (.inl .rfl)
    by_cases he : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.1 he with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact .inr .rfl
      · exact .inl .rfl
    · have hab' : G'.Adj a b := (deleteEdges_adj ..).2 ⟨hab, he⟩
      exact ha.imp (·.trans hab'.reachable) (·.trans hab'.reachable)
  have hSc : Sᶜ = (G'.connectedComponentMk v).supp := by
    ext w
    rw [Set.mem_compl_iff, hmem, hmem]
    exact ⟨(hside w).resolve_left, fun hw hu ↦ hbridge (hu.trans hw.symm)⟩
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
    · exact (hb (hmem.2 ((hmem.1 ha).trans ((deleteEdges_adj ..).2 ⟨hab, he⟩).reachable))).elim
  refine ⟨S, hu, hv, htree u, hSc ▸ htree v, ⟨Equiv.Set.sumCompl S, fun {a b} ↦ ?_⟩, rfl, rfl⟩
  rcases a with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases b with ⟨b, hb⟩ | ⟨b, hb⟩
  · simp [edge_adj]
  · suffices G.Adj a b ↔ a = u ∧ b = v by simpa [edge_adj]
    exact ⟨hcross ha hb, fun ⟨hau, hbv⟩ ↦ hau ▸ hbv ▸ h⟩
  · suffices G.Adj a b ↔ a = v ∧ b = u by simpa [edge_adj]
    exact ⟨fun hab ↦ (hcross hb ha hab.symm).symm, fun ⟨hav, hbu⟩ ↦ hav ▸ hbu ▸ h.symm⟩
  · simp [edge_adj]

end SimpleGraph
