/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Operations
import TauCeti.Combinatorics.SimpleGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Graphs with at most one nontrivial component

`SimpleGraph.AtMostOneNontrivialComponent G` says that all vertices of positive degree lie in one
connected component of `G`. Equivalently at most one component of `G` contains an edge, and every
other vertex is isolated. The graph without edges qualifies.

On at least two vertices, a graph is connected exactly when it has this property and no isolated
vertex. In a random graph the two conditions can therefore be treated separately: a graph that
fails `AtMostOneNontrivialComponent` has a component with at least two and at most half of the
vertices, and the expected number of those is easy to bound. Unlike connectivity, the property is
not monotone in the graph, since a new edge may join two isolated vertices.

## Main results

* `SimpleGraph.AtMostOneNontrivialComponent.sup_edge`: the property survives a new edge at a
  vertex that is not isolated.
* `SimpleGraph.atMostOneNontrivialComponent_iff_subsingleton_setOf_nontrivial_supp`: at most one
  component has more than one vertex.
* `SimpleGraph.connected_iff_atMostOneNontrivialComponent_and_forall_not_isIsolated`: on a
  nontrivial vertex type, connectivity is `AtMostOneNontrivialComponent` together with the absence
  of isolated vertices.
* `SimpleGraph.exists_two_le_ncard_supp_of_not_atMostOneNontrivialComponent`: failure of
  `AtMostOneNontrivialComponent` on a finite vertex type gives a component with at least two and at
  most half of the vertices.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- All vertices incident to an edge are reachable from one another. Equivalently, at most one
connected component contains an edge. The graph without edges satisfies this vacuously. -/
def AtMostOneNontrivialComponent (G : SimpleGraph V) : Prop :=
  ∀ x ∈ G.support, ∀ y ∈ G.support, G.Reachable x y

/-- `AtMostOneNontrivialComponent` unfolds to mutual reachability of the vertices in the support. -/
theorem atMostOneNontrivialComponent_iff :
    G.AtMostOneNontrivialComponent ↔ ∀ x ∈ G.support, ∀ y ∈ G.support, G.Reachable x y :=
  .rfl

/-- The graph without edges has no nontrivial component. -/
@[simp]
theorem atMostOneNontrivialComponent_bot : (⊥ : SimpleGraph V).AtMostOneNontrivialComponent := by
  simp [atMostOneNontrivialComponent_iff]

/-- A preconnected graph has at most one nontrivial component. -/
theorem Preconnected.atMostOneNontrivialComponent (h : G.Preconnected) :
    G.AtMostOneNontrivialComponent :=
  fun x _ y _ ↦ h x y

/-- Adding an edge at a vertex that already has positive degree preserves
`AtMostOneNontrivialComponent`: the other endpoint joins the nontrivial component. -/
theorem AtMostOneNontrivialComponent.sup_edge (h : G.AtMostOneNontrivialComponent) {x : V}
    (hx : x ∈ G.support) (y : V) : (G ⊔ edge x y).AtMostOneNontrivialComponent := by
  have key : ∀ u ∈ (G ⊔ edge x y).support, (G ⊔ edge x y).Reachable x u := by
    rintro u ⟨v, huv⟩
    rcases (sup_adj ..).1 huv with hG | he
    · exact (h x hx u ⟨v, hG⟩).mono le_sup_left
    · rcases (edge_adj ..).1 he with ⟨⟨rfl, -⟩ | ⟨-, rfl⟩, -⟩
      · rfl
      · exact huv.reachable.symm
  exact fun u hu v hv ↦ (key u hu).symm.trans (key v hv)

/-- `AtMostOneNontrivialComponent` says that at most one component has more than one vertex. -/
theorem atMostOneNontrivialComponent_iff_subsingleton_setOf_nontrivial_supp :
    G.AtMostOneNontrivialComponent ↔
      {C : G.ConnectedComponent | C.supp.Nontrivial}.Subsingleton := by
  refine ⟨fun h C hC D hD ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · induction C, D using ConnectedComponent.ind₂ with | _ v w
    exact ConnectedComponent.sound <| h v (nontrivial_supp_connectedComponentMk_iff.1 hC)
      w (nontrivial_supp_connectedComponentMk_iff.1 hD)
  · exact ConnectedComponent.exact <| h (nontrivial_supp_connectedComponentMk_iff.2 hx)
      (nontrivial_supp_connectedComponentMk_iff.2 hy)

/-- On at least two vertices, a graph is connected exactly when it has at most one nontrivial
component and no isolated vertex. -/
theorem connected_iff_atMostOneNontrivialComponent_and_forall_not_isIsolated [Nontrivial V] :
    G.Connected ↔ G.AtMostOneNontrivialComponent ∧ ∀ v, ¬ G.IsIsolated v := by
  refine ⟨fun h ↦ ⟨h.preconnected.atMostOneNontrivialComponent, h.preconnected.not_isIsolated⟩,
    fun ⟨h, hG⟩ ↦ ?_⟩
  rw [← support_eq_univ_iff_forall_not_isIsolated] at hG
  exact .mk fun x y ↦ h x (hG ▸ Set.mem_univ x) y (hG ▸ Set.mem_univ y)

/-- If two components of a finite graph contain edges, the smaller has at least two and at most
half of the vertices. -/
theorem exists_two_le_ncard_supp_of_not_atMostOneNontrivialComponent [Finite V]
    (h : ¬ G.AtMostOneNontrivialComponent) :
    ∃ C : G.ConnectedComponent, 2 ≤ C.supp.ncard ∧ C.supp.ncard ≤ Nat.card V / 2 := by
  rw [atMostOneNontrivialComponent_iff_subsingleton_setOf_nontrivial_supp,
    Set.not_subsingleton_iff] at h
  obtain ⟨C, hC, D, hD, hCD⟩ := h
  have hC₂ := Set.one_lt_ncard_iff_nontrivial.2 hC
  have hD₂ := Set.one_lt_ncard_iff_nontrivial.2 hD
  have hsum : C.supp.ncard + D.supp.ncard ≤ Nat.card V := by
    rw [← Set.ncard_union_eq (pairwise_disjoint_supp_connectedComponent G hCD)]
    exact Set.ncard_le_card _
  obtain hle | hle := le_total C.supp.ncard D.supp.ncard
  · exact ⟨C, by lia, by lia⟩
  · exact ⟨D, by lia, by lia⟩

end SimpleGraph
