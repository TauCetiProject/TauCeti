/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card

/-!
# The size of the connected component of a vertex

The size of the connected component of a vertex `v` of a graph `G` is `G.componentSize v`, the
number of vertices reachable from `v`, with the convention that it is `0` when the component is
infinite. It is constant on each component, and positive when the component is finite. When the
component is finite, a set of vertices reachable from `v` bounds it from below; a finite set
containing `v` and closed under adjacency bounds it from above.

## Main definitions

* `SimpleGraph.componentSize`: the number of vertices of the connected component of a vertex.

## Main results

* `SimpleGraph.componentSize_eq_ncard`: the component size counts the vertices reachable from `v`.
* `SimpleGraph.Reachable.componentSize_eq`: vertices of the same component have the same
  component size.
* `SimpleGraph.componentSize_pos`: the size of a finite component is positive.
* `SimpleGraph.card_le_componentSize`, `SimpleGraph.componentSize_le_card`: a bound below by a set
  of reachable vertices, when the component is finite; a bound above by a finite set closed under
  adjacency.
* `SimpleGraph.componentSize_mono`: the component of a vertex grows with the graph.
* `SimpleGraph.componentSize_deleteEdges_of_not_reachable`: deleting the edges that meet the
  component of `v` keeps the component size of every vertex outside it.
* `SimpleGraph.Iso.componentSize_eq`: graph isomorphisms preserve component sizes.
* `SimpleGraph.card_le_ncard_setOf_exists_reachable`: at least `#A` vertices are reachable from a
  set `A` of vertices.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The number of vertices of the connected component of `v` in `G`; it is `0` when that
component is infinite. -/
noncomputable def componentSize (v : V) : ℕ :=
  Nat.card (G.connectedComponentMk v).supp

theorem componentSize_def (v : V) :
    G.componentSize v = Nat.card (G.connectedComponentMk v).supp :=
  (rfl)

/-- The component size of `v` counts the vertices reachable from `v`. -/
theorem componentSize_eq_ncard (v : V) : G.componentSize v = {w | G.Reachable v w}.ncard := by
  rw [componentSize, Nat.card_coe_set_eq]
  congr 1
  ext w
  exact ConnectedComponent.mem_supp_connectedComponentMk_iff

variable {G}

/-- Vertices of the same component have the same component size. -/
theorem Reachable.componentSize_eq {v w : V} (h : G.Reachable v w) :
    G.componentSize v = G.componentSize w := by
  rw [componentSize, componentSize, ConnectedComponent.eq.2 h]

/-- When the component of `v` is finite, it has at least one vertex. -/
@[simp]
theorem componentSize_pos {v : V} [Finite (G.connectedComponentMk v).supp] :
    0 < G.componentSize v :=
  Nat.card_pos_iff.2 ⟨⟨⟨v, ConnectedComponent.connectedComponentMk_mem⟩⟩, inferInstance⟩

/-- When the component of `v` is finite, a set of vertices reachable from `v` has at most
`G.componentSize v` elements. -/
theorem card_le_componentSize {v : V} [Finite (G.connectedComponentMk v).supp] {s : Finset V}
    (hs : ∀ w ∈ s, G.Reachable v w) : #s ≤ G.componentSize v := by
  rw [componentSize, Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun w hw ↦ ConnectedComponent.mem_supp_connectedComponentMk_iff.2
    (hs w hw)) (Set.toFinite _)

/-- The vertices reachable from `A` include `A`, so when they are finitely many there are at least
`#A` of them. -/
theorem card_le_ncard_setOf_exists_reachable {A : Finset V}
    (h : {x | ∃ a ∈ A, G.Reachable a x}.Finite) :
    #A ≤ {x | ∃ a ∈ A, G.Reachable a x}.ncard := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun a ha ↦ ⟨a, ha, .rfl⟩) h

/-- A finite set of vertices that contains `v` and every neighbour of each of its vertices
contains the component of `v`, so it has at least `G.componentSize v` elements. -/
theorem componentSize_le_card {v : V} {s : Finset V} (hv : v ∈ s)
    (hs : ∀ x ∈ s, ∀ y, G.Adj x y → y ∈ s) : G.componentSize v ≤ #s := by
  rw [componentSize_eq_ncard, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun w hw ↦ Reachable.imp_of_adj (p := (· ∈ s))
    (fun a b hab ha ↦ hs a ha b hab) hw hv) s.finite_toSet

/-- When the component of `v` in the larger graph is finite, adding edges can only enlarge the
component of `v`. -/
theorem componentSize_mono {G H : SimpleGraph V} (h : G ≤ H) (v : V)
    [Finite (H.connectedComponentMk v).supp] : G.componentSize v ≤ H.componentSize v := by
  rw [componentSize, componentSize]
  exact Nat.card_mono (Set.toFinite _) (ConnectedComponent.connectedComponentMk_supp_subset_supp h _
    ConnectedComponent.connectedComponentMk_mem)

/-- Deleting the edges that meet the component of `v` does not change the component of a vertex
outside it. -/
theorem componentSize_deleteEdges_of_not_reachable {G : SimpleGraph V} {v w : V}
    (hvw : ¬ G.Reachable v w) :
    (G.deleteEdges {e | ∃ x ∈ e, G.Reachable v x}).componentSize w = G.componentSize w := by
  simp only [componentSize_eq_ncard]
  congr 1
  ext x
  refine reachable_iff_of_forall_adj_iff (fun a ha b ↦ ?_) x
  have hva : ¬ G.Reachable v a := fun h ↦ hvw (h.trans ha.symm)
  simp only [deleteEdges_adj, Set.mem_ofPred_eq, Sym2.mem_iff, exists_eq_or_imp, exists_eq_left,
    hva, false_or, and_iff_left_iff_imp]
  exact fun hab hvb ↦ hva (hvb.trans hab.symm.reachable)

/-- A graph isomorphism preserves the component size of each vertex. -/
@[simp]
theorem Iso.componentSize_eq {W : Type*} {G' : SimpleGraph W} (φ : G ≃g G') (v : V) :
    G'.componentSize (φ v) = G.componentSize v :=
  (Nat.card_congr (φ.bijOn_supp (G.connectedComponentMk v)).equiv).symm

end SimpleGraph
