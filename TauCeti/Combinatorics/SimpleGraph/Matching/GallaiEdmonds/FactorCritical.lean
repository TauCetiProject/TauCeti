/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.FactorCritical
public import TauCeti.Combinatorics.SimpleGraph.Matching.GallaiEdmonds.Basic

import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# The factor-critical components of the Gallai–Edmonds set `D`

For a finite graph, every component of the graph induced on `D(G)` is factor-critical
(`SimpleGraph.ConnectedComponent.isFactorCriticalOn_image_val_supp_gallaiEdmondsD`). Apply
`SimpleGraph.IsFactorCriticalOn.exists_isMatching` to a chosen vertex of the component to obtain
a matching covering exactly its other vertices. More generally, every set `S ⊆ D(G)` that induces
a connected subgraph and is joined by no edge to the rest of `D(G)` is factor-critical
(`SimpleGraph.isFactorCriticalOn_of_subset_gallaiEdmondsD`).

For a finite connected graph, Gallai's lemma says that `G` itself is factor-critical if and only if
`D(G)` is the whole vertex set
(`SimpleGraph.Connected.isFactorCriticalOn_univ_iff_gallaiEdmondsD_eq_univ`).

## References

* T. Gallai, *Maximale Systeme unabhängiger Kanten*, Magyar Tud. Akad. Mat. Kutató Int. Közl. 9
  (1964), 401–413.
* J. Edmonds, *Paths, trees, and flowers*, Canad. J. Math. 17 (1965), 449–467.
* M. X. Goemans, *Advanced Combinatorial Optimization*, MIT course 18.438, Lecture 3 (2009),
  Theorem 2, p. 3-2, for the statement.
* `SimpleGraph.exists_isMatching_verts_eq_gallaiEdmondsC` in commit
  `01231f4f1f135a6edacaa569c1a67cd1eaf67ee7` supplied the induction on the size of `A(G)`,
  shared through `SimpleGraph.gallaiEdmondsA_induction_on`.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {S : Set V}

/-- In a factor-critical graph every vertex is missed by some maximum matching. -/
theorem IsFactorCriticalOn.gallaiEdmondsD_eq_univ (h : G.IsFactorCriticalOn univ) :
    G.gallaiEdmondsD = univ := by
  cases finite_or_infinite V
  · exact eq_univ_of_forall fun v ↦
      mem_gallaiEdmondsD_iff.mpr ((isFactorCriticalOn_univ_iff.mp h).2 v)
  · -- A matching that misses only one vertex is infinite.
    obtain ⟨v, hv⟩ := h.nonempty
    obtain ⟨M, hM, hMv⟩ := h.exists_isMatching hv
    have hinf : M.edgeSet.Infinite := hM.finite_edgeSet_iff.not.mpr <|
      hMv ▸ infinite_univ.sdiff (finite_singleton v)
    exact gallaiEdmondsD_eq_univ_of_matchingNum_eq_top <|
      top_unique (hinf.encard_eq ▸ hM.encard_edgeSet_le_matchingNum)

/-- **Gallai's lemma** in terms of `D(G)`: a finite connected graph is factor-critical if and only
if `D(G)` is the whole vertex set. -/
theorem Connected.isFactorCriticalOn_univ_iff_gallaiEdmondsD_eq_univ [Finite V]
    (hG : G.Connected) :
    G.IsFactorCriticalOn univ ↔ G.gallaiEdmondsD = univ :=
  ⟨fun h ↦ h.gallaiEdmondsD_eq_univ, fun h ↦ SimpleGraph.isFactorCriticalOn_univ_iff.mpr
    ⟨hG, fun v ↦ mem_gallaiEdmondsD_iff.mp (h ▸ mem_univ v)⟩⟩

/-- In a finite graph, a set `S ⊆ D(G)` inducing a connected subgraph is factor-critical if no
edge joins it to the rest of `D(G)`. -/
theorem isFactorCriticalOn_of_subset_gallaiEdmondsD [Finite V]
    (hS : S ⊆ G.gallaiEdmondsD) (hconn : (G.induce S).Connected)
    (hclosed : ∀ ⦃u v⦄, u ∈ S → v ∈ G.gallaiEdmondsD → G.Adj u v → v ∈ S) :
    G.IsFactorCriticalOn S := by
  classical
  refine G.gallaiEdmondsA_induction_on (P := fun H ↦
    S ⊆ H.gallaiEdmondsD → (H.induce S).Connected →
    (∀ ⦃u v⦄, u ∈ S → v ∈ H.gallaiEdmondsD → H.Adj u v → v ∈ S) →
    H.IsFactorCriticalOn S) ?_ ?_ hS hconn hclosed
  · intro H hA hS hconn hclosed
    apply isFactorCriticalOn_univ_induce_iff.mp
    refine isFactorCriticalOn_univ_iff.mpr ⟨hconn, fun v ↦ ?_⟩
    obtain ⟨M, hM, hv⟩ := mem_gallaiEdmondsD_iff.mp (hS v.property)
    let f := Embedding.induce (G := H) S
    have hclosedM (u : S) (w : V) (huw : M.Adj (f u) w) : w ∈ range f := by
      simp only [f, Embedding.coe_induce] at huw
      simp only [f, Embedding.range_induce]
      exact hclosed u.property
        (mem_gallaiEdmondsD_of_adj (hS u.property) huw.adj_sub (by simp [hA])) huw.adj_sub
    exact ⟨M.comap f.toHom, hM.comap f hclosedM (toFinite _), by
      simpa only [Subgraph.comap_verts, mem_preimage, Embedding.coe_toHom, f,
        Embedding.coe_induce] using hv⟩
  · intro H a ha ih hS hconn hclosed
    have haS : a ∉ S := fun haS ↦ (mem_gallaiEdmondsA_iff.mp ha).1 (hS haS)
    have hind := H.induce_deleteIncidenceSet_of_notMem haS
    have hD : S ⊆ (H.deleteIncidenceSet a).gallaiEdmondsD := by
      rw [gallaiEdmondsD_deleteIncidenceSet ha]
      exact hS.trans (subset_insert _ _)
    -- The only new member of `D` is isolated, so it cannot be a new neighbour of `S`.
    have hclosed' : ∀ ⦃u v⦄, u ∈ S → v ∈ (H.deleteIncidenceSet a).gallaiEdmondsD →
        (H.deleteIncidenceSet a).Adj u v → v ∈ S := by
      intro u v hu hv huv
      rw [gallaiEdmondsD_deleteIncidenceSet ha, mem_insert_iff] at hv
      obtain ⟨huv, -, hva⟩ := deleteIncidenceSet_adj.mp huv
      exact hclosed hu (hv.resolve_left hva) huv
    have hcrit := ih hD (hind ▸ hconn) hclosed'
    rw [← isFactorCriticalOn_univ_induce_iff, hind] at hcrit
    exact isFactorCriticalOn_univ_induce_iff.mp hcrit

/-- In a finite graph, every component of the graph induced on the Gallai–Edmonds set `D(G)` is
factor-critical on its support viewed as a set of vertices of the original graph. -/
theorem ConnectedComponent.isFactorCriticalOn_image_val_supp_gallaiEdmondsD [Finite V]
    (c : (G.induce G.gallaiEdmondsD).ConnectedComponent) :
    G.IsFactorCriticalOn (Subtype.val '' c.supp) :=
  isFactorCriticalOn_of_subset_gallaiEdmondsD (Subtype.coe_image_subset _ c.supp)
    (by
      rw [← Embedding.coe_induce (G := G) (s := G.gallaiEdmondsD)]
      exact ((Embedding.induce G.gallaiEdmondsD).isoInduceImage c.supp).connected_iff.mp
        c.connected_toSimpleGraph)
    (fun _ _ hu hv huv ↦ ConnectedComponent.mem_image_val_supp_of_adj hu huv hv)

end SimpleGraph
