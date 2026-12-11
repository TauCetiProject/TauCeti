/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.FactorCritical
public import TauCeti.Combinatorics.SimpleGraph.Matching.GallaiEdmonds.Basic

import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Matching.Induce
import TauCeti.Data.Set.Card

/-!
# The factor-critical components of the Gallai–Edmonds set `D`

`SimpleGraph.ConnectedComponent.isFactorCriticalOn_gallaiEdmondsD` shows that every connected
component of the graph induced on `D(G)` is factor-critical. Each component therefore has odd
order, and any chosen vertex can be left uncovered by a matching of the other vertices.

Isolating the vertices of `A(G)` preserves the old components of `G[D(G)]`. When `A(G)` is empty,
maximum matchings restrict to maximum matchings on those components. Gallai's lemma applies
because each vertex of `D(G)` can be missed by some maximum matching.

## References

* T. Gallai, *Maximale Systeme unabhängiger Kanten*, Magyar Tud. Akad. Mat. Kutató Int. Közl. 9
  (1964), 401–413.
* J. Edmonds, *Paths, trees, and flowers*, Canad. J. Math. 17 (1965), 449–467.
* M. X. Goemans, *Advanced Combinatorial Optimization*, MIT course 18.438, Lecture 3 (2009),
  Theorem 2, p. 3-2, for the statement.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {S : Set V}

private theorem isFactorCriticalOn_of_subset_gallaiEdmondsD [Finite V]
    (hS : S ⊆ G.gallaiEdmondsD) (hconn : (G.induce S).Connected)
    (hclosed : ∀ ⦃u v⦄, u ∈ S → v ∈ G.gallaiEdmondsD → G.Adj u v → v ∈ S) :
    G.IsFactorCriticalOn S := by
  classical
  induction hn : G.gallaiEdmondsA.ncard using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    obtain hA | ⟨a, ha⟩ := G.gallaiEdmondsA.eq_empty_or_nonempty
    · apply isFactorCriticalOn_univ_induce_iff.mp
      refine isFactorCriticalOn_univ_iff.mpr ⟨hconn, fun v ↦ ?_⟩
      obtain ⟨M, hM, hv⟩ := mem_gallaiEdmondsD_iff.mp (hS v.property)
      have hclosedM : ∀ ⦃u w⦄, u ∈ S → M.Adj u w → w ∈ S := by
        intro u w hu huw
        refine hclosed hu ?_ huw.adj_sub
        by_contra hw
        have hwA := mem_gallaiEdmondsA_iff.mpr ⟨hw, u, hS hu, huw.adj_sub.symm⟩
        simp [hA] at hwA
      exact ⟨M.comap (Embedding.induce (G := G) S).toHom,
        hM.comap_induce hclosedM (toFinite _), by
          rw [Subgraph.comap_verts, mem_preimage]
          exact hv⟩
    · have hlt : (G.deleteIncidenceSet a).gallaiEdmondsA.ncard < n := by
        rw [gallaiEdmondsA_deleteIncidenceSet ha, ← hn]
        exact ncard_sdiff_singleton_lt_of_mem ha
      have haS : a ∉ S := fun haS ↦ (mem_gallaiEdmondsA_iff.mp ha).1 (hS haS)
      have hind := G.induce_deleteIncidenceSet_of_notMem haS
      have hD : S ⊆ (G.deleteIncidenceSet a).gallaiEdmondsD := by
        rw [gallaiEdmondsD_deleteIncidenceSet ha]
        exact hS.trans (subset_insert _ _)
      -- The only new member of `D` is isolated, so it cannot be a new neighbour of `S`.
      have hclosed' : ∀ ⦃u v⦄, u ∈ S → v ∈ (G.deleteIncidenceSet a).gallaiEdmondsD →
          (G.deleteIncidenceSet a).Adj u v → v ∈ S := by
        intro u v hu hv huv
        rw [gallaiEdmondsD_deleteIncidenceSet ha, mem_insert_iff] at hv
        obtain ⟨huv, -, hva⟩ := deleteIncidenceSet_adj.mp huv
        exact hclosed hu (hv.resolve_left hva) huv
      have hcrit := ih _ hlt hD (hind ▸ hconn) hclosed' rfl
      rw [← isFactorCriticalOn_univ_induce_iff, hind] at hcrit
      exact isFactorCriticalOn_univ_induce_iff.mp hcrit

/-- Every component of the graph induced on the Gallai–Edmonds set `D(G)` is factor-critical.
The support is viewed as a set of vertices of the original graph. -/
theorem ConnectedComponent.isFactorCriticalOn_gallaiEdmondsD [Finite V]
    (c : (G.induce G.gallaiEdmondsD).ConnectedComponent) :
    G.IsFactorCriticalOn (Subtype.val '' c.supp) := by
  have hval : Subtype.val '' c.supp ⊆ G.gallaiEdmondsD := by
    rintro _ ⟨v, -, rfl⟩
    exact v.property
  let e : c.toSimpleGraph ≃g G.induce (Subtype.val '' c.supp) :=
    { toEquiv := Equiv.Set.image Subtype.val c.supp Subtype.val_injective
      map_rel_iff' := fun {u v} ↦ by
        obtain ⟨u, hu⟩ := u
        obtain ⟨v, hv⟩ := v
        rw [ConnectedComponent.toSimpleGraph_adj, induce_adj, induce_adj]
        -- The image equivalence preserves each vertex's value in the ambient type.
        rfl }
  exact isFactorCriticalOn_of_subset_gallaiEdmondsD hval
    (e.connected_iff.mp c.connected_toSimpleGraph)
    (fun _ _ hu hv huv ↦ ConnectedComponent.mem_image_val_supp_of_adj hu huv hv)

end SimpleGraph
