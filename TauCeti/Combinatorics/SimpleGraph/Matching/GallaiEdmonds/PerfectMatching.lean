/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.GallaiEdmonds.Basic

/-!
# A perfect matching on the Gallai–Edmonds set `C`

The vertices in `C(G)` are covered by every maximum matching and have no neighbours in `D(G)`.
The stronger conclusion proved here is that they can all be matched to one another:
`SimpleGraph.exists_isMatching_verts_eq_gallaiEdmondsC` gives a matching of `G` whose vertex set
is exactly `C(G)`, and `SimpleGraph.exists_isPerfectMatching_induce_gallaiEdmondsC` gives a
perfect matching of the induced graph.

Deleting a vertex of `A(G)` preserves `C(G)` and removes that vertex from `A(G)`. Iterating the
stability lemma therefore reduces the construction to the case `A(G) = ∅`. In that case there
are no edges from `C(G)` to its complement, and restricting a maximum matching to `C(G)` works.

## References

* T. Gallai, *Maximale Systeme unabhängiger Kanten*, Magyar Tud. Akad. Mat. Kutató Int. Közl. 9
  (1964), 401–413.
* J. Edmonds, *Paths, trees, and flowers*, Canad. J. Math. 17 (1965), 449–467.
* M. X. Goemans, *Advanced Combinatorial Optimization*, MIT course 18.438, Lecture 3 (2009),
  Theorem 2 and Claim 9, pp. 3-2–3-4.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_isMatching_verts_eq_gallaiEdmondsC_of_eq_empty
    (hfin : G.matchingNum ≠ ⊤) (hA : G.gallaiEdmondsA = ∅) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = G.gallaiEdmondsC := by
  obtain ⟨M, hM⟩ := G.exists_isMaximumMatching hfin
  refine ⟨M.induce G.gallaiEdmondsC, ?_, Subgraph.induce_verts ..⟩
  intro v hvC
  simp only [Subgraph.induce_verts] at hvC
  have hvD := (mem_gallaiEdmondsC_iff.mp hvC).1
  obtain ⟨w, hvw, hw⟩ := hM.isMatching (hM.mem_verts_of_notMem_gallaiEdmondsD hvD)
  have hwC : w ∈ G.gallaiEdmondsC := by
    refine mem_gallaiEdmondsC_iff.mpr ⟨?_, by simp [hA]⟩
    exact fun hwD ↦ not_adj_of_mem_gallaiEdmondsC_of_mem_gallaiEdmondsD hvC hwD hvw.adj_sub
  exact ⟨w, ⟨hvC, hwC, hvw⟩, fun z hz ↦ hw z hz.2.2⟩

/-- The Gallai–Edmonds set `C(G)` of a finite graph is the vertex set of a matching of `G`.
Thus all vertices in `C(G)` can be matched internally, even when `G` has no perfect matching. -/
theorem exists_isMatching_verts_eq_gallaiEdmondsC [Finite V] (G : SimpleGraph V) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = G.gallaiEdmondsC := by
  classical
  induction hn : G.gallaiEdmondsA.ncard using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    obtain hA | ⟨a, ha⟩ := G.gallaiEdmondsA.eq_empty_or_nonempty
    · exact exists_isMatching_verts_eq_gallaiEdmondsC_of_eq_empty matchingNum_ne_top_of_finite hA
    · have hlt : (G.deleteIncidenceSet a).gallaiEdmondsA.ncard < n := by
        rw [gallaiEdmondsA_deleteIncidenceSet ha, ← hn]
        exact ncard_sdiff_singleton_lt_of_mem ha
      obtain ⟨M, hM, hMv⟩ := ih _ hlt (G.deleteIncidenceSet a) rfl
      refine ⟨M.map (Hom.ofLE (G.deleteIncidenceSet_le a)),
        hM.map_ofLE (G.deleteIncidenceSet_le a), ?_⟩
      simpa only [Subgraph.map_verts, Hom.coe_ofLE, image_id, hMv] using
        gallaiEdmondsC_deleteIncidenceSet ha

/-- The subgraph induced on the Gallai–Edmonds set `C(G)` of a finite graph has a perfect
matching. The empty set `C(G)` is allowed. -/
theorem exists_isPerfectMatching_induce_gallaiEdmondsC [Finite V] (G : SimpleGraph V) :
    ∃ M : (G.induce G.gallaiEdmondsC).Subgraph, M.IsPerfectMatching := by
  obtain ⟨M, hM, hMv⟩ := G.exists_isMatching_verts_eq_gallaiEdmondsC
  have hMC : M.verts ⊆ G.gallaiEdmondsC := hMv.subset
  refine ⟨(G.subgraphInduceEquiv G.gallaiEdmondsC).symm ⟨M, hMC⟩, ?_, ?_⟩
  · rw [← isMatching_subgraphInduceEquiv_iff, Equiv.apply_symm_apply]
    exact hM
  · intro v
    simp [subgraphInduceEquiv_symm_apply, hMv]

end SimpleGraph
