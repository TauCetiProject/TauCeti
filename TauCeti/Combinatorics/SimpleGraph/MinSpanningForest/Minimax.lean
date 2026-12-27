/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.MinSpanningForest.Optimality

/-!
# Minimax paths in minimum spanning forests

`SimpleGraph.IsMinSpanningForest.exists_le_of_mem_edges` states that each edge of a path in a
finite-edge minimum spanning forest weighs at most as much as some edge of any ambient walk
between the same ends, provided addition reflects weight comparisons. If the weights are also
linearly ordered, a nonempty forest path thus minimizes the maximum edge weight among such walks.

`SimpleGraph.IsMinSpanningForest.exists_le_of_mem_edgeSet` is the consequence for whole forests:
under the same assumptions, each edge of a minimum spanning forest weighs at most as much as some
edge of any subgraph with the same reachability as the ambient graph, in particular of any other
spanning forest. If the weights are linearly ordered, a minimum spanning forest thus minimizes the
maximum edge weight among the finite-edge spanning forests with at least one edge.

## References

* Alexander Schrijver, *A Course in Combinatorial Optimization*, lecture notes, 2017,
  Application 1.7, equation (24), p. 21, for the dual maximum-spanning-tree formulation,
  which maximizes the smallest edge weight along a path.
-/

public section

namespace SimpleGraph

variable {V R : Type*} {F G H : SimpleGraph V} {w : Sym2 V → R}

/-- If the forest has finitely many edges and weight comparisons are reflected by addition, each
edge `f` of a path `p` in a minimum spanning forest weighs at most as much as some edge of any
ambient walk `q` between the same endpoints. -/
theorem IsMinSpanningForest.exists_le_of_mem_edges [Finite F.edgeSet] [AddCommMonoid R]
    [LE R] [AddLeftReflectLE R] (hF : IsMinSpanningForest w F G) {u v : V}
    {p : F.Walk u v} (hp : p.IsPath) (q : G.Walk u v) {f : Sym2 V} (hf : f ∈ p.edges) :
    ∃ g ∈ q.edges, w f ≤ w g := by
  have hsep : ¬(F.deleteEdges {f}).Reachable u v :=
    (hp.mem_edges_iff_not_reachable_deleteEdges hF.isSpanningForest.isAcyclic).mp hf
  obtain ⟨⟨⟨x, y⟩, hxy⟩, hd, hx, hy⟩ :=
    q.exists_boundary_dart {z | (F.deleteEdges {f}).Reachable u z} .rfl hsep
  have hux : (F.deleteEdges {f}).Reachable u x := hx
  have hxysep : ¬(F.deleteEdges {f}).Reachable x y := fun h ↦ hy (hux.trans h)
  have hweight : w f ≤ w s(x, y) :=
    ((hF.isSpanningForest.cycle_condition_iff_cut_condition (w := w)).mp
      (fun _ _ hab _ hr _ hmem ↦ hF.le_of_mem_path hab hr hmem))
      f (p.edges_subset_edgeSet hf) hxy hxysep
  exact ⟨s(x, y), q.edge_mem_edges_of_mem_darts hd, hweight⟩

/-- Let `F` be a minimum spanning forest of `G` with finitely many edges, for weights whose
comparisons are reflected by addition, and let `H` be a subgraph of `G` that joins the same vertices
as `G`, for example another spanning forest. Then each edge of `F` weighs at most as much as some
edge of `H`. So, for linearly ordered weights, no such `H` with finitely many edges has a smaller
largest edge weight than `F`. -/
theorem IsMinSpanningForest.exists_le_of_mem_edgeSet [Finite F.edgeSet] [AddCommMonoid R]
    [LE R] [AddLeftReflectLE R] (hF : IsMinSpanningForest w F G) (hHG : H ≤ G)
    (hH : H.Reachable = G.Reachable) {f : Sym2 V} (hf : f ∈ F.edgeSet) :
    ∃ g ∈ H.edgeSet, w f ≤ w g := by
  induction f using Sym2.ind with
  | _ u v =>
    have huv : F.Adj u v := (mem_edgeSet _).mp hf
    -- Compare the edge `uv`, as a path of `F`, with a walk of `H` from `u` to `v`.
    obtain ⟨q⟩ : H.Reachable u v := hH ▸ (hF.isSpanningForest.le huv).reachable
    obtain ⟨g, hg, hle⟩ := hF.exists_le_of_mem_edges (.of_adj huv) (q.mapLe hHG)
      (f := s(u, v)) (by simp)
    rw [Walk.edges_mapLe_eq_edges] at hg
    exact ⟨g, q.edges_subset_edgeSet hg, hle⟩

end SimpleGraph
