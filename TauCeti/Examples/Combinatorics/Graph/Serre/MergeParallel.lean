/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.MergeParallel
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic

/-!
# Spanning trees of a path with multiple edges

The path on the vertices `0, …, m` in which `k` parallel edges join each vertex to the next has
`k ^ m` spanning trees, one for each choice of an edge in every step. It is the Smith multigraph of
the tiling of a rectangle by equal squares in `m` rows and `k` columns. For `m = k = 2`, the grid of
four unit squares, there are four spanning trees, although the underlying simple graph has only one.
-/

public section

open Finset SimpleGraph

namespace TauCeti.Examples.SerreMergeParallel

open TauCeti.SerreGraph

/-- A path with `m` steps, each consisting of `k` parallel edges, has `k ^ m` spanning trees. -/
theorem card_spanningTree_multiplePath (k m : ℕ) :
    Nat.card (ofEnds (fun e : Fin m × Fin k => e.1.succ) fun e => e.1.castSucc).SpanningTree =
      k ^ m := by
  classical
  rw [card_spanningTree_ofEnds (G := pathGraph (m + 1)) fun e _ => by simp [pathGraph_adj],
    (isTree_pathGraph_add_one m).spanningTrees_eq, sum_singleton, prod_edgeFinset_pathGraph_add_one]
  -- The edges over the step `j` of the path are those of this step.
  have hj (j : Fin m) :
      ({e | s(e.1.succ, e.1.castSucc) = s(j.castSucc, j.succ)} : Finset (Fin m × Fin k)) =
        {j} ×ˢ univ := by
    ext ⟨i, a⟩
    simp only [mem_filter_univ, Sym2.eq_iff, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc,
      mem_product, mem_singleton, mem_univ, and_true]
    omega
  simp only [hj, card_product, card_singleton, one_mul, card_univ, Fintype.card_fin, prod_const]

/-- The multigraph of the grid of four unit squares has four spanning trees. -/
example : Nat.card (ofEnds (fun e : Fin 2 × Fin 2 => e.1.succ) fun e => e.1.castSucc).SpanningTree =
    4 :=
  card_spanningTree_multiplePath 2 2

end TauCeti.Examples.SerreMergeParallel
