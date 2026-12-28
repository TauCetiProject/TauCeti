/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.MergeParallel
public import Mathlib.Combinatorics.SimpleGraph.Hasse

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
  have hG := isTree_pathGraph_add_one m
  rw [card_spanningTree_ofEnds (G := pathGraph (m + 1)) fun e _ => by simp [pathGraph_adj],
    hG.spanningTrees_eq, sum_singleton, prod_eq_pow_card (b := k) fun p hp => ?_]
  · have := hG.card_edgeFinset
    rw [Fintype.card_fin] at this
    rw [Nat.add_right_cancel this]
  · -- The edge `p` is a step of the path, and the edges over it are those of this step.
    obtain ⟨j, rfl⟩ : ∃ j : Fin m, s(j.succ, j.castSucc) = p := by
      induction p with | _ u v
      rcases pathGraph_adj.1 (mem_edgeFinset.1 hp) with h | h
      · exact ⟨⟨u, by have := v.isLt; dsimp only at h; omega⟩,
          Sym2.eq_iff.2 (.inr ⟨Fin.ext h, Fin.ext rfl⟩)⟩
      · exact ⟨⟨v, by have := u.isLt; dsimp only at h; omega⟩,
          Sym2.eq_iff.2 (.inl ⟨Fin.ext h, Fin.ext rfl⟩)⟩
    have hj : ({e | s(e.1.succ, e.1.castSucc) = s(j.succ, j.castSucc)} : Finset (Fin m × Fin k)) =
        {j} ×ˢ univ := by
      ext ⟨i, a⟩
      simp only [mem_filter_univ, Sym2.eq_iff, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc,
        mem_product, mem_singleton, mem_univ, and_true]
      omega
    rw [hj, card_product, card_singleton, one_mul, card_univ, Fintype.card_fin]

/-- The multigraph of the grid of four unit squares has four spanning trees. -/
example : Nat.card (ofEnds (fun e : Fin 2 × Fin 2 => e.1.succ) fun e => e.1.castSucc).SpanningTree =
    4 :=
  card_spanningTree_multiplePath 2 2

end TauCeti.Examples.SerreMergeParallel
