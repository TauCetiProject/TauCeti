/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Combinatorics.SimpleGraph.Hasse
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.AddEdges
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Threshold

/-!
# Laplacian eigenvalues under added edges on small graphs

Monotonicity (`SimpleGraph.lapEigenvalues_le_of_le`) and interlacing
(`SimpleGraph.lapEigenvalues_le_of_add_card_sdiff_le`) of the sorted Laplacian eigenvalues under
added edges, on graphs with three vertices.

* Adding the edge `{0, 2}` to the path `0 - 1 - 2` gives the triangle: the eigenvalues go from
  `3, 1, 0` to `3, 3, 0`. The second eigenvalue rises from `1` to `3`, and the interlacing bound
  `ν₂(K₃) ≤ ν₁(P₃)` for one added edge is an equality.
* The number `r` of added edges cannot be lowered: from the graph without edges, whose eigenvalues
  are `0, 0, 0`, two added edges give the path, and `ν₂(P₃) = 1 > 0 = ν₁(⊥)`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext, 2012,
  Proposition 3.2.1 and Theorem 2.8.1.
-/

open Finset SimpleGraph

-- Adding the edge `{0, 2}` to the path `0 - 1 - 2` gives the triangle, and the eigenvalues go from
-- `3, 1, 0` to `3, 3, 0`. The second eigenvalue rises, and `ν₂(K₃) ≤ ν₁(P₃)` is an equality.
example : pathGraph 3 ≤ ⊤ ∧ #((⊤ : SimpleGraph (Fin 3)).edgeFinset \ (pathGraph 3).edgeFinset) = 1 ∧
    List.ofFn (pathGraph 3).lapEigenvalues = [3, 1, 0] ∧
    List.ofFn (⊤ : SimpleGraph (Fin 3)).lapEigenvalues = [3, 3, 0] := by
  have ht : (pathGraph 3).IsThreshold := by
    rw [show pathGraph 3 = starGraph 1 by ext a b; revert a b; decide]
    exact isThreshold_starGraph 1
  refine ⟨le_top, by decide, ?_, ?_⟩
  · rw [funext ht.lapEigenvalues_eq, List.ofFn_congr (Fintype.card_fin 3)]
    simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true, conjDegree_def]
    norm_cast
  · rw [funext isThreshold_top.lapEigenvalues_eq, List.ofFn_congr (Fintype.card_fin 3)]
    simp [List.ofFn_succ, conjDegree_def]

-- The count `r` cannot be lowered: the path adds two edges to the graph without edges, and its
-- eigenvalue at index `1` is positive because it is connected, while the graph without edges has
-- only the eigenvalue `0`. With `r = 2` the interlacing compares index `2` of the path with
-- index `0`.
example : #((pathGraph 3).edgeFinset \ (⊥ : SimpleGraph (Fin 3)).edgeFinset) = 2 ∧
    (⊥ : SimpleGraph (Fin 3)).lapEigenvalues ⟨0, by simp⟩ <
      (pathGraph 3).lapEigenvalues ⟨1, by simp⟩ ∧
    (pathGraph 3).lapEigenvalues ⟨2, by simp⟩ ≤
      (⊥ : SimpleGraph (Fin 3)).lapEigenvalues ⟨0, by simp⟩ := by
  refine ⟨by simp only [edgeFinset_bot, sdiff_empty]; decide, ?_,
    lapEigenvalues_le_of_add_card_sdiff_le (by decide)⟩
  have hc := card_connectedComponent_eq_one_iff.2 (connected_pathGraph_add_one 2)
  rw [Nat.card_eq_fintype_card] at hc
  have hpos := ((pathGraph 3).lapEigenvalues_pos_iff ⟨1, by simp⟩).2 (by simp [hc])
  rw [isThreshold_bot.lapEigenvalues_eq, conjDegree_def]
  simpa using hpos
