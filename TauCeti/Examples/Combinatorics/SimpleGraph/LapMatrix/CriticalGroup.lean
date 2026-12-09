/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.SimpleGraph.LapMatrix.CriticalGroup

/-!
# Examples of critical groups

This file checks the order of the critical group on small graphs:

* the path graph on `n + 1` vertices is a tree, so its critical group is trivial;
* the edgeless graph on two vertices is disconnected, so its critical group is infinite and
  `Nat.card` is `0`;
* on the empty vertex type the critical group has one element, while the graph has no spanning
  tree, so the hypothesis `Nonempty V` of `SimpleGraph.natCard_criticalGroup` is needed.
-/

open SimpleGraph

-- The critical group of a path, a tree, is trivial.
example (n : ℕ) : Subsingleton (pathGraph (n + 1)).criticalGroup :=
  (isTree_pathGraph_add_one n).subsingleton_criticalGroup

-- The edgeless graph on two vertices has an infinite critical group.
example : Nat.card (⊥ : SimpleGraph (Fin 2)).criticalGroup = 0 := by
  have h : ¬0 < (⊥ : SimpleGraph (Fin 2)).numSpanningTrees :=
    fun h ↦ not_connected_bot (numSpanningTrees_pos_iff.1 h)
  rw [natCard_criticalGroup]
  -- `natCard_criticalGroup` counts spanning trees with the `Fintype` instance of the edge set
  -- that `DecidableRel` gives; `convert` identifies it with the instance of `⊥`
  convert Nat.eq_zero_of_not_pos h

-- On the empty vertex type the critical group has one element and the graph has no spanning tree.
example : Nat.card (⊥ : SimpleGraph Empty).criticalGroup = 1 ∧
    (⊥ : SimpleGraph Empty).numSpanningTrees = 0 := by
  refine ⟨Nat.card_unique, ?_⟩
  rw [← Nat.le_zero, ← not_lt, numSpanningTrees_pos_iff]
  exact fun h ↦ isEmptyElim h.nonempty.some
