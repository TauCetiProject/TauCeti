/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.FinCases

/-!
# Small graphs related to line graphs

This file defines `SimpleGraph.pawGraph` and `SimpleGraph.diamondGraph`, two of the exceptional
graphs (together with `K₂` and `K₄`) in Whitney's line-graph automorphism theorem, for which the
induced map `Aut G → Aut L(G)` is not bijective.

## Main definitions

* `SimpleGraph.pawGraph`: the paw graph on `Fin 4` (triangle `0, 1, 2` with pendant `2 3`).
* `SimpleGraph.diamondGraph`: the diamond graph `K₄ - e` on `Fin 4` without the edge `0 1`.
-/

public section

namespace SimpleGraph

/-- The paw: a triangle `0, 1, 2` with the pendant edge `2 3`. -/
def pawGraph : SimpleGraph (Fin 4) :=
  fromEdgeSet {s(0, 1), s(1, 2), s(0, 2), s(2, 3)}

/-- Adjacency characterization for `pawGraph`. -/
@[simp]
theorem pawGraph_adj (u v : Fin 4) :
    pawGraph.Adj u v ↔ u ≠ v ∧ (u ≠ 3 ∧ v ≠ 3 ∨ u = 2 ∧ v = 3 ∨ u = 3 ∧ v = 2) := by
  fin_cases u <;> fin_cases v <;> simp [pawGraph]

instance : DecidableRel pawGraph.Adj :=
  fun u v => decidable_of_iff' _ (pawGraph_adj u v)

/-- The diamond `K₄ - e`: the complete graph on four vertices without the edge `0 1`. -/
def diamondGraph : SimpleGraph (Fin 4) :=
  (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}

/-- Adjacency characterization for `diamondGraph`. -/
@[simp]
theorem diamondGraph_adj (u v : Fin 4) :
    diamondGraph.Adj u v ↔ u ≠ v ∧ ¬(u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0) := by
  simp [diamondGraph]

instance : DecidableRel diamondGraph.Adj :=
  fun u v => decidable_of_iff' _ (diamondGraph_adj u v)

end SimpleGraph
