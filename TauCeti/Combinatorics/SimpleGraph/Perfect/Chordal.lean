/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Chordal.Basic
public import TauCeti.Combinatorics.SimpleGraph.Perfect.Basic

import TauCeti.Combinatorics.SimpleGraph.Chordal.Elimination.Order

/-!
# Chordal graphs are perfect

Every subgraph of a chordal graph induced on a finite set of vertices is chordal and finite, so it
has a perfect elimination ordering by the theorem of Fulkerson and Gross
(`SimpleGraph.IsChordal.exists_isPerfectEliminationOrder`). A graph with a perfect elimination
ordering can be coloured with as many colours as its clique number
(`SimpleGraph.IsPerfectEliminationOrder.colorable_cliqueNum`). Thus every chordal graph is perfect.

The converse fails: `cycleGraph 4` is perfect (`SimpleGraph.isPerfect_cycleGraph_iff`) and is not
chordal (`SimpleGraph.not_isChordal_cycleGraph`).

## Main results

* `SimpleGraph.IsChordal.isPerfect`: every chordal graph is perfect.

## References

* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer, Proposition 5.5.2,
  p. 140.
* L. Vandenberghe and M. S. Andersen, *Chordal Graphs and Semidefinite Optimization*, Foundations
  and Trends in Optimization 1 (4), 2014, Section 5.2, pp. 297-298, and Section 5.3, p. 298.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **Chordal graphs are perfect.** -/
theorem IsChordal.isPerfect (hG : G.IsChordal) : G.IsPerfect :=
  isPerfect_iff_forall_colorable.2 fun s ↦
    let ⟨_, _, hσ⟩ := (hG.induce (s : Set V)).exists_isPerfectEliminationOrder
    hσ.colorable_cliqueNum

end SimpleGraph
