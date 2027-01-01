/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TauCeti.Combinatorics.Enumerative.PerfectMatching
public import TauCeti.Combinatorics.SimpleGraph.OfPerm

/-!
# Perfect matchings as simple graphs

A perfect matching `D` of `α` is a fixed-point-free involution, and the edges of its graph
`Equiv.Perm.toSimpleGraph D.val` as a permutation are its arcs. The whole graph is a perfect
matching of itself in Mathlib's sense, which makes Mathlib's theory of matchings, such as
`SimpleGraph.Subgraph.IsPerfectMatching.symmDiff_isCycles`, available for Tau Ceti's perfect
matchings.

## Main results

* `TauCeti.PerfectMatching.toSimpleGraph_adj`: a point is adjacent exactly to its partner.
* `TauCeti.PerfectMatching.isPerfectMatching_top_toSimpleGraph`: the graph of the arcs of `D` is
  a perfect matching of itself.
-/

public section

namespace TauCeti

variable {α : Type*}

namespace PerfectMatching

variable {D : PerfectMatching α} {y z : α}

/-- In the graph of the arcs of `D`, a point is adjacent exactly to its partner. This is
`Equiv.Perm.toSimpleGraph_adj` for a fixed-point-free involution. -/
theorem toSimpleGraph_adj : D.val.toSimpleGraph.Adj y z ↔ z = D.val y := by
  rw [Equiv.Perm.toSimpleGraph_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h.symm
    · exact (D.apply_eq_of_apply_eq h).symm
  · rintro rfl
    exact ⟨(D.apply_ne y).symm, .inl rfl⟩

/-- The graph of the arcs of `D` is a perfect matching of itself in Mathlib's sense. -/
theorem isPerfectMatching_top_toSimpleGraph (D : PerfectMatching α) :
    (⊤ : D.val.toSimpleGraph.Subgraph).IsPerfectMatching :=
  SimpleGraph.Subgraph.isPerfectMatching_iff.2 fun y ↦
    ⟨D.val y, SimpleGraph.Subgraph.top_adj.2 (toSimpleGraph_adj.2 rfl),
      fun _ h ↦ toSimpleGraph_adj.1 (SimpleGraph.Subgraph.top_adj.1 h)⟩

end PerfectMatching

end TauCeti
