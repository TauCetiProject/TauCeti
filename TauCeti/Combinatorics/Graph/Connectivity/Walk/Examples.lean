/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph

/-!
# Basic multigraph walk examples

These examples exercise the edge-identity conventions for `Graph.Walk`. A loop has a unique
length-one traversal, two distinct parallel edges form a two-edge cycle, and traversing one edge
out and back is not a cycle. The two parallel-edge walks have the same vertex sequence after
simplification, where the resulting closed walk is not a simple-graph cycle.
-/

public section

open Set

namespace TauCeti.Examples.MultigraphWalk

open Graph

/-! ### A single loop -/

/-- The unique length-one traversal of the graph with one vertex and one loop. -/
def loopWalk : (bouquet () (Set.univ : Set Unit)).Walk () () :=
  have h : (bouquet () (Set.univ : Set Unit)).IsLink () () () := by simp
  h.toWalk

/-- A walk in the one-loop graph is its distinguished loop traversal exactly when it has length
one. -/
theorem eq_loopWalk_iff_length_eq_one
    (p : (bouquet () (Set.univ : Set Unit)).Walk () ()) :
    p = loopWalk ↔ p.length = 1 := by
  constructor
  · rintro rfl
    simp [loopWalk]
  · intro hp
    apply Graph.Walk.ext_edges
    apply List.length_injective
    simp [loopWalk, hp]

/-- The distinguished loop walk has length one. -/
@[simp]
theorem loopWalk_length : loopWalk.length = 1 :=
  (eq_loopWalk_iff_length_eq_one loopWalk).mp rfl

/-- The unique length-one walk around a loop is a cycle. -/
@[simp]
theorem isCycle_loopWalk : loopWalk.IsCycle := by
  simp [loopWalk]

/-! ### Two parallel edges -/

/-- The closed walk that goes from `false` to `true` along the edge `false` and returns along the
distinct edge `true`. -/
def parallelCycle : (banana false true (Set.univ : Set Bool)).Walk false false :=
  .cons (y := true) false (by simp) (.cons (y := false) true (by simp) .nil)

/-- The closed walk that traverses the edge `false` in both directions. -/
def repeatedEdgeWalk : (banana false true (Set.univ : Set Bool)).Walk false false :=
  .cons (y := true) false (by simp) (.cons (y := false) false (by simp) .nil)

/-- The walk on the two distinct parallel edges has length two. -/
@[simp]
theorem parallelCycle_length : parallelCycle.length = 2 := by
  simp [parallelCycle]

/-- The two distinct parallel edges form a cycle. -/
@[simp]
theorem isCycle_parallelCycle : parallelCycle.IsCycle := by
  simp [Graph.Walk.isCycle_def, parallelCycle]

/-- Traversing one parallel edge out and back also has length two. -/
@[simp]
theorem repeatedEdgeWalk_length : repeatedEdgeWalk.length = 2 := by
  simp [repeatedEdgeWalk]

/-- Traversing one edge in both directions is not a cycle because its edge identity repeats. -/
@[simp]
theorem not_isCycle_repeatedEdgeWalk : ¬repeatedEdgeWalk.IsCycle := by
  simp [Graph.Walk.isCycle_def, repeatedEdgeWalk]

/-- The closed walk in the simplification with the common vertex sequence of `parallelCycle` and
`repeatedEdgeWalk`. -/
def simplifiedClosedWalk :
    (banana false true (Set.univ : Set Bool)).toSimpleGraph.Walk
      ⟨false, by simp⟩ ⟨false, by simp⟩ :=
  .cons (v := ⟨true, by simp⟩) (by simp) (.cons (v := ⟨false, by simp⟩) (by simp) .nil)

/-- Simplification gives `parallelCycle` the vertex sequence of `simplifiedClosedWalk`. -/
theorem simplifiedClosedWalk_support_unattach_eq_parallelCycle_support :
    simplifiedClosedWalk.support.unattach = parallelCycle.support := by
  simp [simplifiedClosedWalk, parallelCycle]

/-- Simplification gives `repeatedEdgeWalk` the vertex sequence of `simplifiedClosedWalk`. -/
theorem simplifiedClosedWalk_support_unattach_eq_repeatedEdgeWalk_support :
    simplifiedClosedWalk.support.unattach = repeatedEdgeWalk.support := by
  simp [simplifiedClosedWalk, repeatedEdgeWalk]

/-- The simplified closed walk is not a cycle, since its source walk has length less than three. -/
@[simp]
theorem not_isCycle_simplifiedClosedWalk : ¬simplifiedClosedWalk.IsCycle := by
  intro hcycle
  have hlength := simplifiedClosedWalk.length_eq_of_support_unattach_eq parallelCycle
    simplifiedClosedWalk_support_unattach_eq_parallelCycle_support
  simp at hlength
  have hthree := hcycle.three_le_length
  omega

/-- No cycle in the simplification has the vertex sequence of the parallel-edge cycle. -/
theorem not_exists_isCycle_support_eq_parallelCycle_support :
    ¬∃ p : (banana false true (Set.univ : Set Bool)).toSimpleGraph.Walk
        ⟨false, by simp⟩ ⟨false, by simp⟩,
      p.IsCycle ∧ p.support.unattach = parallelCycle.support := by
  rintro ⟨p, hp, hsupp⟩
  have hlength := p.length_eq_of_support_unattach_eq parallelCycle hsupp
  simp at hlength
  have hthree := hp.three_le_length
  omega

end TauCeti.Examples.MultigraphWalk
