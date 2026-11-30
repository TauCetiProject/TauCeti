/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Simplification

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
  (show (bouquet () (Set.univ : Set Unit)).IsLink () () () by simp).toWalk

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
    have hp' : p.edges.length = 1 := by simp [hp]
    have hedges : p.edges = [()] := by
      simpa using List.eq_cons_of_length_one hp'
    simpa [loopWalk] using hedges

/-- The unique length-one walk around a loop is a cycle. -/
example : loopWalk.IsCycle := by
  simp [loopWalk]

/-! ### Two parallel edges -/

/-- The closed walk that goes from `false` to `true` along the edge `false` and returns along the
distinct edge `true`. -/
def parallelCycle : (banana false true (Set.univ : Set Bool)).Walk false false :=
  .cons false (show (banana false true (Set.univ : Set Bool)).IsLink false false true by simp)
    (.cons true
      (show (banana false true (Set.univ : Set Bool)).IsLink true true false by simp) .nil)

/-- The closed walk that traverses the edge `false` in both directions. -/
def repeatedEdgeWalk : (banana false true (Set.univ : Set Bool)).Walk false false :=
  .cons false (show (banana false true (Set.univ : Set Bool)).IsLink false false true by simp)
    (.cons false
      (show (banana false true (Set.univ : Set Bool)).IsLink false true false by simp) .nil)

/-- The walk on the two distinct parallel edges has length two. -/
example : parallelCycle.length = 2 := by
  simp [parallelCycle]

/-- The two distinct parallel edges form a cycle. -/
example : parallelCycle.IsCycle := by
  simp [Graph.Walk.isCycle_def, parallelCycle]

/-- Traversing one parallel edge out and back also has length two. -/
example : repeatedEdgeWalk.length = 2 := by
  simp [repeatedEdgeWalk]

/-- Traversing one edge in both directions is not a cycle because its edge identity repeats. -/
example : ¬repeatedEdgeWalk.IsCycle := by
  simp [Graph.Walk.isCycle_def, repeatedEdgeWalk]

/-- The closed walk in the simplification with the common vertex sequence of `parallelCycle` and
`repeatedEdgeWalk`. -/
def simplifiedClosedWalk :
    (banana false true (Set.univ : Set Bool)).toSimpleGraph.Walk
      ⟨false, by simp⟩ ⟨false, by simp⟩ :=
  .cons (show (banana false true (Set.univ : Set Bool)).toSimpleGraph.Adj
      ⟨false, by simp⟩ ⟨true, by simp⟩ by simp)
    (.cons (show (banana false true (Set.univ : Set Bool)).toSimpleGraph.Adj
      ⟨true, by simp⟩ ⟨false, by simp⟩ by simp) .nil)

/-- Simplification forgets the parallel-edge choice: both multigraph walks have the same vertex
sequence as `simplifiedClosedWalk`. -/
example :
    simplifiedClosedWalk.support.unattach = parallelCycle.support ∧
      simplifiedClosedWalk.support.unattach = repeatedEdgeWalk.support := by
  simp [simplifiedClosedWalk, parallelCycle, repeatedEdgeWalk]

/-- The simplified closed walk is not a cycle, since it traverses its single simple edge twice. -/
example : ¬simplifiedClosedWalk.IsCycle := by
  simp [SimpleGraph.Walk.isCycle_def, simplifiedClosedWalk]

/-- No cycle in the simplification has the vertex sequence of the parallel-edge cycle. -/
theorem not_exists_isCycle_support_eq_parallelCycle :
    ¬∃ p : (banana false true (Set.univ : Set Bool)).toSimpleGraph.Walk
        ⟨false, by simp⟩ ⟨false, by simp⟩,
      p.IsCycle ∧ p.support.unattach = parallelCycle.support := by
  rintro ⟨p, hp, hsupp⟩
  have hsupp' : p.support.unattach = simplifiedClosedWalk.support.unattach :=
    hsupp.trans (by simp [simplifiedClosedWalk, parallelCycle])
  have hp_eq : p = simplifiedClosedWalk := by
    apply SimpleGraph.Walk.ext_support
    apply List.map_injective_iff.mpr Subtype.val_injective
    simpa only [List.unattach] using hsupp'
  have : ¬simplifiedClosedWalk.IsCycle := by
    simp [SimpleGraph.Walk.isCycle_def, simplifiedClosedWalk]
  exact this (hp_eq ▸ hp)

end TauCeti.Examples.MultigraphWalk
