/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Simplification

/-!
# Checks for edge-labelled multigraph walks

This file checks the two smallest examples that distinguish edge-labelled multigraph walks from
walks in simple graphs. A loop gives a unique one-edge closed walk, which is a cycle. Two parallel
edges give a two-edge cycle, whereas traversing the same edge in both directions is not a cycle.
After forgetting edge identities, the corresponding simplified walk traverses one simple edge
twice and is not a cycle.
-/

public section

open scoped Graph Sym2

namespace TauCeti.Examples.MultigraphWalk

open Graph

/-! ## A single loop -/

/-- The graph with one vertex and one loop. -/
abbrev oneLoop : Graph (Fin 1) (Fin 1) :=
  bouquet 0 Set.univ

private theorem loopLink : oneLoop.IsLink 0 0 0 := by
  simp [oneLoop]

/-- The one-step traversal of the unique loop. -/
def loopWalk : oneLoop.Walk 0 0 :=
  loopLink.toWalk

@[simp]
theorem loopWalk_length : loopWalk.length = 1 := by
  simp [loopWalk]

/-- The unique loop traversal is a cycle. -/
theorem loopWalk_isCycle : loopWalk.IsCycle := by
  simp [loopWalk]

/-- Every length-one closed walk in `oneLoop` is the loop traversal. -/
theorem eq_loopWalk_of_length_eq_one (p : oneLoop.Walk 0 0) (hp : p.length = 1) :
    p = loopWalk := by
  cases p with
  | nil => simp at hp
  | cons e h p =>
      have hp_nil : p.Nil := Graph.Walk.length_eq_zero_iff.mp (by simpa using hp)
      obtain rfl := hp_nil.eq
      have hp_eq : p = .nil := hp_nil.eq_nil
      subst p
      have he : e = 0 := Subsingleton.elim _ _
      subst e
      apply Graph.Walk.ext_edges
      simp [loopWalk]

/-- There is exactly one length-one closed walk in `oneLoop`. -/
theorem existsUnique_length_one_walk :
    ∃! p : oneLoop.Walk 0 0, p.length = 1 := by
  refine ⟨loopWalk, loopWalk_length, ?_⟩
  intro p hp
  exact eq_loopWalk_of_length_eq_one p hp

/-! ## Two parallel edges -/

/-- The graph with two vertices and two distinct parallel edges. -/
abbrev twoParallel : Graph (Fin 2) (Fin 2) :=
  banana 0 1 Set.univ

private theorem firstForward : twoParallel.IsLink 0 0 1 := by
  simp [twoParallel]

private theorem firstBackward : twoParallel.IsLink 0 1 0 :=
  firstForward.symm

private theorem secondBackward : twoParallel.IsLink 1 1 0 := by
  simp [twoParallel]

/-- The closed walk that uses each of the two parallel edges once. -/
def parallelCycle : twoParallel.Walk 0 0 :=
  .cons 0 firstForward secondBackward.toWalk

/-- The closed walk that traverses the edge `0` in both directions. -/
def repeatedEdgeWalk : twoParallel.Walk 0 0 :=
  .cons 0 firstForward firstBackward.toWalk

@[simp]
theorem parallelCycle_edges : parallelCycle.edges = [0, 1] := by
  simp [parallelCycle]

@[simp]
theorem parallelCycle_support : parallelCycle.support = [0, 1, 0] := by
  simp [parallelCycle]

@[simp]
theorem parallelCycle_length : parallelCycle.length = 2 := by
  simp [parallelCycle]

/-- Distinct parallel edges form a cycle of length two. -/
theorem parallelCycle_isCycle : parallelCycle.IsCycle := by
  simp [parallelCycle]

@[simp]
theorem repeatedEdgeWalk_edges : repeatedEdgeWalk.edges = [0, 0] := by
  simp [repeatedEdgeWalk]

@[simp]
theorem repeatedEdgeWalk_length : repeatedEdgeWalk.length = 2 := by
  simp [repeatedEdgeWalk]

/-- Traversing one edge in both directions is not a cycle because the edge identity repeats. -/
theorem repeatedEdgeWalk_not_isCycle : ¬ repeatedEdgeWalk.IsCycle := by
  simp [repeatedEdgeWalk]

/-- The left endpoint of the two-parallel-edge example, as an actual vertex. -/
abbrev parallelLeft : V(twoParallel) :=
  ⟨0, by simp [twoParallel]⟩

/-- The right endpoint of the two-parallel-edge example, as an actual vertex. -/
abbrev parallelRight : V(twoParallel) :=
  ⟨1, by simp [twoParallel]⟩

/-- The walk in the simplification with the same vertex sequence as `parallelCycle`. -/
def simplifiedParallelWalk :
    twoParallel.toSimpleGraph.Walk parallelLeft parallelLeft :=
  let h : twoParallel.toSimpleGraph.Adj parallelLeft parallelRight :=
    firstForward.toSimpleGraph_adj (by simp)
  .cons h h.symm.toWalk

@[simp]
theorem simplifiedParallelWalk_support :
    simplifiedParallelWalk.support.unattach = parallelCycle.support := by
  simp [simplifiedParallelWalk, parallelLeft, parallelRight]

@[simp]
theorem simplifiedParallelWalk_edges :
    simplifiedParallelWalk.edges =
      [s(parallelLeft, parallelRight), s(parallelLeft, parallelRight)] := by
  simp [simplifiedParallelWalk, Sym2.eq_swap]

@[simp]
theorem simplifiedParallelWalk_length : simplifiedParallelWalk.length = 2 := by
  simp [simplifiedParallelWalk]

/-- After simplification, the two distinct parallel edges become one edge traversed twice, so the
resulting walk is not a simple-graph cycle. -/
theorem simplifiedParallelWalk_not_isCycle : ¬ simplifiedParallelWalk.IsCycle := by
  simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def,
    simplifiedParallelWalk]

end TauCeti.Examples.MultigraphWalk
