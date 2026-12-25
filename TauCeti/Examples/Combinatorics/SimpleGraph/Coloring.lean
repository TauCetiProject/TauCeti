/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Coloring.Orientation
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph.Orientation

/-!
# Longest directed paths in graph orientations

A path has no repeated vertices. For a quiver on at most four vertices, testing tuples
of distinct vertices for successive arrows gives the maximum number of vertices on a path,
with zero for the empty quiver. This applies in particular to every orientation of a graph
on at most four vertices.

Every orientation of the triangle has a longest path of two arcs, even though the cyclic
orientation also has a nontrivial closed walk. The cyclically oriented pentagon has a path
through all five vertices. Orienting it from lower to higher colour using three ordered
colours gives longest paths on three vertices.
-/

public section

open SimpleGraph TauCeti.DoubledQuiver

namespace TauCeti.Quiver

/-- In a quiver on at most four vertices, the largest number of vertices on a path without
repetitions is the size of the longest tuple of distinct vertices joined by successive arrows.
The maximum is taken to be zero for the empty quiver. -/
theorem isGreatest_nodupPathVertexCounts_of_card_le_four {V : Type*} [_root_.Quiver V] [Fintype V]
    [Decidable (∃ a b c d : V, [a, b, c, d].Nodup ∧
      [a, b, c, d].IsChain (fun x y ↦ Nonempty (x ⟶ y)))]
    [Decidable (∃ a b c : V, [a, b, c].Nodup ∧
      [a, b, c].IsChain (fun x y ↦ Nonempty (x ⟶ y)))]
    [Decidable (∃ a b : V, [a, b].Nodup ∧
      [a, b].IsChain (fun x y ↦ Nonempty (x ⟶ y)))]
    [Decidable (Nonempty V)]
    (hV : Fintype.card V ≤ 4) :
    IsGreatest (nodupPathVertexCounts V)
      (if ∃ a b c d : V, [a, b, c, d].Nodup ∧
          [a, b, c, d].IsChain (fun x y ↦ Nonempty (x ⟶ y)) then 4
       else if ∃ a b c : V, [a, b, c].Nodup ∧
          [a, b, c].IsChain (fun x y ↦ Nonempty (x ⟶ y)) then 3
       else if ∃ a b : V, [a, b].Nodup ∧
          [a, b].IsChain (fun x y ↦ Nonempty (x ⟶ y)) then 2
       else if Nonempty V then 1 else 0) := by
  classical
  simpa [Nat.findGreatest, List.length_eq_four, List.length_eq_three, List.length_eq_two,
    List.length_eq_one_iff] using
    isGreatest_nodupPathVertexCounts_of_card_le hV

end TauCeti.Quiver

namespace TauCeti.DoubledQuiver.Orientation

/-- Every orientation of a triangle has a longest directed path without repeated vertices
of length two arcs. -/
theorem isGreatest_nodupPathLengths_cycleGraph_three (o : Orientation (cycleGraph 3)) :
    IsGreatest (TauCeti.Quiver.nodupPathLengths (OrientedQuiver _ o)) 2 := by
  revert o
  rw [cycleGraph_three_eq_top]
  exact fun o ↦ o.isGreatest_nodupPathLengths_top (by simp)

end TauCeti.DoubledQuiver.Orientation

namespace TauCeti.ColoringExample

open TauCeti.DoubledQuiver.Orientation

/-- The cyclically oriented pentagon has a path visiting all five vertices in order. -/
theorem exists_path_cyclicOrientation_cycleGraph_five :
    ∃ p : Quiver.Path (OrientedQuiver.vertex _ (cyclicOrientation 2) 0)
        (OrientedQuiver.vertex _ (cyclicOrientation 2) 4),
      p.vertices = List.ofFn (OrientedQuiver.vertex _ (cyclicOrientation 2)) ∧
        p.vertices.Nodup :=
  exists_path_cyclicOrientation 2

/-- The cyclic orientation of the triangle is not acyclic. -/
theorem not_isAcyclic_cyclicOrientation_cycleGraph_three :
    ¬TauCeti.Quiver.IsAcyclic (OrientedQuiver (cycleGraph 3) (cyclicOrientation 0)) :=
  not_isAcyclic_cyclicOrientation 0

end TauCeti.ColoringExample

namespace SimpleGraph.Coloring

/-- In the pentagon oriented from lower to higher colour using at most three linearly
ordered colours, the longest directed paths without repeated vertices have two arcs. -/
theorem isGreatest_nodupPathLengths_orientation_cycleGraph_five
    {α : Type*} [LinearOrder α] [Fintype α] (C : (cycleGraph 5).Coloring α)
    (hα : Fintype.card α ≤ 3 := by simp) :
    IsGreatest (TauCeti.Quiver.nodupPathLengths (OrientedQuiver _ C.orientation)) 2 :=
  C.isGreatest_nodupPathLengths_orientation_cycleGraph_of_odd (by decide) (by decide) hα

end SimpleGraph.Coloring
