/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.CutCapacity
public import TauCeti.Combinatorics.Graph.Connectivity.Ear.OfSimpleGraph.Open
public import TauCeti.Combinatorics.Graph.Orientation.StronglyConnected
public import TauCeti.Examples.Combinatorics.Graph.EarDecomposition
public import TauCeti.Examples.Combinatorics.SimpleGraph.EarDecomposition
import Mathlib.Tactic.FinCases

/-!
# Worked examples of ear decompositions, strong orientations, and `st`-numberings

This file completes the Layer 7 worked examples by building directly on the shared graph and
ear-decomposition witnesses in `TauCeti.Examples.GraphEar`, `TauCeti.Examples.MultigraphWalk`,
`TauCeti.Examples.IndegreeOrientation`, `TauCeti.Examples.DiamondEar`, and
`TauCeti.STNumberingExample`:

1. **Two vertices joined by two parallel edges** (`IndegreeOrientation.twoParallel`): contrasts
   with its simplification by ruling out `2`-edge-connectivity and strongly connected orientations
   in both the dart-orientation and multigraph-orientation senses.
2. **One vertex with one loop** (`IndegreeOrientation.oneLoop`): verifies zero weighted capacity
   on every cut and strong connectivity of `IndegreeOrientation.oneLoopOrientation`.
3. **The diamond graph** (`STNumberingExample.diamond`, the four-cycle `0–1–2–3–0` with chord
   `s(0, 2)`): transports the two simple-graph open ear decompositions from
   `TauCeti.Examples.DiamondEar` to `Graph.ofSimpleGraph diamond` via
   `SimpleGraph.earDecompositionTopEquivOfSimpleGraph`, deduces `2`-vertex-connectivity, and
   transports `STNumberingExample.diamondCycleST` along `Equiv.swap (1 : Fin 4) 3` to obtain the
   `st`-numbering `0 ↦ 0, 3 ↦ 1, 2 ↦ 2, 1 ↦ 3` for the edge `0–1`, its acyclic bipolar orientation
   with explicit dart directions, and the obstruction ruling out `2 ↦ 1, 3 ↦ 2`.
-/

public section

open Finset Set TauCeti.Examples.DiamondEar TauCeti.Examples.GraphEar
  TauCeti.Examples.IndegreeOrientation TauCeti.STNumberingExample
open scoped Graph

namespace TauCeti.Examples.Ear

open Graph

/-! ### Two vertices joined by two parallel edges -/

/-- The simplification of `twoParallel` is not `2`-edge-connected. -/
theorem not_isEdgeConnected_two_toSimpleGraph_twoParallel :
    ¬ twoParallel.toSimpleGraph.IsEdgeConnected 2 := by
  rw [SimpleGraph.isEdgeConnected_iff_le_edgeConnectivity,
    edgeConnectivity_toSimpleGraph_twoParallel]
  norm_num

/-- The simplification of `twoParallel`, viewed as a multigraph, is not `2`-edge-connected. -/
theorem not_isEdgeConnected_two_ofSimpleGraph_twoParallel :
    ¬ (Graph.ofSimpleGraph twoParallel.toSimpleGraph).IsEdgeConnected 2 := by
  rw [Graph.isEdgeConnected_ofSimpleGraph_iff]
  exact not_isEdgeConnected_two_toSimpleGraph_twoParallel

/-- The simplification of `twoParallel` admits no strongly connected dart orientation. -/
theorem not_exists_isStronglyConnected_doubledQuiverOrientation_twoParallel :
    ¬ ∃ o : TauCeti.DoubledQuiver.Orientation twoParallel.toSimpleGraph,
      Quiver.IsStronglyConnected
        (TauCeti.DoubledQuiver.OrientedQuiver twoParallel.toSimpleGraph o) := by
  rw [SimpleGraph.exists_stronglyConnected_orientation_iff]
  exact not_isEdgeConnected_two_toSimpleGraph_twoParallel

/-- The simplification of `twoParallel`, viewed as a multigraph, admits no strongly connected
multigraph orientation. -/
theorem not_exists_isStronglyConnected_orientation_ofSimpleGraph_twoParallel :
    ¬ ∃ o : (Graph.ofSimpleGraph twoParallel.toSimpleGraph).Orientation,
      @Quiver.IsStronglyConnected V(Graph.ofSimpleGraph twoParallel.toSimpleGraph) ⟨o.Hom⟩ := by
  rw [Graph.exists_stronglyConnected_orientation_iff]
  exact not_isEdgeConnected_two_ofSimpleGraph_twoParallel

/-! ### One vertex with one loop -/

/-- The finite vertex type of `oneLoop`. -/
noncomputable local instance : Fintype V(oneLoop) := Fintype.ofFinite _

/-- The finite edge type of `oneLoop`. -/
noncomputable local instance : Fintype E(oneLoop) := Fintype.ofFinite _

/-- A loop contributes zero to the weighted capacity of every cut, regardless of its weight. -/
theorem edgeCutCapacity_oneLoop {K : Type*} [AddCommMonoid K] (c : E(oneLoop) → K)
    (S : Finset V(oneLoop)) : oneLoop.edgeCutCapacity c S = 0 := by
  classical
  simp [edgeCutCapacity_def, edgeCut_oneLoop]

/-- The unique orientation of `oneLoop` is strongly connected. -/
theorem isStronglyConnected_oneLoopOrientation :
    @Quiver.IsStronglyConnected V(oneLoop) ⟨oneLoopOrientation.Hom⟩ := by
  let _ : Quiver V(oneLoop) := ⟨oneLoopOrientation.Hom⟩
  intro x y
  have hxy : x = y := Subsingleton.elim x y
  subst hxy
  exact ⟨Quiver.Path.nil⟩

/-! ### The four-cycle with a chord (`diamond`) -/

/-- The multigraph associated to `diamond`. -/
abbrev diamondGraph : Graph (Fin 4) (Sym2 (Fin 4)) :=
  Graph.ofSimpleGraph diamond

/-- An open ear decomposition of `diamondGraph` starting from the outer four-cycle and adding the
chord `0–2`, transported from `diamondFourCycleEarDecomposition`. -/
def diamondFourCycleGraphEarDecomposition : diamondGraph.EarDecomposition diamondGraph :=
  diamond.earDecompositionTopEquivOfSimpleGraph diamondFourCycleEarDecomposition

/-- `diamondFourCycleGraphEarDecomposition` adds one ear to the four-cycle. -/
@[simp]
theorem length_diamondFourCycleGraphEarDecomposition :
    diamondFourCycleGraphEarDecomposition.length = 1 := by
  rw [diamondFourCycleGraphEarDecomposition,
    SimpleGraph.earDecompositionTopEquivOfSimpleGraph_apply, Graph.EarDecomposition.length_copy,
    SimpleGraph.EarDecomposition.length_toGraph, length_diamondFourCycleEarDecomposition]

/-- `diamondFourCycleGraphEarDecomposition` starts at the outer four-cycle. -/
theorem initial_diamondFourCycleGraphEarDecomposition :
    diamondFourCycleGraphEarDecomposition.initial = diamondFourCycleWalk.toSubgraph.toGraph := by
  rw [diamondFourCycleGraphEarDecomposition,
    SimpleGraph.earDecompositionTopEquivOfSimpleGraph_apply, Graph.EarDecomposition.initial_copy,
    SimpleGraph.EarDecomposition.initial_toGraph, initial_diamondFourCycleEarDecomposition]

/-- `diamondFourCycleGraphEarDecomposition` is an open ear decomposition. -/
theorem isOpen_diamondFourCycleGraphEarDecomposition :
    diamondFourCycleGraphEarDecomposition.IsOpen := by
  rw [diamondFourCycleGraphEarDecomposition,
    SimpleGraph.earDecompositionTopEquivOfSimpleGraph_apply, Graph.EarDecomposition.isOpen_copy,
    SimpleGraph.EarDecomposition.isOpen_toGraph]
  exact isOpen_diamondFourCycleEarDecomposition

/-- An open ear decomposition of `diamondGraph` starting from the triangle `0–1–2–0` and adding
the open ear `0–3–2`, transported from `diamondTriangleEarDecomposition`. -/
def diamondTriangleGraphEarDecomposition : diamondGraph.EarDecomposition diamondGraph :=
  diamond.earDecompositionTopEquivOfSimpleGraph diamondTriangleEarDecomposition

/-- `diamondTriangleGraphEarDecomposition` adds one ear to the triangle. -/
@[simp]
theorem length_diamondTriangleGraphEarDecomposition :
    diamondTriangleGraphEarDecomposition.length = 1 := by
  rw [diamondTriangleGraphEarDecomposition,
    SimpleGraph.earDecompositionTopEquivOfSimpleGraph_apply, Graph.EarDecomposition.length_copy,
    SimpleGraph.EarDecomposition.length_toGraph, length_diamondTriangleEarDecomposition]

/-- `diamondTriangleGraphEarDecomposition` starts at the triangle `0–1–2–0`. -/
theorem initial_diamondTriangleGraphEarDecomposition :
    diamondTriangleGraphEarDecomposition.initial = diamondTriangleWalk.toSubgraph.toGraph := by
  rw [diamondTriangleGraphEarDecomposition,
    SimpleGraph.earDecompositionTopEquivOfSimpleGraph_apply, Graph.EarDecomposition.initial_copy,
    SimpleGraph.EarDecomposition.initial_toGraph, initial_diamondTriangleEarDecomposition]

/-- `diamondTriangleGraphEarDecomposition` is an open ear decomposition. -/
theorem isOpen_diamondTriangleGraphEarDecomposition :
    diamondTriangleGraphEarDecomposition.IsOpen := by
  rw [diamondTriangleGraphEarDecomposition,
    SimpleGraph.earDecompositionTopEquivOfSimpleGraph_apply, Graph.EarDecomposition.isOpen_copy,
    SimpleGraph.EarDecomposition.isOpen_toGraph]
  exact isOpen_diamondTriangleEarDecomposition

/-- `diamond` is `2`-vertex-connected, witnessed by `diamondFourCycleGraphEarDecomposition`. -/
theorem isVertexConnected_two_diamond : diamond.IsVertexConnected 2 :=
  (SimpleGraph.isVertexConnected_two_iff_exists_isOpen_earDecomposition_ofSimpleGraph
    diamond).2 ⟨diamondFourCycleGraphEarDecomposition,
      isOpen_diamondFourCycleGraphEarDecomposition⟩

/-- The graph automorphism of `diamond` swapping vertices `1` and `3` while fixing `0` and `2`. -/
def diamondSwapAut : diamond ≃g diamond where
  toEquiv := Equiv.swap (1 : Fin 4) 3
  map_rel_iff' {u v} := by
    simp only [diamond, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj]
    fin_cases u <;> fin_cases v <;> decide

/-- The `st`-numbering `0 ↦ 0, 3 ↦ 1, 2 ↦ 2, 1 ↦ 3` of `diamond` for the edge `0–1`, obtained by
transporting `diamondCycleST` along `diamondSwapAut`. -/
def diamondSTNumbering : diamond.STNumbering 0 1 :=
  diamondCycleST.map diamondSwapAut

/-- No `st`-numbering of `diamond` for the edge `0–1` assigns `2 ↦ 1` and `3 ↦ 2`, because both
neighbours `0` and `2` of `3` would receive smaller numbers. -/
theorem not_exists_stNumbering_diamond_swapped :
    ¬ ∃ n : diamond.STNumbering 0 1,
      (n.numbering 2).val = 1 ∧ (n.numbering 3).val = 2 := by
  rintro ⟨n, h2, h3⟩
  obtain ⟨w, hadj, hlt⟩ := n.higher_neighbor (v := 3) (by decide) (by decide)
  have hlt' : 2 < (n.numbering w).val := by
    rw [← h3]
    exact Fin.lt_def.1 hlt
  fin_cases w
  · exact (not_lt_of_ge (by simp [n.val_numbering_source])) hlt'
  · simp [diamond, SimpleGraph.deleteEdges_adj] at hadj
  · dsimp only [Fin.isValue] at hlt'
    rw [show (⟨2, _⟩ : Fin 4) = 2 from rfl, h2] at hlt'
    omega
  · simp at hadj

/-- `diamond` is preconnected. -/
private theorem preconnected_diamond : diamond.Preconnected :=
  diamondSTNumbering.preconnected_of_adj (by simp [diamond, SimpleGraph.deleteEdges_adj])

/-- The orientation of `diamond` induced by `diamondSTNumbering` is acyclic. -/
theorem isAcyclic_diamondSTOrientation :
    TauCeti.Quiver.IsAcyclic
      (TauCeti.DoubledQuiver.OrientedQuiver diamond diamondSTNumbering.toOrientation) :=
  diamondSTNumbering.isAcyclic_toOrientation

/-- Vertex `0` is the unique source of the orientation induced by `diamondSTNumbering`. -/
theorem isSource_diamondSTOrientation_iff
    {x : TauCeti.DoubledQuiver.OrientedQuiver diamond diamondSTNumbering.toOrientation} :
    TauCeti.Quiver.IsSource x ↔
      x = TauCeti.DoubledQuiver.OrientedQuiver.vertex diamond
        diamondSTNumbering.toOrientation 0 :=
  diamondSTNumbering.isSource_iff preconnected_diamond

/-- Vertex `1` is the unique sink of the orientation induced by `diamondSTNumbering`. -/
theorem isSink_diamondSTOrientation_iff
    {x : TauCeti.DoubledQuiver.OrientedQuiver diamond diamondSTNumbering.toOrientation} :
    TauCeti.Quiver.IsSink x ↔
      x = TauCeti.DoubledQuiver.OrientedQuiver.vertex diamond
        diamondSTNumbering.toOrientation 1 :=
  diamondSTNumbering.isSink_iff preconnected_diamond

/-- Every vertex is reachable from `0` in the orientation induced by `diamondSTNumbering`. -/
theorem nonempty_path_from_source_diamondSTOrientation
    (x : TauCeti.DoubledQuiver.OrientedQuiver diamond diamondSTNumbering.toOrientation) :
    Nonempty (Quiver.Path
      (TauCeti.DoubledQuiver.OrientedQuiver.vertex diamond
        diamondSTNumbering.toOrientation 0) x) :=
  diamondSTNumbering.nonempty_path_from_source preconnected_diamond x

/-- Every vertex reaches `1` in the orientation induced by `diamondSTNumbering`. -/
theorem nonempty_path_to_sink_diamondSTOrientation
    (x : TauCeti.DoubledQuiver.OrientedQuiver diamond diamondSTNumbering.toOrientation) :
    Nonempty (Quiver.Path x
      (TauCeti.DoubledQuiver.OrientedQuiver.vertex diamond
        diamondSTNumbering.toOrientation 1)) :=
  diamondSTNumbering.nonempty_path_to_sink preconnected_diamond x

/-- In the orientation induced by `diamondSTNumbering`, every dart points from a lower-numbered to
a higher-numbered endpoint: explicitly `0 → 3 → 2 → 1`, `0 → 2`, and `0 → 1`. -/
theorem mem_diamondSTOrientation_iff (u v : Fin 4) (h : diamond.Adj u v) :
    (⟨(u, v), h⟩ : diamond.Dart) ∈ diamondSTNumbering.toOrientation ↔
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 1) := by
  have hval : ∀ w : Fin 4, (diamondCycleST.numbering w).val = w.val := by
    have h0 : (diamondCycleST.numbering 0).val = 0 := diamondCycleST.val_numbering_source
    have h3 : (diamondCycleST.numbering 3).val = 3 := by
      simp [diamondCycleST.val_numbering_sink]
    have h1_lt_2 : (diamondCycleST.numbering 1).val < (diamondCycleST.numbering 2).val := by
      obtain ⟨w, hadj, hlt⟩ := diamondCycleST.higher_neighbor (v := 1) (by decide) (by decide)
      have hne : w ≠ 3 := by
        intro hw; subst hw; simp [diamond, SimpleGraph.deleteEdges_adj] at hadj
      fin_cases w
      · change (diamondCycleST.numbering 1).val < (diamondCycleST.numbering 0).val at hlt
        omega
      · exact (hadj.ne rfl).elim
      · exact Fin.lt_def.1 hlt
      · exact (hne rfl).elim
    have hinj := diamondCycleST.numbering.injective
    have h1_pos : 0 < (diamondCycleST.numbering 1).val := by
      by_contra hle
      have := hinj (Fin.ext (show (diamondCycleST.numbering 1).val =
          (diamondCycleST.numbering 0).val by omega))
      exact (by decide : (1 : Fin 4) ≠ 0) this
    have h2_lt3 : (diamondCycleST.numbering 2).val < 3 := by
      by_contra hge
      have hle : (diamondCycleST.numbering 2).val < 4 := by
        simpa using (diamondCycleST.numbering 2).isLt
      have := hinj (Fin.ext (show (diamondCycleST.numbering 2).val =
          (diamondCycleST.numbering 3).val by omega))
      exact (by decide : (2 : Fin 4) ≠ 3) this
    intro w
    fin_cases w
    · exact h0
    · change (diamondCycleST.numbering 1).val = 1; omega
    · change (diamondCycleST.numbering 2).val = 2; omega
    · exact h3
  rw [diamondSTNumbering.mem_toOrientation, Fin.lt_def, diamondSTNumbering,
    SimpleGraph.STNumbering.val_map_numbering, SimpleGraph.STNumbering.val_map_numbering]
  dsimp only
  rw [hval, hval]
  revert h
  fin_cases u <;> fin_cases v <;> decide

end TauCeti.Examples.Ear
