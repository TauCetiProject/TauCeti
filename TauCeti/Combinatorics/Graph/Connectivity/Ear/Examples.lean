/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Combinatorics.Graph.Connectivity.CutCapacity
public import TauCeti.Combinatorics.Graph.Connectivity.Ear.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Ear.OfSimpleGraph.Open
public import TauCeti.Combinatorics.Graph.Orientation.Examples
public import TauCeti.Combinatorics.Graph.Orientation.StronglyConnected
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.STNumbering
import Mathlib.Tactic.FinCases

/-!
# Worked examples of ear decompositions, strong orientations, and `st`-numberings

This file verifies the boundary and separating cases of ear decompositions, Robbins' theorem,
and `st`-numberings on three small graphs:

1. **Two vertices joined by two parallel edges** (`IndegreeOrientation.twoParallel`): it has edge
   connectivity `2`, is `2`-edge-connected, admits a two-edge cycle and a length-one vertex-started
   ear decomposition consisting of a single closed ear, and its opposite orientation
   `IndegreeOrientation.oppositeParallelOrientation` is strongly connected. By contrast, its
   simplification has edge connectivity `1`, is not `2`-edge-connected, and admits no strongly
   connected orientation (in either the multigraph or dart-orientation sense).
2. **One vertex with one loop** (`IndegreeOrientation.oneLoop`): the loop forms a one-edge cycle
   and a closed ear giving a length-one vertex-started ear decomposition, is not a bridge,
   contributes nothing to any edge cut or weighted cut capacity, and leaves the graph
   `2`-edge-connected with a strongly connected orientation.
3. **The four-cycle with a chord** (`fourCycleWithChord`, with vertices `0, 1, 2, 3` and chord
   `s(0, 2)`): it admits open ear decompositions starting both from the four-cycle (adding the
   chord as a single-edge open ear) and from the triangle `0–1–2` (adding the path `0–3–2`),
   making it `2`-vertex-connected. For the edge `0–1`, the numbering `0 ↦ 0, 3 ↦ 1, 2 ↦ 2, 1 ↦ 3`
   is an `st`-numbering whose induced orientation is acyclic with unique source `0` and unique sink
   `1`, whereas assigning `2 ↦ 1` and `3 ↦ 2` violates the `st`-numbering condition at `3`.
-/

public section

open Finset Set TauCeti.Examples.IndegreeOrientation
open scoped Graph

namespace TauCeti.Examples.Ear

open Graph

/-! ### Two vertices joined by two parallel edges -/

/-- The finite vertex type of `twoParallel`. -/
noncomputable local instance : Fintype V(twoParallel) := Fintype.ofFinite _

/-- The finite edge type of `twoParallel`. -/
noncomputable local instance : Fintype E(twoParallel) := Fintype.ofFinite _

/-- The edge labelled `false` links `false` to `true` in `twoParallel`. -/
private theorem twoParallel_isLink_false : twoParallel.IsLink false false true := by
  simp [twoParallel]

/-- The edge labelled `true` links `true` to `false` in `twoParallel`. -/
private theorem twoParallel_isLink_true : twoParallel.IsLink true true false := by
  simp [twoParallel]

/-- The two-edge closed walk `false —(false)— true —(true)— false` in `twoParallel`. -/
def twoParallelCycle : twoParallel.Walk false false :=
  Walk.cons false twoParallel_isLink_false (Walk.cons true twoParallel_isLink_true Walk.nil)

/-- `twoParallelCycle` has length `2`. -/
@[simp]
theorem length_twoParallelCycle : twoParallelCycle.length = 2 := by
  simp [twoParallelCycle]

/-- The two-edge walk using two distinct parallel edges is a cycle. -/
theorem isCycle_twoParallelCycle : twoParallelCycle.IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨by simp [twoParallelCycle], ?_, ?_⟩
  · simp [twoParallelCycle]
  · simp [twoParallelCycle]

/-- The closed walk `twoParallelCycle` traces all of `twoParallel`. -/
theorem walkGraph_twoParallelCycle : twoParallel.walkGraph twoParallelCycle = twoParallel := by
  have hle : twoParallel.walkGraph twoParallelCycle ≤ twoParallel :=
    isCycle_twoParallelCycle.walkGraph_le
  refine (Compatible.of_le_le hle le_rfl).ext ?_ ?_
  · ext x
    cases x <;> simp [twoParallelCycle, twoParallel]
  · ext e
    cases e <;> simp [twoParallelCycle, twoParallel]

/-- Viewing `twoParallelCycle` as a closed ear over the single vertex `false`. -/
def twoParallelClosedEar : twoParallel.Ear (Graph.noEdge {false} Bool) :=
  Ear.ofIsCycle twoParallelCycle isCycle_twoParallelCycle

/-- `twoParallelClosedEar` is a closed ear. -/
@[simp]
theorem kind_twoParallelClosedEar : twoParallelClosedEar.kind = .closed :=
  Ear.kind_ofIsCycle twoParallelCycle isCycle_twoParallelCycle

/-- `twoParallelClosedEar` traverses two edges. -/
@[simp]
theorem length_twoParallelClosedEar : twoParallelClosedEar.toWalk.2.2.length = 2 := by
  rw [twoParallelClosedEar, Ear.toWalk_ofIsCycle]
  exact length_twoParallelCycle

/-- The vertex-started ear decomposition of `twoParallel` with one two-edge closed ear. -/
def twoParallelEarDecomposition : twoParallel.EarDecomposition twoParallel :=
  ((EarDecomposition.vertex ⟨false, by simp [twoParallel]⟩).snoc twoParallelClosedEar).copy
    (by
      rw [twoParallelClosedEar, Ear.add_ofIsCycle]
      exact walkGraph_twoParallelCycle)

/-- `twoParallelEarDecomposition` consists of a single ear. -/
@[simp]
theorem length_twoParallelEarDecomposition : twoParallelEarDecomposition.length = 1 := by
  simp [twoParallelEarDecomposition]

/-- `twoParallelEarDecomposition` starts at a single vertex rather than a cycle. -/
theorem isVertexStart_twoParallelEarDecomposition :
    twoParallelEarDecomposition.IsVertexStart := by
  simp [twoParallelEarDecomposition]

/-- `twoParallelEarDecomposition` does not start from a cycle. -/
theorem not_start_isCycle_twoParallelEarDecomposition :
    ¬ twoParallelEarDecomposition.start.IsCycle := by
  rw [← EarDecomposition.isVertexStart_iff_not_start_isCycle]
  exact isVertexStart_twoParallelEarDecomposition

/-- The unique ear of `twoParallelEarDecomposition` is closed. -/
theorem kindAt_twoParallelEarDecomposition_zero :
    twoParallelEarDecomposition.kindAt ⟨0, by simp⟩ = .closed := by
  unfold twoParallelEarDecomposition
  rw [EarDecomposition.kindAt_copy]
  have h := EarDecomposition.kindAt_snoc_last
    (EarDecomposition.vertex (G := twoParallel) ⟨false, by simp [twoParallel]⟩)
    twoParallelClosedEar
  rw [← kind_twoParallelClosedEar]
  convert h using 2
  exact Fin.ext (by simp [EarDecomposition.length_vertex])

/-- Two vertices joined by two parallel edges have edge connectivity `2`. -/
theorem edgeConnectivity_twoParallel : twoParallel.edgeConnectivity = 2 := by
  rw [twoParallel, Graph.edgeConnectivity_banana Bool.false_ne_true]
  simpa using Set.encard_pair Bool.false_ne_true

/-- Two vertices joined by two parallel edges are `2`-edge-connected. -/
theorem isEdgeConnected_two_twoParallel : twoParallel.IsEdgeConnected 2 := by
  rw [twoParallel, Graph.isEdgeConnected_banana_iff Bool.false_ne_true]
  simp [Set.encard_pair Bool.false_ne_true]

/-- Opposite directions on the two parallel edges produce a strongly connected orientation. -/
theorem isStronglyConnected_oppositeParallelOrientation :
    @Quiver.IsStronglyConnected V(twoParallel) ⟨oppositeParallelOrientation.Hom⟩ := by
  let _ : Quiver V(twoParallel) := ⟨oppositeParallelOrientation.Hom⟩
  have hex (v : V(twoParallel)) : ∃ e : E(twoParallel), oppositeParallelOrientation.head e = v := by
    classical
    have hcard : (univ.filter fun e : E(twoParallel) ↦
        oppositeParallelOrientation.head e = v).card = 1 := by
      simpa [Orientation.indegree_def] using oppositeParallelOrientation_indegree v
    obtain ⟨e, he⟩ := Finset.card_pos.mp (hcard ▸ Nat.one_pos)
    exact ⟨e, (Finset.mem_filter.mp he).2⟩
  intro x y
  by_cases hxy : x = y
  · subst hxy
    exact ⟨Quiver.Path.nil⟩
  · obtain ⟨e, he⟩ := hex y
    have hlink : twoParallel.IsLink e.val (oppositeParallelOrientation.tail e).val
        (oppositeParallelOrientation.head e).val := oppositeParallelOrientation.isLink e
    have ht : oppositeParallelOrientation.tail e = x := by
      have : (oppositeParallelOrientation.tail e).val ≠ y.val := fun hEq ↦ by
        rw [hEq] at hlink
        cases e.val <;> simp [twoParallel, he] at hlink
      have htx : (oppositeParallelOrientation.tail e).val = x.val := by
        cases htv : (oppositeParallelOrientation.tail e).val <;> cases hx : x.val <;>
          cases hy : y.val <;> simp_all [Subtype.ext_iff]
      exact Subtype.ext htx
    exact ⟨Quiver.Hom.toPath ⟨e, ht, he⟩⟩

/-- The simplification of `twoParallel` is the complete graph on two vertices, a single edge. -/
theorem toSimpleGraph_twoParallel_eq_top : twoParallel.toSimpleGraph = ⊤ := by
  ext x y
  rcases x with ⟨bx, hx⟩
  rcases y with ⟨by_, hy⟩
  cases bx <;> cases by_ <;> simp [twoParallel]

/-- The simplification of `twoParallel` has edge connectivity `1`, unlike `twoParallel` itself. -/
theorem edgeConnectivity_toSimpleGraph_twoParallel :
    twoParallel.toSimpleGraph.edgeConnectivity = 1 := by
  classical
  rw [toSimpleGraph_twoParallel_eq_top]
  let v0 : V(twoParallel) := ⟨false, by simp [twoParallel]⟩
  have hcard : Fintype.card V(twoParallel) = 2 := by
    refine Fintype.card_eq.mpr ⟨⟨fun x ↦ x.val, fun b ↦ ⟨b, by cases b <;> simp [twoParallel]⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩⟩ |>.trans Fintype.card_bool
  have : Nontrivial V(twoParallel) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  apply le_antisymm
  · have h := SimpleGraph.edgeConnectivity_le_minDegree (G := (⊤ : SimpleGraph V(twoParallel)))
    have hdeg : (⊤ : SimpleGraph V(twoParallel)).minDegree ≤ 1 := by
      have hle := (⊤ : SimpleGraph V(twoParallel)).minDegree_le_degree v0
      have hd : (⊤ : SimpleGraph V(twoParallel)).degree v0 = 1 := by simp
      exact hle.trans_eq hd
    exact h.trans (Nat.cast_le.mpr hdeg)
  · rw [← SimpleGraph.isEdgeConnected_iff_le_edgeConnectivity]
    exact SimpleGraph.isEdgeConnected_one.mpr SimpleGraph.connected_top.preconnected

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

/-- The unique edge of `oneLoop` is a loop at `()`. -/
theorem oneLoop_isLoopAt : oneLoop.IsLoopAt () () := by
  simp [oneLoop]

/-- The one-edge closed walk around the loop of `oneLoop`. -/
def oneLoopCycle : oneLoop.Walk () () :=
  (isLink_self_iff.mpr oneLoop_isLoopAt).toWalk

/-- `oneLoopCycle` has length `1`. -/
@[simp]
theorem length_oneLoopCycle : oneLoopCycle.length = 1 :=
  IsLink.length_toWalk _

/-- A single loop forms a cycle of length one. -/
theorem isCycle_oneLoopCycle : oneLoopCycle.IsCycle :=
  (isLink_self_iff.mpr oneLoop_isLoopAt).isCycle_toWalk

/-- The loop walk `oneLoopCycle` traces all of `oneLoop`. -/
theorem walkGraph_oneLoopCycle : oneLoop.walkGraph oneLoopCycle = oneLoop := by
  have hle : oneLoop.walkGraph oneLoopCycle ≤ oneLoop :=
    isCycle_oneLoopCycle.walkGraph_le
  refine (Compatible.of_le_le hle le_rfl).ext ?_ ?_
  · ext x
    cases x
    simp [oneLoopCycle, oneLoop]
  · ext e
    cases e
    simp [oneLoopCycle, oneLoop, Graph.edgeSet_induce]

/-- Viewing the single loop as a closed ear over the edgeless single vertex `()`. -/
def oneLoopClosedEar : oneLoop.Ear (Graph.noEdge {()} Unit) :=
  Ear.ofIsLoopAt (Graph.noEdge_le_iff.mpr (by simp [oneLoop])) oneLoop_isLoopAt
    (by simp) (by simp)

/-- `oneLoopClosedEar` is a closed ear. -/
@[simp]
theorem kind_oneLoopClosedEar : oneLoopClosedEar.kind = .closed :=
  Ear.kind_ofIsLoopAt _ _ _ _

/-- The vertex-started ear decomposition of `oneLoop` consisting of one loop closed ear. -/
def oneLoopEarDecomposition : oneLoop.EarDecomposition oneLoop :=
  ((EarDecomposition.vertex loopVertex).snoc oneLoopClosedEar).copy
    (by
      rw [Ear.add_noEdge_singleton]
      refine (Compatible.of_le_le oneLoopClosedEar.toGraph_le le_rfl).ext ?_ ?_
      · rw [Ear.vertexSet_toGraph, oneLoopClosedEar, Ear.toWalk_ofIsLoopAt]
        ext x; cases x; simp [oneLoop]
      · rw [Ear.edgeSet_toGraph, oneLoopClosedEar, Ear.toWalk_ofIsLoopAt]
        ext e; cases e; simp [oneLoop])

/-- `oneLoopEarDecomposition` consists of a single ear. -/
@[simp]
theorem length_oneLoopEarDecomposition : oneLoopEarDecomposition.length = 1 := by
  simp [oneLoopEarDecomposition]

/-- `oneLoopEarDecomposition` starts at a single vertex rather than a cycle. -/
theorem isVertexStart_oneLoopEarDecomposition : oneLoopEarDecomposition.IsVertexStart := by
  simp [oneLoopEarDecomposition]

/-- The unique ear of `oneLoopEarDecomposition` is closed. -/
theorem kindAt_oneLoopEarDecomposition_zero :
    oneLoopEarDecomposition.kindAt ⟨0, by simp⟩ = .closed := by
  unfold oneLoopEarDecomposition
  rw [EarDecomposition.kindAt_copy]
  have h := EarDecomposition.kindAt_snoc_last (EarDecomposition.vertex loopVertex) oneLoopClosedEar
  rw [← kind_oneLoopClosedEar]
  convert h using 2
  exact Fin.ext (by simp [EarDecomposition.length_vertex])

/-- The loop of `oneLoop` is not a bridge. -/
theorem not_isBridge_oneLoop : ¬ oneLoop.IsBridge () :=
  oneLoop_isLoopAt.not_isBridge

/-- A loop belongs to no edge cut of `oneLoop`. -/
theorem edgeCut_oneLoop (S : Set Unit) : oneLoop.edgeCut S = ∅ := by
  ext e
  cases e
  simp [oneLoop_isLoopAt.notMem_edgeCut]

/-- A loop contributes zero to the weighted capacity of every cut, regardless of its weight. -/
theorem edgeCutCapacity_oneLoop {K : Type*} [AddCommMonoid K] (c : E(oneLoop) → K)
    (S : Finset V(oneLoop)) : oneLoop.edgeCutCapacity c S = 0 := by
  classical
  simp [edgeCutCapacity_def, edgeCut_oneLoop]

/-- `oneLoop` is `2`-edge-connected. -/
theorem isEdgeConnected_two_oneLoop : oneLoop.IsEdgeConnected 2 :=
  IsEdgeConnected.of_subsingleton (by simp [oneLoop])

/-- `oneLoop` has edge connectivity `⊤`, matching the single-vertex convention. -/
theorem edgeConnectivity_oneLoop : oneLoop.edgeConnectivity = ⊤ :=
  edgeConnectivity_eq_top_of_subsingleton (by simp [oneLoop])

/-- The unique orientation of `oneLoop` is strongly connected. -/
theorem isStronglyConnected_oneLoopOrientation :
    @Quiver.IsStronglyConnected V(oneLoop) ⟨oneLoopOrientation.Hom⟩ := by
  let _ : Quiver V(oneLoop) := ⟨oneLoopOrientation.Hom⟩
  intro x y
  have hxy : x = y := Subsingleton.elim x y
  subst hxy
  exact ⟨Quiver.Path.nil⟩

/-! ### The four-cycle with a chord -/

/-- The four-cycle `0–1–2–3–0` with the chord `0–2`. -/
def fourCycleWithChord : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(0, 2)}

/-- Adjacency in `fourCycleWithChord` is given by its five listed edges. -/
@[simp]
theorem fourCycleWithChord_adj (u v : Fin 4) :
    fourCycleWithChord.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(0, 2)} : Set (Sym2 (Fin 4))) ∧ u ≠ v := by
  simp only [fourCycleWithChord, SimpleGraph.fromEdgeSet_adj]

private instance : DecidableRel fourCycleWithChord.Adj := fun _ _ ↦
  decidable_of_iff' _ (fourCycleWithChord_adj _ _)

/-- The multigraph associated to `fourCycleWithChord`. -/
abbrev fourCycleWithChordGraph : Graph (Fin 4) (Sym2 (Fin 4)) :=
  Graph.ofSimpleGraph fourCycleWithChord

private theorem fourCycleWithChordGraph_isLink_01 :
    fourCycleWithChordGraph.IsLink s(0, 1) 0 1 := by
  simp [fourCycleWithChordGraph]

private theorem fourCycleWithChordGraph_isLink_12 :
    fourCycleWithChordGraph.IsLink s(1, 2) 1 2 := by
  simp [fourCycleWithChordGraph]

private theorem fourCycleWithChordGraph_isLink_23 :
    fourCycleWithChordGraph.IsLink s(2, 3) 2 3 := by
  simp [fourCycleWithChordGraph]

private theorem fourCycleWithChordGraph_isLink_30 :
    fourCycleWithChordGraph.IsLink s(3, 0) 3 0 := by
  simp [fourCycleWithChordGraph]

private theorem fourCycleWithChordGraph_isLink_02 :
    fourCycleWithChordGraph.IsLink s(0, 2) 0 2 := by
  simp [fourCycleWithChordGraph]

private theorem fourCycleWithChordGraph_isLink_20 :
    fourCycleWithChordGraph.IsLink s(2, 0) 2 0 := by
  simp [fourCycleWithChordGraph]

private theorem fourCycleWithChordGraph_isLink_03 :
    fourCycleWithChordGraph.IsLink s(0, 3) 0 3 := by
  simp [fourCycleWithChordGraph]

private theorem fourCycleWithChordGraph_isLink_32 :
    fourCycleWithChordGraph.IsLink s(3, 2) 3 2 := by
  simp [fourCycleWithChordGraph]

/-- The outer four-cycle `0–1–2–3–0` in `fourCycleWithChordGraph`. -/
def fourCycleWalk : fourCycleWithChordGraph.Walk 0 0 :=
  Walk.cons s(0, 1) fourCycleWithChordGraph_isLink_01
    (Walk.cons s(1, 2) fourCycleWithChordGraph_isLink_12
      (Walk.cons s(2, 3) fourCycleWithChordGraph_isLink_23
        (Walk.cons s(3, 0) fourCycleWithChordGraph_isLink_30 Walk.nil)))

/-- `fourCycleWalk` is a cycle of length `4`. -/
theorem isCycle_fourCycleWalk : fourCycleWalk.IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨by simp [fourCycleWalk], ?_, ?_⟩
  · simp [fourCycleWalk]
  · simp [fourCycleWalk]

/-- The chord `s(0, 2)` as a single-edge open ear over the outer four-cycle. -/
def chordEar :
    fourCycleWithChordGraph.Ear (fourCycleWithChordGraph.walkGraph fourCycleWalk) :=
  Ear.ofIsLink isCycle_fourCycleWalk.walkGraph_le fourCycleWithChordGraph_isLink_02
    (by simp [fourCycleWalk]) (by simp [fourCycleWalk]) (by decide)
    (by simp [fourCycleWalk])

/-- The chord ear added to the four-cycle covers all of `fourCycleWithChordGraph`. -/
private theorem chordEar_add_eq : chordEar.add = fourCycleWithChordGraph := by
  refine (Compatible.of_le_le chordEar.add_le le_rfl).ext ?_ ?_
  · ext x
    fin_cases x <;> simp [chordEar, fourCycleWalk, fourCycleWithChordGraph]
  · ext e
    constructor
    · exact fun he ↦ chordEar.add_le.edgeSet_mono he
    · intro he
      rw [Graph.edgeSet_ofSimpleGraph, fourCycleWithChord, SimpleGraph.edgeSet_fromEdgeSet] at he
      have hmem := he.1
      simp only [mem_insert_iff, mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (by simp [fourCycleWalk]) |> (Ear.edgeSet_add _).symm.subset
      · exact Or.inl (by simp [fourCycleWalk]) |> (Ear.edgeSet_add _).symm.subset
      · exact Or.inl (by simp [fourCycleWalk]) |> (Ear.edgeSet_add _).symm.subset
      · exact Or.inl (by simp [fourCycleWalk]) |> (Ear.edgeSet_add _).symm.subset
      · rw [Ear.edgeSet_add, Ear.edgeSet_toGraph, chordEar, Ear.toWalk_ofIsLink]
        exact Or.inr (by simp)

/-- An open ear decomposition of `fourCycleWithChordGraph` starting from the four-cycle and
adding the chord `0–2`. -/
def fourCycleEarDecomposition :
    fourCycleWithChordGraph.EarDecomposition fourCycleWithChordGraph :=
  ((EarDecomposition.cycle fourCycleWalk isCycle_fourCycleWalk).snoc chordEar).copy
    chordEar_add_eq

/-- `fourCycleEarDecomposition` adds one ear to the four-cycle. -/
@[simp]
theorem length_fourCycleEarDecomposition : fourCycleEarDecomposition.length = 1 := by
  simp [fourCycleEarDecomposition]

/-- `fourCycleEarDecomposition` starts at the outer four-cycle. -/
theorem initial_fourCycleEarDecomposition :
    fourCycleEarDecomposition.initial = fourCycleWithChordGraph.walkGraph fourCycleWalk := by
  simp [fourCycleEarDecomposition]

/-- `fourCycleEarDecomposition` is an open ear decomposition. -/
theorem isOpen_fourCycleEarDecomposition : fourCycleEarDecomposition.IsOpen := by
  unfold fourCycleEarDecomposition
  rw [EarDecomposition.isOpen_copy, EarDecomposition.isOpen_snoc]
  exact ⟨EarDecomposition.isOpen_cycle _ _, by rw [chordEar, Ear.kind_ofIsLink]⟩

/-- The triangle `0–1–2–0` in `fourCycleWithChordGraph`. -/
def triangleWalk : fourCycleWithChordGraph.Walk 0 0 :=
  Walk.cons s(0, 1) fourCycleWithChordGraph_isLink_01
    (Walk.cons s(1, 2) fourCycleWithChordGraph_isLink_12
      (Walk.cons s(2, 0) fourCycleWithChordGraph_isLink_20 Walk.nil))

/-- `triangleWalk` is a cycle of length `3`. -/
theorem isCycle_triangleWalk : triangleWalk.IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨by simp [triangleWalk], ?_, ?_⟩
  · simp [triangleWalk]
  · simp [triangleWalk]

/-- The two-edge path `0–3–2` detouring around the chord. -/
def detourWalk : fourCycleWithChordGraph.Walk 0 2 :=
  Walk.cons s(0, 3) fourCycleWithChordGraph_isLink_03
    (Walk.cons s(3, 2) fourCycleWithChordGraph_isLink_32 Walk.nil)

/-- `detourWalk` is a path of length `2`. -/
theorem isPath_detourWalk : detourWalk.IsPath := by
  rw [Walk.isPath_def]
  simp [detourWalk]

/-- The open ear `0–3–2` over the triangle `0–1–2–0`. -/
def detourEar :
    fourCycleWithChordGraph.Ear (fourCycleWithChordGraph.walkGraph triangleWalk) :=
  Ear.open isCycle_triangleWalk.walkGraph_le detourWalk isPath_detourWalk
    (by simp [triangleWalk]) (by simp [triangleWalk]) (by decide)
    (by
      intro x hx hx0 hx2
      simp only [detourWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (hx0 rfl).elim
      · simp [triangleWalk]
      · exact (hx2 rfl).elim)
    (by
      intro e he
      simp only [detourWalk, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp [triangleWalk])

/-- The detour ear added to the triangle covers all of `fourCycleWithChordGraph`. -/
private theorem detourEar_add_eq : detourEar.add = fourCycleWithChordGraph := by
  refine (Compatible.of_le_le detourEar.add_le le_rfl).ext ?_ ?_
  · ext x
    rw [Ear.vertexSet_add, Ear.vertexSet_toGraph, detourEar, Ear.toWalk_open]
    fin_cases x <;> simp [triangleWalk, detourWalk, fourCycleWithChordGraph]
  · ext e
    constructor
    · exact fun he ↦ detourEar.add_le.edgeSet_mono he
    · intro he
      rw [Graph.edgeSet_ofSimpleGraph, fourCycleWithChord, SimpleGraph.edgeSet_fromEdgeSet] at he
      have hmem := he.1
      simp only [mem_insert_iff, mem_singleton_iff] at hmem
      rw [Ear.edgeSet_add, Ear.edgeSet_toGraph, detourEar, Ear.toWalk_open]
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (by simp [triangleWalk])
      · exact Or.inl (by simp [triangleWalk])
      · exact Or.inr (by simp [detourWalk, Sym2.eq_swap])
      · exact Or.inr (by simp [detourWalk, Sym2.eq_swap])
      · exact Or.inl (by simp [triangleWalk, Sym2.eq_swap])

/-- An open ear decomposition of `fourCycleWithChordGraph` starting from the triangle `0–1–2–0`
and adding the open ear `0–3–2`. -/
def triangleEarDecomposition :
    fourCycleWithChordGraph.EarDecomposition fourCycleWithChordGraph :=
  ((EarDecomposition.cycle triangleWalk isCycle_triangleWalk).snoc detourEar).copy
    detourEar_add_eq

/-- `triangleEarDecomposition` adds one ear to the triangle. -/
@[simp]
theorem length_triangleEarDecomposition : triangleEarDecomposition.length = 1 := by
  simp [triangleEarDecomposition]

/-- `triangleEarDecomposition` starts at the triangle `0–1–2–0`. -/
theorem initial_triangleEarDecomposition :
    triangleEarDecomposition.initial = fourCycleWithChordGraph.walkGraph triangleWalk := by
  simp [triangleEarDecomposition]

/-- `triangleEarDecomposition` is an open ear decomposition. -/
theorem isOpen_triangleEarDecomposition : triangleEarDecomposition.IsOpen := by
  unfold triangleEarDecomposition
  rw [EarDecomposition.isOpen_copy, EarDecomposition.isOpen_snoc]
  exact ⟨EarDecomposition.isOpen_cycle _ _, by rw [detourEar, Ear.kind_open]⟩

/-- `fourCycleWithChord` is `2`-vertex-connected, witnessed by `fourCycleEarDecomposition`. -/
theorem isVertexConnected_two_fourCycleWithChord : fourCycleWithChord.IsVertexConnected 2 :=
  (SimpleGraph.isVertexConnected_two_iff_exists_isOpen_earDecomposition_ofSimpleGraph
    fourCycleWithChord).2 ⟨fourCycleEarDecomposition, isOpen_fourCycleEarDecomposition⟩

/-- The permutation `0 ↦ 0, 1 ↦ 3, 2 ↦ 2, 3 ↦ 1` of `Fin 4`. -/
private def fourCycleNumberingEquiv : Fin 4 ≃ Fin 4 where
  toFun := ![0, 3, 2, 1]
  invFun := ![0, 3, 2, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The `st`-numbering `0 ↦ 0, 3 ↦ 1, 2 ↦ 2, 1 ↦ 3` of `fourCycleWithChord` for the edge
`0–1`. -/
def fourCycleSTNumbering : fourCycleWithChord.STNumbering 0 1 where
  numbering := fourCycleNumberingEquiv
  source_first := rfl
  sink_last := rfl
  lower_neighbor v hv0 hv1 := by
    fin_cases v
    · exact (hv0 rfl).elim
    · exact (hv1 rfl).elim
    · exact ⟨3, by simp [fourCycleWithChord_adj], by decide⟩
    · exact ⟨0, by simp [fourCycleWithChord_adj], by decide⟩
  higher_neighbor v hv0 hv1 := by
    fin_cases v
    · exact (hv0 rfl).elim
    · exact (hv1 rfl).elim
    · exact ⟨1, by simp [fourCycleWithChord_adj], by decide⟩
    · exact ⟨2, by simp [fourCycleWithChord_adj], by decide⟩

/-- No `st`-numbering of `fourCycleWithChord` for the edge `0–1` assigns `2 ↦ 1` and `3 ↦ 2`,
because both neighbours `0` and `2` of `3` would receive smaller numbers. -/
theorem not_exists_stNumbering_fourCycleWithChord_swapped :
    ¬ ∃ n : fourCycleWithChord.STNumbering 0 1,
      (n.numbering 2).val = 1 ∧ (n.numbering 3).val = 2 := by
  rintro ⟨n, h2, h3⟩
  obtain ⟨w, hadj, hlt⟩ := n.higher_neighbor (v := 3) (by decide) (by decide)
  have hlt' : 2 < (n.numbering w).val := by
    rw [← h3]
    exact Fin.lt_def.1 hlt
  fin_cases w
  · exact (not_lt_of_ge (by simp [n.val_numbering_source])) hlt'
  · simp [fourCycleWithChord_adj] at hadj
  · dsimp only [Fin.isValue] at hlt'
    rw [show (⟨2, _⟩ : Fin 4) = 2 from rfl, h2] at hlt'
    omega
  · simp at hadj

/-- `fourCycleWithChord` is preconnected. -/
private theorem preconnected_fourCycleWithChord : fourCycleWithChord.Preconnected :=
  fourCycleSTNumbering.preconnected_of_adj (by simp [fourCycleWithChord_adj])

/-- The orientation of `fourCycleWithChord` induced by `fourCycleSTNumbering` is acyclic. -/
theorem isAcyclic_fourCycleSTOrientation :
    TauCeti.Quiver.IsAcyclic
      (TauCeti.DoubledQuiver.OrientedQuiver fourCycleWithChord
        fourCycleSTNumbering.toOrientation) :=
  fourCycleSTNumbering.isAcyclic_toOrientation

/-- Vertex `0` is the unique source of the orientation induced by `fourCycleSTNumbering`. -/
theorem isSource_fourCycleSTOrientation_iff
    {x : TauCeti.DoubledQuiver.OrientedQuiver fourCycleWithChord
      fourCycleSTNumbering.toOrientation} :
    TauCeti.Quiver.IsSource x ↔
      x = TauCeti.DoubledQuiver.OrientedQuiver.vertex fourCycleWithChord
        fourCycleSTNumbering.toOrientation 0 :=
  fourCycleSTNumbering.isSource_iff preconnected_fourCycleWithChord

/-- Vertex `1` is the unique sink of the orientation induced by `fourCycleSTNumbering`. -/
theorem isSink_fourCycleSTOrientation_iff
    {x : TauCeti.DoubledQuiver.OrientedQuiver fourCycleWithChord
      fourCycleSTNumbering.toOrientation} :
    TauCeti.Quiver.IsSink x ↔
      x = TauCeti.DoubledQuiver.OrientedQuiver.vertex fourCycleWithChord
        fourCycleSTNumbering.toOrientation 1 :=
  fourCycleSTNumbering.isSink_iff preconnected_fourCycleWithChord

/-- Every vertex is reachable from `0` in the orientation induced by `fourCycleSTNumbering`. -/
theorem nonempty_path_from_source_fourCycleSTOrientation
    (x : TauCeti.DoubledQuiver.OrientedQuiver fourCycleWithChord
      fourCycleSTNumbering.toOrientation) :
    Nonempty (Quiver.Path
      (TauCeti.DoubledQuiver.OrientedQuiver.vertex fourCycleWithChord
        fourCycleSTNumbering.toOrientation 0) x) :=
  fourCycleSTNumbering.nonempty_path_from_source preconnected_fourCycleWithChord x

/-- Every vertex reaches `1` in the orientation induced by `fourCycleSTNumbering`. -/
theorem nonempty_path_to_sink_fourCycleSTOrientation
    (x : TauCeti.DoubledQuiver.OrientedQuiver fourCycleWithChord
      fourCycleSTNumbering.toOrientation) :
    Nonempty (Quiver.Path x
      (TauCeti.DoubledQuiver.OrientedQuiver.vertex fourCycleWithChord
        fourCycleSTNumbering.toOrientation 1)) :=
  fourCycleSTNumbering.nonempty_path_to_sink preconnected_fourCycleWithChord x

private theorem numbering_fourCycleSTNumbering :
    fourCycleSTNumbering.numbering = fourCycleNumberingEquiv := (rfl)

/-- In the orientation induced by `fourCycleSTNumbering`, every dart points from a lower-numbered
to a higher-numbered endpoint: explicitly `0 → 3 → 2 → 1`, `0 → 2`, and `0 → 1`. -/
theorem mem_fourCycleSTOrientation_iff (u v : Fin 4)
    (h : fourCycleWithChord.Adj u v) :
    (⟨(u, v), h⟩ : fourCycleWithChord.Dart) ∈ fourCycleSTNumbering.toOrientation ↔
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 1) := by
  rw [fourCycleSTNumbering.mem_toOrientation, numbering_fourCycleSTNumbering]
  revert h
  fin_cases u <;> fin_cases v <;> decide

end TauCeti.Examples.Ear
