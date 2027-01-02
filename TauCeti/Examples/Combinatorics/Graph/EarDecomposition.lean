/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import TauCeti.Combinatorics.Graph.Connectivity.Ear.Characterization
public import TauCeti.Combinatorics.Graph.Orientation.Examples
public import TauCeti.Combinatorics.Graph.Orientation.Walk
public import TauCeti.Examples.Combinatorics.Graph.Connectivity.Walk

/-!
# Multigraph ear-decomposition and `2`-edge-connectivity examples

These examples illustrate how ear decompositions and `2`-edge-connectivity retain loop and
parallel-edge identities on multigraphs:

1. **Two vertices joined by two parallel edges (`IndegreeOrientation.twoParallel`), compared with
   its single-edge simplification.** The multigraph has edge connectivity `2`, an explicit two-edge
   cycle (`MultigraphWalk.parallelCycle`) and two-edge closed ear over `{false}` assembling into a
   length-`1` vertex-started ear decomposition, and a strongly connected orientation
   (`IndegreeOrientation.oppositeParallelOrientation`). By contrast, its underlying simple graph
   `twoParallel.toSimpleGraph` collapses the parallel pair into a single bridge, drops to edge
   connectivity `1`, and admits no ear decomposition (illustrated also on the single-edge
   multigraph `banana 0 1 {0}`, which admits no strongly connected orientation).
2. **A loop on one vertex (`IndegreeOrientation.oneLoop`).** The loop traces a one-edge cycle
   (`MultigraphWalk.loopWalk`) and a one-edge closed ear over `noEdge {()} Unit`, giving a
   length-`1` vertex-started ear decomposition; the graph has no bridge, edge connectivity `⊤`,
   and empty edge cut along every vertex set.
-/

public section

open Set TauCeti.Examples.IndegreeOrientation TauCeti.Examples.MultigraphWalk
open scoped Graph

namespace TauCeti.Examples.GraphEar

open Graph

/-! ### Two parallel edges versus the single-edge simplification -/

/-- The finite vertex type of `twoParallel`. -/
noncomputable local instance : Fintype V(twoParallel) := Fintype.ofFinite _

/-- The finite edge type of `twoParallel`. -/
noncomputable local instance : Fintype E(twoParallel) := Fintype.ofFinite _

/-- Two vertices joined by two parallel edges have edge connectivity `2`. -/
theorem edgeConnectivity_twoParallel : twoParallel.edgeConnectivity = 2 := by
  rw [twoParallel, Graph.edgeConnectivity_banana Bool.false_ne_true]
  simpa using Set.encard_pair Bool.false_ne_true

/-- Two vertices joined by two parallel edges are `2`-edge-connected. -/
theorem isEdgeConnected_two_twoParallel : twoParallel.IsEdgeConnected 2 := by
  rw [twoParallel, Graph.isEdgeConnected_banana_iff Bool.false_ne_true]
  simp [Set.encard_pair Bool.false_ne_true]

/-- The closed walk `parallelCycle` traces all of `twoParallel`. -/
theorem walkGraph_parallelCycle : twoParallel.walkGraph parallelCycle = twoParallel := by
  have hle : twoParallel.walkGraph parallelCycle ≤ twoParallel :=
    isCycle_parallelCycle.walkGraph_le
  have hedges : ∀ e : Bool, e ∈ parallelCycle.edges := by
    have hnodup : parallelCycle.edges.Nodup :=
      (Walk.isTrail_def parallelCycle).mp isCycle_parallelCycle.isTrail
    have hcard : parallelCycle.edges.toFinset.card = Fintype.card Bool := by
      rw [List.toFinset_card_of_nodup hnodup, Walk.length_edges,
        length_parallelCycle, Fintype.card_bool]
    have huniv : parallelCycle.edges.toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ hcard
    intro e
    exact List.mem_toFinset.mp (huniv.symm ▸ Finset.mem_univ e)
  refine (Compatible.of_le_le hle le_rfl).ext ?_ ?_
  · rw [Walk.vertexSet_walkGraph]
    ext x
    cases x
    · exact ⟨fun _ ↦ by simp [twoParallel], fun _ ↦ Walk.start_mem_support _⟩
    · refine ⟨fun _ ↦ by simp [twoParallel], fun _ ↦ ?_⟩
      exact Walk.mem_support_of_isLink_of_mem_edges parallelCycle
        (by simp [twoParallel] : twoParallel.IsLink false true false) (hedges false)
  · rw [Walk.edgeSet_walkGraph]
    ext e
    exact ⟨fun he ↦ hle.edgeSet_mono (by simpa [Walk.edgeSet_walkGraph] using he),
      fun _ ↦ hedges e⟩

/-- Viewing `parallelCycle` as a closed ear over the single vertex `false`. -/
def twoParallelClosedEar : twoParallel.Ear (Graph.noEdge {false} Bool) :=
  Ear.ofIsCycle parallelCycle isCycle_parallelCycle

/-- `twoParallelClosedEar` is a closed ear. -/
@[simp]
theorem kind_twoParallelClosedEar : twoParallelClosedEar.kind = .closed :=
  Ear.kind_ofIsCycle parallelCycle isCycle_parallelCycle

/-- `twoParallelClosedEar` traverses two edges. -/
@[simp]
theorem length_twoParallelClosedEar : twoParallelClosedEar.toWalk.2.2.length = 2 := by
  rw [twoParallelClosedEar, Ear.toWalk_ofIsCycle]
  exact length_parallelCycle

/-- The vertex-started ear decomposition of `twoParallel` with one two-edge closed ear. -/
def twoParallelEarDecomposition : twoParallel.EarDecomposition twoParallel :=
  (EarDecomposition.ofEar twoParallelClosedEar).copy
    (by
      rw [twoParallelClosedEar, Ear.add_ofIsCycle]
      exact walkGraph_parallelCycle)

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
  rw [EarDecomposition.kindAt_copy, EarDecomposition.kindAt_ofEar]
  exact kind_twoParallelClosedEar

/-- Opposite directions on the two parallel edges produce a strongly connected orientation. -/
theorem isStronglyConnected_oppositeParallelOrientation :
    @Quiver.IsStronglyConnected V(twoParallel) ⟨oppositeParallelOrientation.Hom⟩ := by
  let _ : Quiver V(twoParallel) := ⟨oppositeParallelOrientation.Hom⟩
  intro x y
  by_cases hxy : x = y
  · subst hxy
    exact ⟨Quiver.Path.nil⟩
  · classical
    have hcard : (Finset.univ.filter fun e : E(twoParallel) ↦
        oppositeParallelOrientation.head e = y).card = 1 := by
      simpa [Orientation.indegree_def] using oppositeParallelOrientation_indegree y
    obtain ⟨e, he⟩ := Finset.card_pos.mp (hcard ▸ Nat.one_pos)
    have hhead : oppositeParallelOrientation.head e = y := (Finset.mem_filter.mp he).2
    have hlink_e : twoParallel.IsLink e.val (oppositeParallelOrientation.tail e).val y.val := by
      simpa [hhead] using oppositeParallelOrientation.isLink e
    have hlink_xy : twoParallel.IsLink e.val x.val y.val := by
      have hne : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
      cases e.val <;> cases hx : x.val <;> cases hy : y.val <;> simp_all [twoParallel]
    have htail : oppositeParallelOrientation.tail e = x :=
      Subtype.ext (hlink_e.left_unique hlink_xy)
    exact ⟨Quiver.Hom.toPath ⟨e, htail, hhead⟩⟩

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
  have : Nontrivial V(twoParallel) :=
    ((Set.nontrivial_pair Bool.false_ne_true).mono (by simp [twoParallel])).coe_sort
  apply le_antisymm
  · have h := SimpleGraph.edgeConnectivity_le_degree
      (G := (⊤ : SimpleGraph V(twoParallel))) (parallelVertex false)
    simpa using h
  · rw [← SimpleGraph.isEdgeConnected_iff_le_edgeConnectivity]
    exact SimpleGraph.isEdgeConnected_one.mpr SimpleGraph.connected_top.preconnected

-- Simplifying `twoParallel` to its underlying simple graph collapses the two parallel edges into
-- a single bridge, drops edge connectivity to `1`, and eliminates ear decompositions.
example :
    let H := twoParallel.toSimpleGraph
    let v0 := parallelVertex false
    let v1 := parallelVertex true
    H.Adj v0 v1 ∧ H.IsBridge s(v0, v1) ∧ H.edgeConnectivity = 1 ∧
      ¬ Nonempty ((Graph.ofSimpleGraph H).EarDecomposition (Graph.ofSimpleGraph H)) := by
  intro H v0 v1
  have hv01 : v0 ≠ v1 := fun h ↦ by simpa [v0, v1] using congrArg Subtype.val h
  have hV : ∀ u : V(twoParallel), u = v0 ∨ u = v1 := fun u ↦ by
    cases h : u.val
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have hadj01 : H.Adj v0 v1 := by
    dsimp only [H]
    rw [toSimpleGraph_twoParallel_eq_top]
    exact hv01
  have hbridge : H.IsBridge s(v0, v1) := by
    rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
    intro p
    generalize hv1 : v1 = x at p
    cases p with
    | nil => exact (hv01 hv1.symm).elim
    | @cons _ w _ hadj _ =>
        rcases hV w with rfl | rfl
        · exact (hadj.ne rfl).elim
        · simp [hv1]
  have hnot2 : ¬ H.IsEdgeConnected 2 := fun h2 ↦
    (SimpleGraph.isEdgeConnected_two_iff_forall_not_isBridge.mp h2) s(v0, v1) hbridge
  have : Nonempty V(twoParallel) := ⟨v0⟩
  have hnoEar :
      ¬ Nonempty ((Graph.ofSimpleGraph H).EarDecomposition (Graph.ofSimpleGraph H)) := by
    rwa [← H.isEdgeConnected_two_iff_nonempty_earDecomposition_ofSimpleGraph]
  exact ⟨hadj01, hbridge, edgeConnectivity_toSimpleGraph_twoParallel, hnoEar⟩

-- Likewise, the single-edge multigraph `banana 0 1 {0}` has edge `0` as a bridge, edge
-- connectivity `1`, no ear decomposition, and no strongly connected orientation.
example :
    let G : Graph ℕ ℕ := banana 0 1 {0}
    G.IsBridge 0 ∧ G.edgeConnectivity = 1 ∧ ¬ Nonempty (G.EarDecomposition G) ∧
      ∀ o : G.Orientation, ¬ @Quiver.IsStronglyConnected V(G) ⟨o.Hom⟩ := by
  intro G
  have h01 : G.IsLink 0 0 1 := by simp [G]
  have hbridge : G.IsBridge 0 := by
    rw [h01.isBridge_iff_not_reachable_deleteEdges]
    have hdel : G.deleteEdges {0} = banana 0 1 ∅ := by simp [G, banana_deleteEdges]
    rw [hdel, reachable_banana_iff (by decide)]
    simp
  have hconn : G.edgeConnectivity = 1 := by
    dsimp only [G]
    rw [edgeConnectivity_banana (by decide), Set.encard_singleton]
  have : Finite E(G) := by
    have : E(G) = {0} := by simp [G]
    rw [this]
    infer_instance
  have : Nonempty V(G) := ⟨⟨0, by simp [G]⟩⟩
  have hnoEar : ¬ Nonempty (G.EarDecomposition G) := by
    rw [← G.isEdgeConnected_two_iff_nonempty_earDecomposition,
      isEdgeConnected_iff_le_edgeConnectivity, hconn]
    decide
  refine ⟨hbridge, hconn, hnoEar, fun o hsc ↦ ?_⟩
  let v0 : V(G) := ⟨0, by simp [G]⟩
  let v1 : V(G) := ⟨1, by simp [G]⟩
  let e0 : E(G) := ⟨0, by simp [G]⟩
  have hsc' := (@Quiver.isStronglyConnected_iff V(G) ⟨o.Hom⟩).mp hsc
  obtain ⟨p01, hp01⟩ := (o.nonempty_arrowWalk_iff v0 v1).mp (hsc' v0 v1)
  obtain ⟨p10, hp10⟩ := (o.nonempty_arrowWalk_iff v1 v0).mp (hsc' v1 v0)
  cases p01 with
  | @cons _ w _ f hf q =>
      have hf0 : f = 0 := by simpa [G] using hf.edge_mem
      subst hf0
      have hw1 : w = 1 := by simpa [G, v0] using hf
      subst hw1
      have hhead : (o.head e0 : ℕ) = 1 := (Walk.followsOrientation_cons hf q |>.mp hp01).2.1
      cases p10 with
      | @cons _ _ _ g hg r =>
          have hg0 : g = 0 := by simpa [G] using hg.edge_mem
          subst hg0
          have htail : (o.tail e0 : ℕ) = 1 := (Walk.followsOrientation_cons hg r |>.mp hp10).1
          have hloop : G.IsLink 0 1 1 := by
            simpa [e0, htail, hhead] using o.isLink e0
          simp [G] at hloop

/-! ### A loop on one vertex -/

/-- The unique edge of `oneLoop` is a loop at `()`. -/
theorem oneLoop_isLoopAt : oneLoop.IsLoopAt () () := by
  simp [oneLoop]

/-- The loop walk `loopWalk` traces all of `oneLoop`. -/
theorem walkGraph_loopWalk : oneLoop.walkGraph loopWalk = oneLoop := by
  have hle : oneLoop.walkGraph loopWalk ≤ oneLoop :=
    isCycle_loopWalk.walkGraph_le
  refine (Compatible.of_le_le hle le_rfl).ext ?_ ?_
  · rw [Walk.vertexSet_walkGraph]
    ext x
    cases x
    exact ⟨fun _ ↦ by simp [oneLoop], fun _ ↦ Walk.start_mem_support _⟩
  · rw [Walk.edgeSet_walkGraph]
    ext e
    cases e
    refine ⟨fun he ↦ hle.edgeSet_mono (by simpa [Walk.edgeSet_walkGraph] using he), fun _ ↦ ?_⟩
    have hne : loopWalk.edges ≠ [] := by
      intro h
      have hlen := length_loopWalk
      rw [← Walk.length_edges, h] at hlen
      simp at hlen
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil loopWalk.edges hne
    cases f
    exact hf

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
  (EarDecomposition.ofEar oneLoopClosedEar).copy
    (by
      rw [Ear.add_noEdge_singleton]
      have hwalk : (isLink_self_iff.mpr oneLoop_isLoopAt).toWalk = loopWalk :=
        (eq_loopWalk_iff_length_eq_one _).mpr (IsLink.length_toWalk _)
      refine (Compatible.of_le_le oneLoopClosedEar.toGraph_le le_rfl).ext ?_ ?_
      · rw [Ear.vertexSet_toGraph, oneLoopClosedEar, Ear.toWalk_ofIsLoopAt, hwalk]
        simpa [Walk.vertexSet_walkGraph] using
          congrArg (fun G : Graph Unit Unit ↦ V(G)) walkGraph_loopWalk
      · rw [Ear.edgeSet_toGraph, oneLoopClosedEar, Ear.toWalk_ofIsLoopAt, hwalk]
        simpa [Walk.edgeSet_walkGraph] using
          congrArg (fun G : Graph Unit Unit ↦ E(G)) walkGraph_loopWalk)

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
  rw [EarDecomposition.kindAt_copy, EarDecomposition.kindAt_ofEar]
  exact kind_oneLoopClosedEar

/-- The loop of `oneLoop` is not a bridge. -/
theorem not_isBridge_oneLoop : ¬ oneLoop.IsBridge () :=
  oneLoop_isLoopAt.not_isBridge

/-- A loop belongs to no edge cut of `oneLoop`. -/
theorem edgeCut_oneLoop (S : Set Unit) : oneLoop.edgeCut S = ∅ := by
  ext e
  cases e
  simp [oneLoop_isLoopAt.notMem_edgeCut]

/-- `oneLoop` is `2`-edge-connected. -/
theorem isEdgeConnected_two_oneLoop : oneLoop.IsEdgeConnected 2 :=
  IsEdgeConnected.of_subsingleton (by simp [oneLoop])

/-- `oneLoop` has edge connectivity `⊤`, matching the single-vertex convention. -/
theorem edgeConnectivity_oneLoop : oneLoop.edgeConnectivity = ⊤ :=
  edgeConnectivity_eq_top_of_subsingleton (by simp [oneLoop])

end TauCeti.Examples.GraphEar
