/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Ear.OfSimpleGraph
public import TauCeti.Combinatorics.Graph.Connectivity.Ear.VertexStart

/-!
# Initial-stage replacement and vertex-start normalization via `Graph.ofSimpleGraph`

This file transports initial-stage replacement (`Graph.EarDecomposition.replaceInitial`) and
finiteness-free vertex-start normalization (`Graph.EarDecomposition.toVertexStart`) from
`TauCeti.Combinatorics.Graph.Connectivity.Ear.VertexStart` across
`SimpleGraph.earDecompositionEquivOfSimpleGraph` to `SimpleGraph.EarDecomposition`.

No finiteness assumption is required. Any ear decomposition `d : H.EarDecomposition S` can have its
initial subgraph replaced by an ear decomposition `d₀ : H.EarDecomposition d.initial`
(`SimpleGraph.EarDecomposition.replaceInitial`), and normalizing any decomposition to start at a
single vertex (`SimpleGraph.EarDecomposition.toVertexStart`) turns an initial cycle into a
single-vertex start followed by one closed ear tracing that cycle.

## Main declarations

* `SimpleGraph.EarDecomposition.replaceInitial`: replay the displayed ears of `d` on top of an ear
  decomposition of `d.initial`.
* `SimpleGraph.EarDecomposition.toVertexStart`: finiteness-free normalization of any ear
  decomposition to a vertex-started one.
* `SimpleGraph.EarDecomposition.initial_toVertexStart_of_heq_cycle`,
  `SimpleGraph.EarDecomposition.walkAt_toVertexStart_zero_of_heq_cycle`,
  `SimpleGraph.EarDecomposition.kindAt_toVertexStart_zero_of_heq_cycle`: identify the normalized
  initial vertex and first closed ear of any decomposition starting from a recorded cycle.
* `SimpleGraph.nonempty_earDecomposition_iff_exists_isVertexStart`: a subgraph admits an ear
  decomposition if and only if it admits a vertex-started one, without finiteness assumptions.

## References

* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017,
  Section 3.1.
-/

public section

universe u

namespace SimpleGraph

variable {α : Type u}

namespace EarDecomposition

variable {H : SimpleGraph α} {S : H.Subgraph}

/-! ### Initial-stage replacement via transport -/

/-- Replay the displayed ears of `d : H.EarDecomposition S` on top of an ear decomposition
`d₀ : H.EarDecomposition d.initial` of its initial subgraph. -/
def replaceInitial (d : H.EarDecomposition S) (d₀ : H.EarDecomposition d.initial) :
    H.EarDecomposition S :=
  (earDecompositionEquivOfSimpleGraph (rfl : S.toGraph = S.toGraph)).symm
    (d.toGraph.replaceInitial (d₀.toGraph.copy d.initial_toGraph.symm))

/-- Transporting `d.replaceInitial d₀` to `Graph.ofSimpleGraph H` commutes with
`Graph.EarDecomposition.replaceInitial`, reindexing `d₀.toGraph` along `d.initial_toGraph.symm`
so its target matches `d.toGraph.initial`. -/
@[simp] theorem toGraph_replaceInitial (d : H.EarDecomposition S)
    (d₀ : H.EarDecomposition d.initial) :
    (d.replaceInitial d₀).toGraph =
      d.toGraph.replaceInitial (d₀.toGraph.copy d.initial_toGraph.symm) := by
  rw [replaceInitial]
  simpa only [earDecompositionEquivOfSimpleGraph_apply, Graph.EarDecomposition.copy_rfl] using
    (earDecompositionEquivOfSimpleGraph (rfl : S.toGraph = S.toGraph)).apply_symm_apply
      (d.toGraph.replaceInitial (d₀.toGraph.copy d.initial_toGraph.symm))

@[simp] theorem length_replaceInitial (d : H.EarDecomposition S)
    (d₀ : H.EarDecomposition d.initial) :
    (d.replaceInitial d₀).length = d₀.length + d.length := by
  rw [← length_toGraph, toGraph_replaceInitial]; simp

@[simp] theorem initial_replaceInitial (d : H.EarDecomposition S)
    (d₀ : H.EarDecomposition d.initial) : (d.replaceInitial d₀).initial = d₀.initial :=
  Subgraph.toGraph_injective (by
    rw [← initial_toGraph, toGraph_replaceInitial, Graph.EarDecomposition.initial_replaceInitial,
      Graph.EarDecomposition.initial_copy, initial_toGraph])

/-- Replacing the initial stage sets the initial stage witness to that of `d₀`. -/
theorem heq_start_replaceInitial (d : H.EarDecomposition S)
    (d₀ : H.EarDecomposition d.initial) : HEq (d.replaceInitial d₀).start d₀.start :=
  (EarStart.heq_toGraph_iff ((d.replaceInitial d₀).subgraphAfter_zero.trans
      ((d.initial_replaceInitial d₀).trans d₀.subgraphAfter_zero.symm))).mp <|
    (Graph.EarDecomposition.heq_start_of_eq (d.toGraph_replaceInitial d₀)).trans
      ((d.toGraph.heq_start_replaceInitial _).trans (Graph.EarDecomposition.heq_start_copy _ _))

@[simp] theorem start_isCycle_replaceInitial (d : H.EarDecomposition S)
    (d₀ : H.EarDecomposition d.initial) :
    (d.replaceInitial d₀).start.IsCycle ↔ d₀.start.IsCycle := by
  rw [← start_isCycle_toGraph, toGraph_replaceInitial]; simp

@[simp] theorem isVertexStart_replaceInitial (d : H.EarDecomposition S)
    (d₀ : H.EarDecomposition d.initial) :
    (d.replaceInitial d₀).IsVertexStart ↔ d₀.IsVertexStart := by simp [isVertexStart_iff]

/-- Replacing the initial stage retains every stage subgraph of `d₀`. -/
@[simp] theorem subgraphAfter_replaceInitial_castLE (d : H.EarDecomposition S)
    (d₀ : H.EarDecomposition d.initial) (i : Fin (d₀.length + 1)) :
    (d.replaceInitial d₀).subgraphAfter
      (Fin.castLE (Nat.succ_le_succ ((Nat.le_add_right d₀.length d.length).trans_eq
        (d.length_replaceInitial d₀).symm)) i) = d₀.subgraphAfter i := by
  apply Subgraph.toGraph_injective
  refine (graphAfter_of_toGraph_copy_eq (hS := rfl)
    ((d.replaceInitial d₀).toGraph.copy_rfl.trans (d.toGraph_replaceInitial d₀)) _
    (Fin.castLE (Nat.succ_le_succ ((Nat.le_add_right _ _).trans_eq
      (d.toGraph.length_replaceInitial _).symm)) (Fin.cast (by simp) i)) rfl).trans ?_
  rw [Graph.EarDecomposition.graphAfter_replaceInitial_castLE,
    Graph.EarDecomposition.graphAfter_copy, Fin.cast_cast, Fin.cast_eq_self, graphAfter_toGraph]

/-- Replacing the initial stage shifts every stage subgraph of `d` by `d₀.length`. -/
@[simp] theorem subgraphAfter_replaceInitial_natAdd (d : H.EarDecomposition S)
    (d₀ : H.EarDecomposition d.initial) (i : Fin (d.length + 1)) :
    (d.replaceInitial d₀).subgraphAfter
      (Fin.cast ((Nat.add_assoc d₀.length d.length 1).symm.trans
        (congrArg (· + 1) (d.length_replaceInitial d₀).symm)) (Fin.natAdd d₀.length i)) =
      d.subgraphAfter i := by
  apply Subgraph.toGraph_injective
  refine (graphAfter_of_toGraph_copy_eq (hS := rfl)
    ((d.replaceInitial d₀).toGraph.copy_rfl.trans (d.toGraph_replaceInitial d₀)) _
    (Fin.cast ((Nat.add_assoc _ _ 1).symm.trans
      (congrArg (· + 1) (d.toGraph.length_replaceInitial _).symm))
      (Fin.natAdd _ i)) (by simp)).trans ?_
  rw [Graph.EarDecomposition.graphAfter_replaceInitial_natAdd, graphAfter_toGraph]

/-- Replacing the initial stage retains the walk of every ear of `d₀`. -/
@[simp] theorem walkAt_replaceInitial_castAdd (d : H.EarDecomposition S)
    (d₀ : H.EarDecomposition d.initial) (i : Fin d₀.length) :
    (d.replaceInitial d₀).walkAt
      (Fin.cast (d.length_replaceInitial d₀).symm (Fin.castAdd d.length i)) = d₀.walkAt i := by
  apply H.sigmaWalkEquivOfSimpleGraph.injective
  refine (walkAt_of_toGraph_copy_eq (hS := rfl)
    ((d.replaceInitial d₀).toGraph.copy_rfl.trans (d.toGraph_replaceInitial d₀)) _
    (Fin.cast (d.toGraph.length_replaceInitial _).symm
      (Fin.castAdd _ (Fin.cast (by simp) i))) rfl).trans ?_
  rw [Graph.EarDecomposition.walkAt_eq, Graph.EarDecomposition.earAt_replaceInitial_castAdd,
    Graph.EarDecomposition.earAt_copy, Fin.cast_cast, Fin.cast_eq_self,
    ← Graph.EarDecomposition.walkAt_eq, walkAt_toGraph, sigmaWalkEquivOfSimpleGraph_apply]

/-- Replacing the initial stage retains the walk of every shifted ear of `d`. -/
@[simp] theorem walkAt_replaceInitial_natAdd (d : H.EarDecomposition S)
    (d₀ : H.EarDecomposition d.initial) (i : Fin d.length) :
    (d.replaceInitial d₀).walkAt
      (Fin.cast (d.length_replaceInitial d₀).symm (Fin.natAdd d₀.length i)) = d.walkAt i := by
  apply H.sigmaWalkEquivOfSimpleGraph.injective
  refine (walkAt_of_toGraph_copy_eq (hS := rfl)
    ((d.replaceInitial d₀).toGraph.copy_rfl.trans (d.toGraph_replaceInitial d₀)) _
    (Fin.cast (d.toGraph.length_replaceInitial _).symm
      (Fin.natAdd _ i)) (by simp)).trans ?_
  rw [Graph.EarDecomposition.walkAt_eq, Graph.EarDecomposition.earAt_replaceInitial_natAdd,
    ← Graph.EarDecomposition.walkAt_eq, walkAt_toGraph, sigmaWalkEquivOfSimpleGraph_apply]

/-- Replacing the initial stage retains the kind of every ear of `d₀`. -/
@[simp] theorem kindAt_replaceInitial_castAdd (d : H.EarDecomposition S)
    (d₀ : H.EarDecomposition d.initial) (i : Fin d₀.length) :
    (d.replaceInitial d₀).kindAt
      (Fin.cast (d.length_replaceInitial d₀).symm (Fin.castAdd d.length i)) = d₀.kindAt i :=
  kindAt_eq_of_walkAt_eq (d.walkAt_replaceInitial_castAdd d₀ i)

/-- Replacing the initial stage retains the kind of every shifted ear of `d`. -/
@[simp] theorem kindAt_replaceInitial_natAdd (d : H.EarDecomposition S)
    (d₀ : H.EarDecomposition d.initial) (i : Fin d.length) :
    (d.replaceInitial d₀).kindAt
      (Fin.cast (d.length_replaceInitial d₀).symm (Fin.natAdd d₀.length i)) = d.kindAt i :=
  kindAt_eq_of_walkAt_eq (d.walkAt_replaceInitial_natAdd d₀ i)

/-- Replacing the initial stage retains every ear of `d₀` in the prefix positions. -/
@[simp] theorem earAt_replaceInitial_castAdd (d : H.EarDecomposition S)
    (d₀ : H.EarDecomposition d.initial) (i : Fin d₀.length) :
    (d.replaceInitial d₀).earAt
      (Fin.cast (d.length_replaceInitial d₀).symm (Fin.castAdd d.length i)) =
      (d₀.earAt i).copy (d.subgraphAfter_replaceInitial_castLE d₀ i.castSucc).symm :=
  Ear.ext (by rw [Ear.toWalk_copy, ← walkAt_def, ← walkAt_def, walkAt_replaceInitial_castAdd])

/-- Replacing the initial stage shifts every ear of `d` by `d₀.length`. -/
@[simp] theorem earAt_replaceInitial_natAdd (d : H.EarDecomposition S)
    (d₀ : H.EarDecomposition d.initial) (i : Fin d.length) :
    (d.replaceInitial d₀).earAt
      (Fin.cast (d.length_replaceInitial d₀).symm (Fin.natAdd d₀.length i)) =
      (d.earAt i).copy (d.subgraphAfter_replaceInitial_natAdd d₀ i.castSucc).symm :=
  Ear.ext (by rw [Ear.toWalk_copy, ← walkAt_def, ← walkAt_def, walkAt_replaceInitial_natAdd])

/-- Replacing the initial stage yields an open ear decomposition if and only if the replacement
decomposition `d₀` is open (supplying the initial cycle) and every replayed ear of `d` is open. -/
@[simp] theorem isOpen_replaceInitial (d : H.EarDecomposition S)
    (d₀ : H.EarDecomposition d.initial) :
    (d.replaceInitial d₀).IsOpen ↔ d₀.IsOpen ∧ ∀ i, d.kindAt i = .«open» := by
  rw [← isOpen_toGraph, toGraph_replaceInitial, Graph.EarDecomposition.isOpen_replaceInitial,
    Graph.EarDecomposition.isOpen_copy, isOpen_toGraph]
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦ by
    rw [kindAt_toGraph, EarKind.toGraph_eq_open_iff]

/-! ### Vertex-start normalization via transport -/

/-- Normalize any ear decomposition `d : H.EarDecomposition S` to start at a single vertex, turning
an initial cycle into a single-vertex start followed by one closed ear. -/
def toVertexStart (d : H.EarDecomposition S) : H.EarDecomposition S :=
  (earDecompositionEquivOfSimpleGraph (rfl : S.toGraph = S.toGraph)).symm d.toGraph.toVertexStart

/-- Transporting `d.toVertexStart` to `Graph.ofSimpleGraph H` commutes with
`Graph.EarDecomposition.toVertexStart`. -/
@[simp] theorem toGraph_toVertexStart (d : H.EarDecomposition S) :
    d.toVertexStart.toGraph = d.toGraph.toVertexStart := by
  rw [toVertexStart]
  simpa only [earDecompositionEquivOfSimpleGraph_apply, Graph.EarDecomposition.copy_rfl] using
    (earDecompositionEquivOfSimpleGraph (rfl : S.toGraph = S.toGraph)).apply_symm_apply
      d.toGraph.toVertexStart

@[simp] theorem isVertexStart_toVertexStart (d : H.EarDecomposition S) :
    d.toVertexStart.IsVertexStart := by rw [← isVertexStart_toGraph]; simp

@[simp] theorem not_start_isCycle_toVertexStart (d : H.EarDecomposition S) :
    ¬ d.toVertexStart.start.IsCycle :=
  (isVertexStart_iff_not_start_isCycle _).mp d.isVertexStart_toVertexStart

/-- Normalizing to a vertex start adds one closed ear when `d` starts at a cycle and leaves the
length unchanged otherwise. -/
theorem length_toVertexStart (d : H.EarDecomposition S) :
    d.toVertexStart.length = (if d.start.IsCycle then 1 else 0) + d.length := by
  rw [← length_toGraph, toGraph_toVertexStart]
  simpa only [EarStart.isCycle_toGraph, length_toGraph] using d.toGraph.length_toVertexStart

/-- Normalizing a vertex-started ear decomposition preserves its length. -/
theorem length_toVertexStart_of_isVertexStart {d : H.EarDecomposition S} (h : d.IsVertexStart) :
    d.toVertexStart.length = d.length := by
  simp [d.length_toVertexStart, (d.isVertexStart_iff_not_start_isCycle).mp h]

/-- Normalizing a cycle-started ear decomposition increases its length by one. -/
theorem length_toVertexStart_of_isCycle {d : H.EarDecomposition S} (h : d.start.IsCycle) :
    d.toVertexStart.length = 1 + d.length := by simp [d.length_toVertexStart, h]

/-- Every original stage subgraph of `d` appears at the corresponding shifted index in
`d.toVertexStart`. -/
theorem subgraphAfter_toVertexStart_natAdd (d : H.EarDecomposition S) (i : Fin (d.length + 1)) :
    d.toVertexStart.subgraphAfter
      (Fin.cast ((Nat.add_assoc _ d.length 1).symm.trans
        (congrArg (· + 1) d.length_toVertexStart.symm))
        (Fin.natAdd (if d.start.IsCycle then 1 else 0) i)) = d.subgraphAfter i := by
  apply Subgraph.toGraph_injective
  refine (graphAfter_of_toGraph_copy_eq (hS := rfl)
    (d.toVertexStart.toGraph.copy_rfl.trans d.toGraph_toVertexStart) _
    (Fin.cast ((Nat.add_assoc _ d.toGraph.length 1).symm.trans
      (congrArg (· + 1) d.toGraph.length_toVertexStart.symm))
      (Fin.natAdd _ i)) (by simp)).trans ?_
  exact (d.toGraph.graphAfter_toVertexStart_natAdd i).trans (d.graphAfter_toGraph i)

/-- Every original ear walk of `d` appears at the corresponding shifted index in
`d.toVertexStart`. -/
theorem walkAt_toVertexStart_natAdd (d : H.EarDecomposition S) (i : Fin d.length) :
    d.toVertexStart.walkAt
      (Fin.cast d.length_toVertexStart.symm (Fin.natAdd (if d.start.IsCycle then 1 else 0) i)) =
      d.walkAt i := by
  apply H.sigmaWalkEquivOfSimpleGraph.injective
  refine (walkAt_of_toGraph_copy_eq (hS := rfl)
    (d.toVertexStart.toGraph.copy_rfl.trans d.toGraph_toVertexStart) _
    (Fin.cast d.toGraph.length_toVertexStart.symm (Fin.natAdd _ i)) (by simp)).trans ?_
  rw [Graph.EarDecomposition.walkAt_eq, d.toGraph.earAt_toVertexStart_natAdd i,
    ← Graph.EarDecomposition.walkAt_eq, walkAt_toGraph, sigmaWalkEquivOfSimpleGraph_apply]

/-- Every original ear kind of `d` appears at the corresponding shifted index in
`d.toVertexStart`. -/
theorem kindAt_toVertexStart_natAdd (d : H.EarDecomposition S) (i : Fin d.length) :
    d.toVertexStart.kindAt
      (Fin.cast d.length_toVertexStart.symm (Fin.natAdd (if d.start.IsCycle then 1 else 0) i)) =
      d.kindAt i :=
  kindAt_eq_of_walkAt_eq (d.walkAt_toVertexStart_natAdd i)

/-- Every original ear of `d` appears at the corresponding shifted index in `d.toVertexStart`. -/
theorem earAt_toVertexStart_natAdd (d : H.EarDecomposition S) (i : Fin d.length) :
    d.toVertexStart.earAt
      (Fin.cast d.length_toVertexStart.symm (Fin.natAdd (if d.start.IsCycle then 1 else 0) i)) =
      (d.earAt i).copy (d.subgraphAfter_toVertexStart_natAdd i.castSucc).symm :=
  Ear.ext (by rw [Ear.toWalk_copy, ← walkAt_def, ← walkAt_def, walkAt_toVertexStart_natAdd])

/-- Normalizing an already vertex-started ear decomposition returns it unchanged. -/
theorem toVertexStart_eq_self {d : H.EarDecomposition S} (h : d.IsVertexStart) :
    d.toVertexStart = d :=
  (earDecompositionEquivOfSimpleGraph (rfl : S.toGraph = S.toGraph)).injective <| by
    simpa using Graph.EarDecomposition.toVertexStart_eq_self (d.isVertexStart_toGraph.mpr h)

/-- If `d` starts from the cycle `c`, then `d.toVertexStart` starts at the base vertex `u` of
`c`. -/
theorem initial_toVertexStart_of_heq_cycle (d : H.EarDecomposition S)
    {u : α} {c : H.Walk u u} {hc : c.IsCycle}
    (hinit : d.initial = c.toSubgraph) (hstart : HEq d.start (EarStart.cycle c hc)) :
    d.toVertexStart.initial = H.singletonSubgraph u :=
  Subgraph.toGraph_injective <| by
    rw [← initial_toGraph, toGraph_toVertexStart,
      d.toGraph.initial_toVertexStart_of_heq_cycle
        (d.initial_toGraph.trans ((congrArg Subgraph.toGraph hinit).trans c.toGraph_toSubgraph))
        (((EarStart.heq_toGraph_iff (d.subgraphAfter_zero.trans hinit)).mpr hstart).trans
          (EarStart.heq_toGraph_cycle c hc)),
      Subgraph.toGraph_singletonSubgraph]

/-- If `d` starts from the cycle `c`, then the first ear walk of `d.toVertexStart` is `c`. -/
theorem walkAt_toVertexStart_zero_of_heq_cycle (d : H.EarDecomposition S)
    {u : α} {c : H.Walk u u} {hc : c.IsCycle}
    (hinit : d.initial = c.toSubgraph) (hstart : HEq d.start (EarStart.cycle c hc))
    (i : Fin d.toVertexStart.length) (hi : i.val = 0) :
    d.toVertexStart.walkAt i = ⟨u, u, c⟩ := by
  apply H.sigmaWalkEquivOfSimpleGraph.injective
  refine (walkAt_of_toGraph_copy_eq (hS := rfl)
    (d.toVertexStart.toGraph.copy_rfl.trans d.toGraph_toVertexStart) i
    ⟨0, by rw [← d.toGraph_toVertexStart, length_toGraph]; omega⟩ hi).trans ?_
  rw [Graph.EarDecomposition.walkAt_eq,
    d.toGraph.earAt_toVertexStart_zero_of_heq_cycle
      (d.initial_toGraph.trans ((congrArg Subgraph.toGraph hinit).trans c.toGraph_toSubgraph))
      (((EarStart.heq_toGraph_iff (d.subgraphAfter_zero.trans hinit)).mpr hstart).trans
        (EarStart.heq_toGraph_cycle c hc)) _ rfl,
    Graph.Ear.toWalk_ofIsCycle, sigmaWalkEquivOfSimpleGraph_apply]

/-- If `d` starts from the cycle `c`, then the first ear of `d.toVertexStart` is closed. -/
theorem kindAt_toVertexStart_zero_of_heq_cycle (d : H.EarDecomposition S)
    {u : α} {c : H.Walk u u} {hc : c.IsCycle}
    (hinit : d.initial = c.toSubgraph) (hstart : HEq d.start (EarStart.cycle c hc))
    (i : Fin d.toVertexStart.length) (hi : i.val = 0) :
    d.toVertexStart.kindAt i = .closed :=
  (kindAt_eq_closed_iff _ _).mpr <| by
    rw [d.walkAt_toVertexStart_zero_of_heq_cycle hinit hstart i hi]

/-- When `d` starts from a cycle, there exists a cycle tracing `d.initial` whose base vertex is
the new start of `d.toVertexStart` and whose walk is the first closed ear of `d.toVertexStart`. -/
theorem exists_cycle_toVertexStart {d : H.EarDecomposition S} (h : d.start.IsCycle) :
    ∃ (u : α) (c : H.Walk u u) (_ : c.IsCycle),
      d.initial = c.toSubgraph ∧ d.toVertexStart.initial = H.singletonSubgraph u ∧
      d.toVertexStart.walkAt
        (Fin.cast (d.length_toVertexStart_of_isCycle h).symm (Fin.castAdd d.length 0)) =
        ⟨u, u, c⟩ ∧
      d.toVertexStart.kindAt
        (Fin.cast (d.length_toVertexStart_of_isCycle h).symm (Fin.castAdd d.length 0)) =
        .closed := by
  obtain ⟨u, c, hc, hinit, hstart⟩ := EarStart.exists_cycle_of_isCycle h
  rw [subgraphAfter_zero] at hinit
  exact ⟨u, c, hc, hinit,
    d.initial_toVertexStart_of_heq_cycle hinit hstart,
    d.walkAt_toVertexStart_zero_of_heq_cycle hinit hstart _ rfl,
    d.kindAt_toVertexStart_zero_of_heq_cycle hinit hstart _ rfl⟩

/-- Transporting a normalized single-cycle decomposition to `Graph.ofSimpleGraph H` recovers the
normalized multigraph cycle decomposition, reindexed along `Walk.toGraph_toSubgraph`. -/
theorem toGraph_toVertexStart_cycle {u : α} (c : H.Walk u u) (hc : c.IsCycle) :
    (cycle c hc).toVertexStart.toGraph =
      (Graph.EarDecomposition.cycle c.toGraph
        ((SimpleGraph.Walk.isCycle_toGraph_iff c).mpr hc)).toVertexStart.copy
        c.toGraph_toSubgraph.symm := by
  rw [toGraph_toVertexStart, toGraph_cycle, Graph.EarDecomposition.toVertexStart_copy]

/-- Normalizing a single-cycle decomposition sets its initial subgraph to the cycle's base
vertex. -/
@[simp] theorem initial_toVertexStart_cycle {u : α} (c : H.Walk u u) (hc : c.IsCycle) :
    (cycle c hc).toVertexStart.initial = H.singletonSubgraph u :=
  (cycle c hc).initial_toVertexStart_of_heq_cycle (initial_cycle c hc)
    (by rw [start_cycle]; exact eqRec_heq _ _)

@[simp] theorem length_toVertexStart_cycle {u : α} (c : H.Walk u u) (hc : c.IsCycle) :
    (cycle c hc).toVertexStart.length = 1 := by simp [length_toVertexStart]

/-- Normalizing a single-cycle decomposition yields `c` as the walk of its unique ear. -/
@[simp] theorem walkAt_toVertexStart_cycle {u : α} (c : H.Walk u u) (hc : c.IsCycle)
    (i : Fin (cycle c hc).toVertexStart.length) :
    (cycle c hc).toVertexStart.walkAt i = ⟨u, u, c⟩ :=
  (cycle c hc).walkAt_toVertexStart_zero_of_heq_cycle (initial_cycle c hc)
    (by rw [start_cycle]; exact eqRec_heq _ _) i
    (Nat.lt_one_iff.mp (i.isLt.trans_eq (length_toVertexStart_cycle c hc)))

/-- Normalizing a single-cycle decomposition yields a closed ear as its unique ear. -/
@[simp] theorem kindAt_toVertexStart_cycle {u : α} (c : H.Walk u u) (hc : c.IsCycle)
    (i : Fin (cycle c hc).toVertexStart.length) :
    (cycle c hc).toVertexStart.kindAt i = .closed :=
  (cycle c hc).kindAt_toVertexStart_zero_of_heq_cycle (initial_cycle c hc)
    (by rw [start_cycle]; exact eqRec_heq _ _) i
    (Nat.lt_one_iff.mp (i.isLt.trans_eq (length_toVertexStart_cycle c hc)))

end EarDecomposition

/-- A subgraph of `H` admits an ear decomposition if and only if it admits one starting from a
single vertex. No finiteness assumption is needed. -/
theorem nonempty_earDecomposition_iff_exists_isVertexStart {H : SimpleGraph α} {S : H.Subgraph} :
    Nonempty (H.EarDecomposition S) ↔ ∃ d : H.EarDecomposition S, d.IsVertexStart :=
  ⟨fun ⟨d⟩ ↦ ⟨d.toVertexStart, d.isVertexStart_toVertexStart⟩, fun ⟨d, _⟩ ↦ ⟨d⟩⟩

end SimpleGraph
