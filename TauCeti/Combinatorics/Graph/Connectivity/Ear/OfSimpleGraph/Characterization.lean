/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Ear.Characterization
public import TauCeti.Combinatorics.Graph.Connectivity.Ear.OfSimpleGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Ear.Open

/-!
# Ear-decomposition operations and characterizations via `Graph.ofSimpleGraph`

This file transports multigraph ear-decomposition operations and characterizations across the
equivalences `SimpleGraph.earDecompositionEquivOfSimpleGraph` and
`SimpleGraph.earDecompositionTopEquivOfSimpleGraph` from
`TauCeti.Combinatorics.Graph.Connectivity.Ear.OfSimpleGraph`.

Transporting multigraph operations across these equivalences supplies initial-stage replacement
(`SimpleGraph.EarDecomposition.replaceInitial`), finiteness-free normalization of arbitrary ear
decompositions to vertex-started ones (`SimpleGraph.EarDecomposition.toVertexStart`,
`SimpleGraph.nonempty_earDecomposition_iff_exists_isVertexStart`), and—assuming only
`[Finite H.edgeSet]` without separate `[Finite α]` or `[Nonempty α]` typeclass hypotheses—
data-level completion of any partial ear decomposition (`SimpleGraph.EarDecomposition.extend`),
prescribed-vertex and prescribed-cycle ear decompositions of `2`-edge-connected simple graphs, the
bridgeless connected ear characterization
(`SimpleGraph.connected_and_forall_not_isBridge_iff_nonempty_earDecomposition`), and Whitney's open
ear characterization on `Graph.ofSimpleGraph H`
(`SimpleGraph.isVertexConnected_two_iff_exists_isOpen_earDecomposition_ofSimpleGraph`).

## Main declarations

* `SimpleGraph.EarDecomposition.replaceInitial`, `SimpleGraph.EarDecomposition.toVertexStart`:
  initial-stage replacement and finiteness-free vertex-start normalization on
  `SimpleGraph.EarDecomposition`.
* `SimpleGraph.nonempty_earDecomposition_iff_exists_isVertexStart`: a subgraph admits an ear
  decomposition if and only if it admits a vertex-started one, without finiteness assumptions.
* `SimpleGraph.EarDecomposition.extend`, `SimpleGraph.IsEdgeConnected.earDecompositionOfVertex`,
  `SimpleGraph.IsEdgeConnected.earDecompositionOfCycle`: under `[Finite H.edgeSet]`, complete any
  partial ear decomposition of a `2`-edge-connected simple graph to `⊤` without `[Finite α]` or
  `[Nonempty α]`.
* `SimpleGraph.connected_and_forall_not_isBridge_iff_nonempty_earDecomposition`: bridgeless
  connected ear characterization under `[Finite H.edgeSet]` without `[Finite α]` or `[Nonempty α]`.
* `SimpleGraph.isVertexConnected_two_iff_exists_isOpen_earDecomposition_ofSimpleGraph`: Whitney's
  open ear characterization on `Graph.ofSimpleGraph H` under `[Finite H.edgeSet]` without
  `[Finite α]` or `[Nonempty α]`.

## References

* H. Whitney, *Congruent graphs and the connectivity of graphs*, Amer. J. Math. 54 (1932),
  150--168.
* H. E. Robbins, *A theorem on graphs, with an application to a problem of traffic control*,
  Amer. Math. Monthly 46 (1939), 281--283.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017,
  Section 3.1.
-/

public section

universe u

namespace SimpleGraph

variable {α : Type u}

namespace EarDecomposition

variable {H : SimpleGraph α} {S : H.Subgraph}

/-! ### Initial-stage replacement and vertex-start normalization via transport -/

private theorem sigma_walk_toGraph_injective :
    Function.Injective (fun w : Σ u v : α, H.Walk u v ↦
      (⟨w.1, w.2.1, w.2.2.toGraph⟩ : Σ u v : α, (Graph.ofSimpleGraph H).Walk u v)) := by
  rintro ⟨u₁, v₁, p₁⟩ ⟨u₂, v₂, p₂⟩ h
  injection h with hu h'; subst hu
  injection h' with hv hp; subst hv
  exact congrArg (fun q ↦ (⟨u₁, v₁, q⟩ : Σ u v : α, H.Walk u v))
    (by simpa using congrArg Graph.Walk.toSimpleGraph (eq_of_heq hp))

private theorem earStart_heq_of_toGraph_heq {S₁ S₂ : H.Subgraph}
    {s₁ : H.EarStart S₁} {s₂ : H.EarStart S₂}
    (hS : S₁ = S₂) (hs : HEq s₁.toGraph s₂.toGraph) : HEq s₁ s₂ :=
  s₁.heq_toSimpleGraph_toGraph.symm.trans
    ((Graph.EarStart.toSimpleGraph_heq_of_heq (congrArg Subgraph.toGraph hS) hs).trans
      s₂.heq_toSimpleGraph_toGraph)

private theorem subgraphAfter_eq_of_toGraph_copy_eq {K : Graph α (Sym2 α)} {hS : S.toGraph = K}
    {d : H.EarDecomposition S} {d' : (Graph.ofSimpleGraph H).EarDecomposition K}
    (h : d.toGraph.copy hS = d') (i : Fin (d.length + 1)) (j : Fin (d'.length + 1))
    (hij : i.val = j.val) {T : H.Subgraph} (hT : d'.graphAfter j = T.toGraph) :
    d.subgraphAfter i = T := by
  apply Subgraph.toGraph_injective
  have heq := Graph.EarDecomposition.graphAfter_eq_of_eq h i.val (by simpa using i.isLt)
      (hij ▸ j.isLt)
  rw [Graph.EarDecomposition.graphAfter_copy, graphAfter_toGraph] at heq
  exact (congrArg (fun x ↦ (d.subgraphAfter x).toGraph) (Fin.ext rfl)).trans
    (heq.trans ((congrArg d'.graphAfter (Fin.ext hij)).trans hT))

private theorem walkAt_eq_of_toGraph_copy_eq {K : Graph α (Sym2 α)} {hS : S.toGraph = K}
    {d : H.EarDecomposition S} {d' : (Graph.ofSimpleGraph H).EarDecomposition K}
    (h : d.toGraph.copy hS = d') (i : Fin d.length) (j : Fin d'.length) (hij : i.val = j.val)
    {w : Σ u v : α, H.Walk u v}
    (hw : (d'.earAt j).2.toWalk = ⟨w.1, w.2.1, w.2.2.toGraph⟩) :
    d.walkAt i = w := by
  apply sigma_walk_toGraph_injective
  have heq := congrArg (fun p : Σ L, (Graph.ofSimpleGraph H).Ear L ↦ p.2.toWalk)
    ((Graph.EarDecomposition.earAt_eq_of_eq h i.val (by simp) (hij ▸ j.isLt)).trans
      (congrArg d'.earAt (Fin.ext hij)))
  rw [Graph.EarDecomposition.earAt_copy, ← Graph.EarDecomposition.walkAt_eq, walkAt_toGraph] at heq
  exact (congrArg (fun x ↦ (⟨(d.walkAt x).1, (d.walkAt x).2.1, (d.walkAt x).2.2.toGraph⟩ :
    Σ u v : α, (Graph.ofSimpleGraph H).Walk u v)) (Fin.ext rfl)).trans (heq.trans hw)

private theorem kindAt_eq_of_toGraph_copy_eq {K : Graph α (Sym2 α)} {hS : S.toGraph = K}
    {d : H.EarDecomposition S} {d' : (Graph.ofSimpleGraph H).EarDecomposition K}
    (h : d.toGraph.copy hS = d') (i : Fin d.length) (j : Fin d'.length) (hij : i.val = j.val)
    {k : EarKind} (hk : (d'.earAt j).2.kind = k.toGraph) :
    d.kindAt i = k := by
  apply EarKind.toGraph_injective
  have heq := congrArg (fun p : Σ L, (Graph.ofSimpleGraph H).Ear L ↦ p.2.kind)
    ((Graph.EarDecomposition.earAt_eq_of_eq h i.val (by simp) (hij ▸ j.isLt)).trans
      (congrArg d'.earAt (Fin.ext hij)))
  rw [Graph.EarDecomposition.earAt_copy, ← Graph.EarDecomposition.kindAt_eq, kindAt_toGraph] at heq
  exact (congrArg (fun x ↦ (d.kindAt x).toGraph) (Fin.ext rfl)).trans (heq.trans hk)

/-- Replay the displayed ears of `d : H.EarDecomposition S` on top of an ear decomposition
`d₀ : H.EarDecomposition d.initial` of its initial subgraph. -/
def replaceInitial (d : H.EarDecomposition S) (d₀ : H.EarDecomposition d.initial) :
    H.EarDecomposition S :=
  (earDecompositionEquivOfSimpleGraph (rfl : S.toGraph = S.toGraph)).symm
    (d.toGraph.replaceInitial (d₀.toGraph.copy d.initial_toGraph.symm))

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
  earStart_heq_of_toGraph_heq ((d.replaceInitial d₀).subgraphAfter_zero.trans
      ((d.initial_replaceInitial d₀).trans d₀.subgraphAfter_zero.symm)) <|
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
        (d.length_replaceInitial d₀).symm)) i) = d₀.subgraphAfter i :=
  subgraphAfter_eq_of_toGraph_copy_eq (hS := rfl)
    ((d.replaceInitial d₀).toGraph.copy_rfl.trans (d.toGraph_replaceInitial d₀)) _
    (Fin.castLE (Nat.succ_le_succ ((Nat.le_add_right _ _).trans_eq
      (d.toGraph.length_replaceInitial _).symm)) (Fin.cast (by simp) i)) rfl <| by
    rw [Graph.EarDecomposition.graphAfter_replaceInitial_castLE,
      Graph.EarDecomposition.graphAfter_copy, graphAfter_toGraph]; rfl

/-- Replacing the initial stage shifts every stage subgraph of `d` by `d₀.length`. -/
@[simp] theorem subgraphAfter_replaceInitial_natAdd (d : H.EarDecomposition S)
    (d₀ : H.EarDecomposition d.initial) (i : Fin (d.length + 1)) :
    (d.replaceInitial d₀).subgraphAfter
      (Fin.cast ((Nat.add_assoc d₀.length d.length 1).symm.trans
        (congrArg (· + 1) (d.length_replaceInitial d₀).symm)) (Fin.natAdd d₀.length i)) =
      d.subgraphAfter i :=
  subgraphAfter_eq_of_toGraph_copy_eq (hS := rfl)
    ((d.replaceInitial d₀).toGraph.copy_rfl.trans (d.toGraph_replaceInitial d₀)) _
    (Fin.cast ((Nat.add_assoc _ _ 1).symm.trans
      (congrArg (· + 1) (d.toGraph.length_replaceInitial _).symm))
      (Fin.natAdd _ i)) (by simp) <| by
    rw [Graph.EarDecomposition.graphAfter_replaceInitial_natAdd, graphAfter_toGraph]

/-- Replacing the initial stage retains the walk of every ear of `d₀`. -/
@[simp] theorem walkAt_replaceInitial_castAdd (d : H.EarDecomposition S)
    (d₀ : H.EarDecomposition d.initial) (i : Fin d₀.length) :
    (d.replaceInitial d₀).walkAt
      (Fin.cast (d.length_replaceInitial d₀).symm (Fin.castAdd d.length i)) = d₀.walkAt i :=
  walkAt_eq_of_toGraph_copy_eq (hS := rfl)
    ((d.replaceInitial d₀).toGraph.copy_rfl.trans (d.toGraph_replaceInitial d₀)) _
    (Fin.cast (d.toGraph.length_replaceInitial _).symm
      (Fin.castAdd _ (Fin.cast (by simp) i))) rfl <| by
    rw [Graph.EarDecomposition.earAt_replaceInitial_castAdd, Graph.EarDecomposition.earAt_copy,
      ← Graph.EarDecomposition.walkAt_eq, walkAt_toGraph]; rfl

/-- Replacing the initial stage retains the walk of every shifted ear of `d`. -/
@[simp] theorem walkAt_replaceInitial_natAdd (d : H.EarDecomposition S)
    (d₀ : H.EarDecomposition d.initial) (i : Fin d.length) :
    (d.replaceInitial d₀).walkAt
      (Fin.cast (d.length_replaceInitial d₀).symm (Fin.natAdd d₀.length i)) = d.walkAt i :=
  walkAt_eq_of_toGraph_copy_eq (hS := rfl)
    ((d.replaceInitial d₀).toGraph.copy_rfl.trans (d.toGraph_replaceInitial d₀)) _
    (Fin.cast (d.toGraph.length_replaceInitial _).symm
      (Fin.natAdd _ i)) (by simp) <| by
    rw [Graph.EarDecomposition.earAt_replaceInitial_natAdd, ← Graph.EarDecomposition.walkAt_eq,
      walkAt_toGraph]

/-- Replacing the initial stage retains the kind of every ear of `d₀`. -/
@[simp] theorem kindAt_replaceInitial_castAdd (d : H.EarDecomposition S)
    (d₀ : H.EarDecomposition d.initial) (i : Fin d₀.length) :
    (d.replaceInitial d₀).kindAt
      (Fin.cast (d.length_replaceInitial d₀).symm (Fin.castAdd d.length i)) = d₀.kindAt i :=
  kindAt_eq_of_toGraph_copy_eq (hS := rfl)
    ((d.replaceInitial d₀).toGraph.copy_rfl.trans (d.toGraph_replaceInitial d₀)) _
    (Fin.cast (d.toGraph.length_replaceInitial _).symm
      (Fin.castAdd _ (Fin.cast (by simp) i))) rfl <| by
    rw [Graph.EarDecomposition.earAt_replaceInitial_castAdd, Graph.EarDecomposition.earAt_copy,
      ← Graph.EarDecomposition.kindAt_eq, kindAt_toGraph]; rfl

/-- Replacing the initial stage retains the kind of every shifted ear of `d`. -/
@[simp] theorem kindAt_replaceInitial_natAdd (d : H.EarDecomposition S)
    (d₀ : H.EarDecomposition d.initial) (i : Fin d.length) :
    (d.replaceInitial d₀).kindAt
      (Fin.cast (d.length_replaceInitial d₀).symm (Fin.natAdd d₀.length i)) = d.kindAt i :=
  kindAt_eq_of_toGraph_copy_eq (hS := rfl)
    ((d.replaceInitial d₀).toGraph.copy_rfl.trans (d.toGraph_replaceInitial d₀)) _
    (Fin.cast (d.toGraph.length_replaceInitial _).symm
      (Fin.natAdd _ i)) (by simp) <| by
    rw [Graph.EarDecomposition.earAt_replaceInitial_natAdd, ← Graph.EarDecomposition.kindAt_eq,
      kindAt_toGraph]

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

@[simp] theorem isOpen_replaceInitial (d : H.EarDecomposition S)
    (d₀ : H.EarDecomposition d.initial) :
    (d.replaceInitial d₀).IsOpen ↔ d₀.IsOpen ∧ ∀ i, d.kindAt i = .«open» := by
  rw [← isOpen_toGraph, toGraph_replaceInitial, Graph.EarDecomposition.isOpen_replaceInitial,
    Graph.EarDecomposition.isOpen_copy, isOpen_toGraph]
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦ by
    rw [kindAt_toGraph, EarKind.toGraph_eq_open_iff]

/-- Normalize any ear decomposition `d : H.EarDecomposition S` to start at a single vertex, turning
an initial cycle into a single-vertex start followed by one closed ear. -/
def toVertexStart (d : H.EarDecomposition S) : H.EarDecomposition S :=
  (earDecompositionEquivOfSimpleGraph (rfl : S.toGraph = S.toGraph)).symm d.toGraph.toVertexStart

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
        (Fin.natAdd (if d.start.IsCycle then 1 else 0) i)) = d.subgraphAfter i :=
  subgraphAfter_eq_of_toGraph_copy_eq (hS := rfl)
    (d.toVertexStart.toGraph.copy_rfl.trans d.toGraph_toVertexStart) _
    (Fin.cast ((Nat.add_assoc _ d.toGraph.length 1).symm.trans
      (congrArg (· + 1) d.toGraph.length_toVertexStart.symm))
      (Fin.natAdd _ i)) (by simp) <|
    (d.toGraph.graphAfter_toVertexStart_natAdd i).trans (d.graphAfter_toGraph i)

/-- Every original ear walk of `d` appears at the corresponding shifted index in
`d.toVertexStart`. -/
theorem walkAt_toVertexStart_natAdd (d : H.EarDecomposition S) (i : Fin d.length) :
    d.toVertexStart.walkAt
      (Fin.cast d.length_toVertexStart.symm (Fin.natAdd (if d.start.IsCycle then 1 else 0) i)) =
      d.walkAt i :=
  walkAt_eq_of_toGraph_copy_eq (hS := rfl)
    (d.toVertexStart.toGraph.copy_rfl.trans d.toGraph_toVertexStart) _
    (Fin.cast d.toGraph.length_toVertexStart.symm (Fin.natAdd _ i)) (by simp) <| by
    rw [d.toGraph.earAt_toVertexStart_natAdd i, ← Graph.EarDecomposition.walkAt_eq, walkAt_toGraph]

/-- Every original ear kind of `d` appears at the corresponding shifted index in
`d.toVertexStart`. -/
theorem kindAt_toVertexStart_natAdd (d : H.EarDecomposition S) (i : Fin d.length) :
    d.toVertexStart.kindAt
      (Fin.cast d.length_toVertexStart.symm (Fin.natAdd (if d.start.IsCycle then 1 else 0) i)) =
      d.kindAt i :=
  kindAt_eq_of_toGraph_copy_eq (hS := rfl)
    (d.toVertexStart.toGraph.copy_rfl.trans d.toGraph_toVertexStart) _
    (Fin.cast d.toGraph.length_toVertexStart.symm (Fin.natAdd _ i)) (by simp) <| by
    rw [d.toGraph.earAt_toVertexStart_natAdd i, ← Graph.EarDecomposition.kindAt_eq, kindAt_toGraph]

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

/-- When `d` starts from a cycle, `d.toVertexStart` starts at the cycle's base vertex and its first
ear is the closed ear formed by that initial cycle. -/
theorem exists_cycle_toVertexStart {d : H.EarDecomposition S} (h : d.start.IsCycle) :
    ∃ (u : α) (c : H.Walk u u) (_ : c.IsCycle),
      d.initial = c.toSubgraph ∧ d.toVertexStart.initial = H.singletonSubgraph u ∧
      d.toVertexStart.walkAt
        (Fin.cast (d.length_toVertexStart_of_isCycle h).symm (Fin.castAdd d.length 0)) =
        ⟨u, u, c⟩ ∧
      d.toVertexStart.kindAt
        (Fin.cast (d.length_toVertexStart_of_isCycle h).symm (Fin.castAdd d.length 0)) =
        .closed := by
  have hc' : d.toGraph.start.IsCycle := d.start_isCycle_toGraph.mpr h
  obtain ⟨u, walk, hwalk, hinit, hinitV, hear⟩ :=
    d.toGraph.exists_cycle_earAt_toVertexStart_zero hc'
  refine ⟨u, walk.toSimpleGraph, walk.isCycle_toSimpleGraph_iff.mpr hwalk,
    Subgraph.toGraph_injective (by
      rw [← initial_toGraph, hinit, Walk.toGraph_toSubgraph, Graph.Walk.toGraph_toSimpleGraph]),
    Subgraph.toGraph_injective (by
      rw [← initial_toGraph, toGraph_toVertexStart, hinitV, Subgraph.toGraph_singletonSubgraph]),
    walkAt_eq_of_toGraph_copy_eq (hS := rfl)
      (d.toVertexStart.toGraph.copy_rfl.trans d.toGraph_toVertexStart) _
      (Fin.cast (d.toGraph.length_toVertexStart_of_isCycle hc').symm (Fin.castAdd _ 0)) rfl
      (by rw [hear, Graph.Ear.toWalk_ofIsCycle, Graph.Walk.toGraph_toSimpleGraph]),
    kindAt_eq_of_toGraph_copy_eq (hS := rfl)
      (d.toVertexStart.toGraph.copy_rfl.trans d.toGraph_toVertexStart) _
      (Fin.cast (d.toGraph.length_toVertexStart_of_isCycle hc').symm (Fin.castAdd _ 0)) rfl
      (by rw [hear, Graph.Ear.kind_ofIsCycle, EarKind.toGraph_closed])⟩

private theorem toGraph_toVertexStart_cycle {u : α} (c : H.Walk u u) (hc : c.IsCycle) :
    (cycle c hc).toVertexStart.toGraph =
      (Graph.EarDecomposition.cycle c.toGraph
        ((SimpleGraph.Walk.isCycle_toGraph_iff c).mpr hc)).toVertexStart.copy
        c.toGraph_toSubgraph.symm := by
  rw [toGraph_toVertexStart, toGraph_cycle]
  have hcopy : ∀ {K₁ K₂ : Graph α (Sym2 α)} (d : (Graph.ofSimpleGraph H).EarDecomposition K₁)
      (h : K₁ = K₂), (d.copy h).toVertexStart = d.toVertexStart.copy h := by
    rintro K _ d rfl; rw [Graph.EarDecomposition.copy_rfl, Graph.EarDecomposition.copy_rfl]
  exact hcopy _ c.toGraph_toSubgraph.symm

/-- Normalizing a single-cycle decomposition sets its initial subgraph to the cycle's base
vertex. -/
theorem initial_toVertexStart_cycle {u : α} (c : H.Walk u u) (hc : c.IsCycle) :
    (cycle c hc).toVertexStart.initial = H.singletonSubgraph u :=
  Subgraph.toGraph_injective <| by
    rw [← initial_toGraph, toGraph_toVertexStart_cycle, Graph.EarDecomposition.initial_copy,
      Graph.EarDecomposition.initial_toVertexStart_cycle, Subgraph.toGraph_singletonSubgraph]

@[simp] theorem length_toVertexStart_cycle {u : α} (c : H.Walk u u) (hc : c.IsCycle) :
    (cycle c hc).toVertexStart.length = 1 := by simp [length_toVertexStart]

/-- Normalizing a single-cycle decomposition yields `c` as the walk of its unique ear. -/
@[simp] theorem walkAt_toVertexStart_cycle {u : α} (c : H.Walk u u) (hc : c.IsCycle)
    (i : Fin (cycle c hc).toVertexStart.length) :
    (cycle c hc).toVertexStart.walkAt i = ⟨u, u, c⟩ :=
  walkAt_eq_of_toGraph_copy_eq (hS := rfl)
    ((cycle c hc).toVertexStart.toGraph.copy_rfl.trans (toGraph_toVertexStart_cycle c hc)) i
    ⟨i.val, by simp [i.isLt.trans_eq (length_toVertexStart_cycle c hc)]⟩ rfl <| by
    rw [Graph.EarDecomposition.earAt_copy, Graph.EarDecomposition.earAt_toVertexStart_cycle,
      Graph.Ear.toWalk_ofIsCycle]

/-- Normalizing a single-cycle decomposition yields a closed ear as its unique ear. -/
@[simp] theorem kindAt_toVertexStart_cycle {u : α} (c : H.Walk u u) (hc : c.IsCycle)
    (i : Fin (cycle c hc).toVertexStart.length) :
    (cycle c hc).toVertexStart.kindAt i = .closed :=
  kindAt_eq_of_toGraph_copy_eq (hS := rfl)
    ((cycle c hc).toVertexStart.toGraph.copy_rfl.trans (toGraph_toVertexStart_cycle c hc)) i
    ⟨i.val, by simp [i.isLt.trans_eq (length_toVertexStart_cycle c hc)]⟩ rfl <| by
    rw [Graph.EarDecomposition.earAt_copy, Graph.EarDecomposition.earAt_toVertexStart_cycle,
      Graph.Ear.kind_ofIsCycle, EarKind.toGraph_closed]

end EarDecomposition

/-- A subgraph of `H` admits an ear decomposition if and only if it admits one starting from a
single vertex. No finiteness assumption is needed. -/
theorem nonempty_earDecomposition_iff_exists_isVertexStart {H : SimpleGraph α} {S : H.Subgraph} :
    Nonempty (H.EarDecomposition S) ↔ ∃ d : H.EarDecomposition S, d.IsVertexStart :=
  ⟨fun ⟨d⟩ ↦ ⟨d.toVertexStart, d.isVertexStart_toVertexStart⟩, fun ⟨d, _⟩ ↦ ⟨d⟩⟩

/-! ### Data-level extension and `[Finite H.edgeSet]` ear characterizations -/

namespace EarDecomposition

variable {H : SimpleGraph α} {S : H.Subgraph} [Finite H.edgeSet]

/-- Complete any partial ear decomposition `d : H.EarDecomposition S` in a `2`-edge-connected simple
graph with finitely many edges to an ear decomposition of `⊤ : H.Subgraph`. No separate `[Finite α]`
instance is required. -/
noncomputable def extend (hH : H.IsEdgeConnected 2) (d : H.EarDecomposition S) :
    H.EarDecomposition ⊤ :=
  H.earDecompositionTopEquivOfSimpleGraph.symm
    (d.toGraph.extend ((Graph.isEdgeConnected_ofSimpleGraph_iff H 2).mpr hH))

theorem toGraph_extend (hH : H.IsEdgeConnected 2) (d : H.EarDecomposition S) :
    (d.extend hH).toGraph.copy Subgraph.toGraph_top =
      d.toGraph.extend ((Graph.isEdgeConnected_ofSimpleGraph_iff H 2).mpr hH) := by
  rw [← earDecompositionTopEquivOfSimpleGraph_apply]
  exact H.earDecompositionTopEquivOfSimpleGraph.apply_symm_apply _

theorem length_le_length_extend (hH : H.IsEdgeConnected 2) (d : H.EarDecomposition S) :
    d.length ≤ (d.extend hH).length := by
  simpa [← d.toGraph_extend hH] using
    d.toGraph.length_le_length_extend ((Graph.isEdgeConnected_ofSimpleGraph_iff H 2).mpr hH)

@[simp] theorem subgraphAfter_extend_castLE (hH : H.IsEdgeConnected 2)
    (d : H.EarDecomposition S) (k : Fin (d.length + 1)) :
    (d.extend hH).subgraphAfter
      (Fin.castLE (Nat.succ_le_succ (d.length_le_length_extend hH)) k) = d.subgraphAfter k :=
  subgraphAfter_eq_of_toGraph_copy_eq (d.toGraph_extend hH) _
    (Fin.castLE (Nat.succ_le_succ (d.toGraph.length_le_length_extend _)) k) rfl <| by
    rw [d.toGraph.graphAfter_extend_castLE _ k, graphAfter_toGraph]

@[simp] theorem initial_extend (hH : H.IsEdgeConnected 2) (d : H.EarDecomposition S) :
    (d.extend hH).initial = d.initial := by
  simpa only [← subgraphAfter_zero, Fin.castLE_zero] using d.subgraphAfter_extend_castLE hH 0

/-- Extending a partial ear decomposition preserves its initial-stage witness. -/
theorem heq_start_extend (hH : H.IsEdgeConnected 2) (d : H.EarDecomposition S) :
    HEq (d.extend hH).start d.start :=
  earStart_heq_of_toGraph_heq ((d.extend hH).subgraphAfter_zero.trans
      ((d.initial_extend hH).trans d.subgraphAfter_zero.symm)) <|
    (((d.extend hH).toGraph.heq_start_copy Subgraph.toGraph_top).symm.trans
      (Graph.EarDecomposition.heq_start_of_eq (d.toGraph_extend hH))).trans
      (d.toGraph.heq_start_extend _)

@[simp] theorem start_isCycle_extend (hH : H.IsEdgeConnected 2) (d : H.EarDecomposition S) :
    (d.extend hH).start.IsCycle ↔ d.start.IsCycle := by
  have h := d.toGraph.start_isCycle_extend ((Graph.isEdgeConnected_ofSimpleGraph_iff H 2).mpr hH)
  rwa [← d.toGraph_extend hH, Graph.EarDecomposition.start_isCycle_copy,
    start_isCycle_toGraph, start_isCycle_toGraph] at h

@[simp] theorem isVertexStart_extend (hH : H.IsEdgeConnected 2) (d : H.EarDecomposition S) :
    (d.extend hH).IsVertexStart ↔ d.IsVertexStart := by simp [isVertexStart_iff]

@[simp] theorem walkAt_extend_castLE (hH : H.IsEdgeConnected 2) (d : H.EarDecomposition S)
    (i : Fin d.length) :
    (d.extend hH).walkAt (Fin.castLE (d.length_le_length_extend hH) i) = d.walkAt i :=
  walkAt_eq_of_toGraph_copy_eq (d.toGraph_extend hH) _
    (Fin.castLE (d.toGraph.length_le_length_extend _) i) rfl <| by
    rw [d.toGraph.earAt_extend_castLE _ i, ← Graph.EarDecomposition.walkAt_eq, walkAt_toGraph]

@[simp] theorem kindAt_extend_castLE (hH : H.IsEdgeConnected 2) (d : H.EarDecomposition S)
    (i : Fin d.length) :
    (d.extend hH).kindAt (Fin.castLE (d.length_le_length_extend hH) i) = d.kindAt i :=
  kindAt_eq_of_toGraph_copy_eq (d.toGraph_extend hH) _
    (Fin.castLE (d.toGraph.length_le_length_extend _) i) rfl <| by
    rw [d.toGraph.earAt_extend_castLE _ i, ← Graph.EarDecomposition.kindAt_eq, kindAt_toGraph]

/-- Completing a partial ear decomposition preserves all of its displayed ears. -/
@[simp] theorem earAt_extend_castLE (hH : H.IsEdgeConnected 2) (d : H.EarDecomposition S)
    (i : Fin d.length) :
    (d.extend hH).earAt (Fin.castLE (d.length_le_length_extend hH) i) =
      (d.earAt i).copy (d.subgraphAfter_extend_castLE hH i.castSucc).symm :=
  Ear.ext (by rw [Ear.toWalk_copy, ← walkAt_def, ← walkAt_def, walkAt_extend_castLE])

/-- Taking the prefix of `d.extend hH` of length `d.length` recovers `d`. -/
theorem prefix_extend (hH : H.IsEdgeConnected 2) (d : H.EarDecomposition S) :
    ((d.extend hH).prefix
      (Fin.castLE (Nat.succ_le_succ (d.length_le_length_extend hH)) (Fin.last d.length))).copy
      ((d.subgraphAfter_extend_castLE hH (Fin.last d.length)).trans d.subgraphAfter_last) = d := by
  let k : Fin ((d.extend hH).length + 1) :=
    Fin.castLE (Nat.succ_le_succ (d.length_le_length_extend hH)) (Fin.last d.length)
  let hsub := (d.subgraphAfter_extend_castLE hH (Fin.last d.length)).trans d.subgraphAfter_last
  have hlen : (((d.extend hH).prefix k).copy hsub).length = d.length := by simp [k]
  refine ext hlen (by simp) (by rw [start_copy, start_prefix]; exact d.heq_start_extend hH)
    fun j ↦ ?_
  rw [← d.walkAt_extend_castLE hH (Fin.cast hlen j), ← Fin.castLE_of_eq hlen (h' := hlen.le),
    Fin.castLE_castLE]
  exact (((d.extend hH).prefix k).walkAt_copy hsub j).trans ((d.extend hH).walkAt_prefix k j)

end EarDecomposition

namespace IsEdgeConnected

variable {H : SimpleGraph α} [Finite H.edgeSet]

/-- Construct an ear decomposition of `⊤` in a `2`-edge-connected simple graph with finitely many
edges starting at a prescribed vertex `v`. -/
noncomputable def earDecompositionOfVertex (hH : H.IsEdgeConnected 2) (v : α) :
    H.EarDecomposition ⊤ := (EarDecomposition.vertex H v).extend hH

@[simp] theorem initial_earDecompositionOfVertex (hH : H.IsEdgeConnected 2) (v : α) :
    (hH.earDecompositionOfVertex v).initial = H.singletonSubgraph v := by
  simp [earDecompositionOfVertex]

@[simp] theorem isVertexStart_earDecompositionOfVertex (hH : H.IsEdgeConnected 2) (v : α) :
    (hH.earDecompositionOfVertex v).IsVertexStart := by simp [earDecompositionOfVertex]

@[simp] theorem not_start_isCycle_earDecompositionOfVertex (hH : H.IsEdgeConnected 2) (v : α) :
    ¬ (hH.earDecompositionOfVertex v).start.IsCycle := by
  rw [← EarDecomposition.isVertexStart_iff_not_start_isCycle]; simp

/-- Construct an ear decomposition of `⊤` in a `2`-edge-connected simple graph with finitely many
edges starting at a prescribed cycle `c`. -/
noncomputable def earDecompositionOfCycle (hH : H.IsEdgeConnected 2) {u : α} (c : H.Walk u u)
    (hc : c.IsCycle) : H.EarDecomposition ⊤ := (EarDecomposition.cycle c hc).extend hH

@[simp] theorem initial_earDecompositionOfCycle (hH : H.IsEdgeConnected 2) {u : α} (c : H.Walk u u)
    (hc : c.IsCycle) : (hH.earDecompositionOfCycle c hc).initial = c.toSubgraph := by
  simp [earDecompositionOfCycle]

@[simp] theorem start_isCycle_earDecompositionOfCycle (hH : H.IsEdgeConnected 2) {u : α}
    (c : H.Walk u u) (hc : c.IsCycle) : (hH.earDecompositionOfCycle c hc).start.IsCycle := by
  rw [earDecompositionOfCycle, EarDecomposition.start_isCycle_extend]
  exact (EarDecomposition.isOpen_cycle c hc).start_isCycle

@[simp] theorem not_isVertexStart_earDecompositionOfCycle (hH : H.IsEdgeConnected 2) {u : α}
    (c : H.Walk u u) (hc : c.IsCycle) : ¬ (hH.earDecompositionOfCycle c hc).IsVertexStart := by
  simp [earDecompositionOfCycle]

end IsEdgeConnected

/-- A simple graph with finitely many edges is connected and has no bridge among its actual edges if
and only if `⊤ : H.Subgraph` admits an ear decomposition. No separate `[Nonempty α]` or `[Finite α]`
assumption is needed, since under `[Finite H.edgeSet]` both sides imply `Nonempty α` and
`Finite α`. -/
theorem connected_and_forall_not_isBridge_iff_nonempty_earDecomposition {H : SimpleGraph α}
    [Finite H.edgeSet] :
    (H.Connected ∧ ∀ e ∈ H.edgeSet, ¬ H.IsBridge e) ↔ Nonempty (H.EarDecomposition ⊤) := by
  rw [← H.earDecompositionTopEquivOfSimpleGraph.nonempty_congr.symm,
    ← Graph.connected_and_forall_not_isBridge_iff_nonempty_earDecomposition,
    Graph.connected_ofSimpleGraph_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h e he ↦ by obtain ⟨heH, hb⟩ := Graph.isBridge_ofSimpleGraph_iff.mp he; exact h e heH hb,
     fun h e he hb ↦ h e (Graph.isBridge_ofSimpleGraph_iff.mpr ⟨he, hb⟩)⟩

/-- **Whitney's open ear characterization on `Graph.ofSimpleGraph H`.** A simple graph with finitely
many edges is `2`-vertex-connected if and only if `Graph.ofSimpleGraph H` admits an open ear
decomposition. Neither `[Finite α]` nor `[Nonempty α]` is required. -/
theorem isVertexConnected_two_iff_exists_isOpen_earDecomposition_ofSimpleGraph
    (H : SimpleGraph α) [Finite H.edgeSet] :
    H.IsVertexConnected 2 ↔
      ∃ d : (Graph.ofSimpleGraph H).EarDecomposition (Graph.ofSimpleGraph H), d.IsOpen := by
  rw [isVertexConnected_two_iff_exists_isOpen_earDecomposition]
  exact H.earDecompositionTopEquivOfSimpleGraph.exists_congr fun d ↦ by
    rw [earDecompositionTopEquivOfSimpleGraph_apply, Graph.EarDecomposition.isOpen_copy,
      EarDecomposition.isOpen_toGraph]

end SimpleGraph
