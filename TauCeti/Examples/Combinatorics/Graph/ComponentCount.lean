/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Union

/-!
# Component count with an isolated loop

This file checks the component-count convention on a three-vertex multigraph. Two vertices are
joined by one edge, while the third vertex carries a loop. The looped vertex is an isolated
connected component, so the graph has two components; loops do not connect distinct vertices.
-/

open Graph Set

namespace TauCeti.Examples.ComponentCount

/-- The three-vertex multigraph consisting of one edge and an isolated vertex carrying a loop. -/
@[expose]
public def edgeWithIsolatedLoop : Graph (Option Bool) Bool :=
  (Graph.Compatible.of_disjoint_edgeSet
    (G := Graph.banana (some false) (some true) {false})
    (H := Graph.bouquet none {true}) (by simp)).union

private def leftVertex : V(edgeWithIsolatedLoop) :=
  ⟨some false, by simp [edgeWithIsolatedLoop]⟩

private def rightVertex : V(edgeWithIsolatedLoop) :=
  ⟨some true, by simp [edgeWithIsolatedLoop]⟩

private def loopVertex : V(edgeWithIsolatedLoop) :=
  ⟨none, by simp [edgeWithIsolatedLoop]⟩

private def part (v : V(edgeWithIsolatedLoop)) : Bool :=
  v.val.isNone

private theorem part_eq_of_adj {u v : V(edgeWithIsolatedLoop)}
    (h : edgeWithIsolatedLoop.toSimpleGraph.Adj u v) :
    part u = part v := by
  rcases h with ⟨_, h⟩
  simp only [Graph.Adj] at h
  obtain ⟨e, he⟩ := h
  simp only [edgeWithIsolatedLoop, Graph.Compatible.union_isLink, Graph.banana_isLink,
    mem_singleton_iff] at he
  rcases he with
    ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ | ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ <;>
      simp [part, hu, hv]

private theorem part_eq_of_walk {u v : V(edgeWithIsolatedLoop)}
    (p : edgeWithIsolatedLoop.toSimpleGraph.Walk u v) : part u = part v := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (part_eq_of_adj h).trans ih

private theorem loopVertex_isIsolated :
    edgeWithIsolatedLoop.toSimpleGraph.IsIsolated loopVertex := by
  intro v h
  rcases v with ⟨v, hv⟩
  cases v with
  | none => exact h.ne (Subtype.ext rfl)
  | some b => simpa [part, loopVertex] using part_eq_of_adj h

private def componentPart : edgeWithIsolatedLoop.toSimpleGraph.ConnectedComponent → Bool :=
  SimpleGraph.ConnectedComponent.lift part fun _ _ p _ ↦ part_eq_of_walk p

private def componentOfPart : Bool → edgeWithIsolatedLoop.toSimpleGraph.ConnectedComponent
  | false => edgeWithIsolatedLoop.toSimpleGraph.connectedComponentMk leftVertex
  | true => edgeWithIsolatedLoop.toSimpleGraph.connectedComponentMk loopVertex

private theorem right_reachable_left :
    edgeWithIsolatedLoop.toSimpleGraph.Reachable rightVertex leftVertex := by
  apply SimpleGraph.Adj.reachable
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg Subtype.val h
    simp [rightVertex, leftVertex] at this
  · simp [Graph.Adj, edgeWithIsolatedLoop, rightVertex, leftVertex]

private def componentEquiv : edgeWithIsolatedLoop.toSimpleGraph.ConnectedComponent ≃ Bool where
  toFun := componentPart
  invFun := componentOfPart
  left_inv C := C.ind fun v ↦ by
    rcases v with ⟨v, hv⟩
    cases v with
    | none =>
        change edgeWithIsolatedLoop.toSimpleGraph.connectedComponentMk loopVertex = _
        congr
    | some b =>
        cases b with
        | false =>
            change edgeWithIsolatedLoop.toSimpleGraph.connectedComponentMk leftVertex = _
            congr
        | true =>
            change edgeWithIsolatedLoop.toSimpleGraph.connectedComponentMk leftVertex =
              edgeWithIsolatedLoop.toSimpleGraph.connectedComponentMk rightVertex
            exact SimpleGraph.ConnectedComponent.sound right_reachable_left.symm
  right_inv b := by
    cases b <;> simp [componentPart, componentOfPart, part, leftVertex, loopVertex]

/-- The edge and the isolated loop form two connected components. -/
public theorem componentCount_edgeWithIsolatedLoop : edgeWithIsolatedLoop.componentCount = 2 := by
  rw [Graph.componentCount_eq_natCard_toSimpleGraph]
  rw [Nat.card_congr componentEquiv]
  simp

/-- The looped vertex is an isolated connected component. -/
public theorem isConnectedComponentOf_induce_none_edgeWithIsolatedLoop :
    (edgeWithIsolatedLoop.induce {none}).IsConnectedComponentOf edgeWithIsolatedLoop :=
  (Graph.isConnectedComponentOf_induce_singleton_iff_isIsolated
    (G := edgeWithIsolatedLoop) (x := none)
    (by simp [edgeWithIsolatedLoop])).mpr loopVertex_isIsolated

/-- The loop on the isolated vertex is retained in its induced component. -/
public theorem isLoopAt_induce_none_edgeWithIsolatedLoop :
    (edgeWithIsolatedLoop.induce {none}).IsLoopAt true none := by
  change edgeWithIsolatedLoop.IsLink true none none ∧
    none ∈ ({none} : Set (Option Bool)) ∧ none ∈ ({none} : Set (Option Bool))
  simp [edgeWithIsolatedLoop]

end TauCeti.Examples.ComponentCount
