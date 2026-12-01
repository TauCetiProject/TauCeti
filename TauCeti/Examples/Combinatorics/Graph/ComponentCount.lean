/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Union

/-!
# Component count with an isolated loop on infinite ambient types

This file checks the component-count convention on a three-vertex multigraph whose ambient vertex
and edge types are infinite. Two vertices are joined by one edge, while the third vertex carries a
loop. The looped vertex is an isolated connected component, so the graph has two components; loops
do not connect distinct vertices. The finite hypotheses concern only the three actual vertices and
two actual edges.
-/

open Graph Set

namespace TauCeti.Examples.ComponentCount

/-- The three-vertex multigraph consisting of one edge and an isolated vertex carrying a loop. -/
public def edgeWithIsolatedLoop : Graph (Option ℕ) ℕ :=
  (Graph.Compatible.of_disjoint_edgeSet
    (G := Graph.banana (some 0) (some 1) {0})
    (H := Graph.bouquet none {1}) (by simp)).union

private def leftVertex : V(edgeWithIsolatedLoop) :=
  ⟨some 0, by simp [edgeWithIsolatedLoop]⟩

private def rightVertex : V(edgeWithIsolatedLoop) :=
  ⟨some 1, by simp [edgeWithIsolatedLoop]⟩

private def loopVertex : V(edgeWithIsolatedLoop) :=
  ⟨none, by simp [edgeWithIsolatedLoop]⟩

private def part (v : V(edgeWithIsolatedLoop)) : Bool :=
  v.val.isNone

/-- The actual vertex set is finite even though its ambient type is infinite. -/
instance : Finite V(edgeWithIsolatedLoop) := Set.finite_coe_iff.mpr (by
  simp [edgeWithIsolatedLoop])

/-- The actual edge set is finite even though its ambient type is infinite. -/
instance : Finite E(edgeWithIsolatedLoop) := Set.finite_coe_iff.mpr (by
  simp [edgeWithIsolatedLoop])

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
        simp [componentPart, part, componentOfPart, loopVertex]
    | some n =>
        have hn : n = 0 ∨ n = 1 := by
          simpa [edgeWithIsolatedLoop] using hv
        rcases hn with rfl | rfl
        · simp [componentPart, part, componentOfPart, leftVertex]
        · simp only [componentPart, SimpleGraph.ConnectedComponent.lift_mk, part,
            componentOfPart]
          exact SimpleGraph.ConnectedComponent.sound right_reachable_left.symm
  right_inv b := by
    cases b <;> simp [componentPart, componentOfPart, part, leftVertex, loopVertex]

/-- The edge and the isolated loop form two connected components. -/
public theorem componentCount_edgeWithIsolatedLoop : edgeWithIsolatedLoop.componentCount = 2 := by
  rw [Graph.componentCount_eq_natCard_toSimpleGraph]
  rw [Nat.card_congr componentEquiv]
  simp

/-- The component count is bounded by the finite actual vertex set, not the ambient type. -/
public theorem componentCount_edgeWithIsolatedLoop_le_ncard_vertexSet :
    edgeWithIsolatedLoop.componentCount ≤ V(edgeWithIsolatedLoop).ncard :=
  edgeWithIsolatedLoop.componentCount_le_ncard_vertexSet

/-- The looped vertex is an isolated connected component. -/
public theorem isConnectedComponentOf_induce_none_edgeWithIsolatedLoop :
    (edgeWithIsolatedLoop.induce {none}).IsConnectedComponentOf edgeWithIsolatedLoop :=
  (Graph.isConnectedComponentOf_induce_singleton_iff_isIsolated
    (G := edgeWithIsolatedLoop) (x := none)
    (by simp [edgeWithIsolatedLoop])).mpr loopVertex_isIsolated

/-- The loop on the isolated vertex is retained in its induced component. -/
public theorem isLoopAt_induce_none_edgeWithIsolatedLoop :
    (edgeWithIsolatedLoop.induce {none}).IsLoopAt 1 none := by
  rw [← Graph.isLink_self_iff, Graph.induce_isLink]
  simp [edgeWithIsolatedLoop]

end TauCeti.Examples.ComponentCount
