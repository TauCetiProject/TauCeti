/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Minimal
public import TauCeti.Combinatorics.Graph.Delete
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Trace
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Basic.Finite.Sum
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Connected components of multigraphs

A connected component of a multigraph is a minimal nonempty closed subgraph.  This formulation
retains every loop and parallel-edge identity in a component, while the component partition of
the actual vertices agrees with the connected components of the underlying simple graph.

The definitions of `Graph.IsConnectedComponentOf` and `Graph.Connected`, together with their
elementary order API, follow Peter Nelson and Jun Kwon's Mathlib proposal
[mathlib4#37861](https://github.com/leanprover-community/mathlib4/pull/37861).  The comparison with
`SimpleGraph.ConnectedComponent` and the finite component count are developed here.

## Main definitions

* `Graph.IsConnectedComponentOf H G` says that `H` is a minimal nonempty closed subgraph of `G`.
* `Graph.Connected G` says that `G` is its own connected component.
* `Graph.ConnectedComponent G` is the type of connected-component subgraphs of `G`.
* `Graph.connectedComponentOf G x hx` is the connected component containing the vertex `x`.
* `Graph.connectedComponentEquiv` identifies these subgraphs with the connected components of
  `G.toSimpleGraph`.
* `Graph.componentCount G` counts the components via `Nat.card`, so it is `0` if there are
  infinitely many; it is exact whenever there are finitely many components.
* `Graph.restrictComponentColoringEquiv` identifies colourings of the components of a spanning
  edge restriction with vertex colourings that are constant on the retained edges.
* `Graph.natCard_colorings_eq_pow_componentCount` counts these vertex colourings when the
  spanning edge restriction has finitely many components.
* `Graph.ConnectedComponent.mapOfLE` maps native components along a subgraph inclusion.

Component membership is described by the walk-based `Graph.Reachable`, which agrees with
reachability in the underlying simple graph.
-/

public section

open Set

variable {α β : Type*} {G H K : Graph α β}

namespace Graph

/-! ### Component subgraphs and connectedness -/

/-- A connected component of `G` is a minimal nonempty closed subgraph of `G`. -/
def IsConnectedComponentOf (H G : Graph α β) : Prop :=
  Minimal (fun H ↦ H ≤c G ∧ V(H).Nonempty) H

/-- A connected component of `G` is a nonempty closed subgraph of `G` that contains no smaller
nonempty closed subgraph of `G`. -/
theorem isConnectedComponentOf_iff : H.IsConnectedComponentOf G ↔
    H ≤c G ∧ V(H).Nonempty ∧ ∀ ⦃K⦄, K ≤c G → V(K).Nonempty → K ≤ H → K = H := by
  rw [IsConnectedComponentOf, minimal_iff, and_assoc]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h _ hK hne hle ↦ (h ⟨hK, hne⟩ hle).symm, fun h _ hK hle ↦ (h hK.1 hK.2 hle).symm⟩

namespace IsConnectedComponentOf

/-- A connected component is closed in its ambient graph. -/
@[simp] theorem isClosedSubgraph (h : H.IsConnectedComponentOf G) : H ≤c G := h.prop.1

/-- A connected component is induced in its ambient graph. -/
theorem isInducedSubgraph (h : H.IsConnectedComponentOf G) : H ≤i G :=
  h.isClosedSubgraph.isInducedSubgraph

/-- A connected component is a subgraph of its ambient graph. -/
@[simp] theorem le (h : H.IsConnectedComponentOf G) : H ≤ G := h.isClosedSubgraph.le

/-- A connected component has an actual vertex. -/
@[grind →] theorem nonempty (h : H.IsConnectedComponentOf G) : V(H).Nonempty := h.prop.2

/-- A component of `G` contained in an intermediate graph is a component of that graph. -/
theorem anti_right (hKH : K ≤ H) (hHG : H ≤ G) (h : K.IsConnectedComponentOf G) :
    K.IsConnectedComponentOf H :=
  ⟨⟨h.isClosedSubgraph.anti_right hKH hHG, h.nonempty⟩, fun _ ⟨hK'H, hK'ne⟩ hK'K ↦
    h.le_of_le ⟨(hK'H.anti_right hK'K hKH).trans h.isClosedSubgraph, hK'ne⟩ hK'K⟩

/-- A component of a closed subgraph of `G` is a component of `G`. -/
theorem of_isClosedSubgraph (h : K.IsConnectedComponentOf H) (hHG : H ≤c G) :
    K.IsConnectedComponentOf G :=
  ⟨⟨h.isClosedSubgraph.trans hHG, h.nonempty⟩, fun _ ⟨hK'G, hK'ne⟩ hK'K ↦
    h.le_of_le ⟨hK'G.anti_right (hK'K.trans h.le) hHG.le, hK'ne⟩ hK'K⟩

end IsConnectedComponentOf

/-- A multigraph is connected when it is a connected component of itself.  In particular, the
empty graph is not connected. -/
protected def Connected (G : Graph α β) : Prop := G.IsConnectedComponentOf G

/-- A multigraph is connected exactly when it is a connected component of itself. -/
theorem connected_iff_isConnectedComponentOf_self : G.Connected ↔ G.IsConnectedComponentOf G :=
  Iff.rfl

/-- A connected graph has an actual vertex. -/
theorem Connected.nonempty (hG : G.Connected) : V(G).Nonempty :=
  IsConnectedComponentOf.nonempty hG

/-- The empty graph is not connected. -/
@[simp]
theorem not_connected_bot : ¬(⊥ : Graph α β).Connected := by
  intro h
  simpa using h.nonempty

/-- A nonempty graph is connected exactly when it has no proper nonempty closed subgraph. -/
theorem connected_iff_forall_closed (hG : V(G).Nonempty) :
    G.Connected ↔ ∀ {H}, H ≤c G → V(H).Nonempty → H = G := by
  refine ⟨fun h H hHG hHne ↦ ?_, fun h ↦ ⟨by simpa, fun H ⟨hle, hH⟩ _ ↦
    (h hle hH).symm.le⟩⟩
  rw [Graph.Connected] at h
  exact h.eq_of_le ⟨hHG, hHne⟩ hHG.le

/-- A nonempty graph is connected exactly when every nonempty closed subgraph contains it. -/
theorem connected_iff_forall_closed_ge (hG : V(G).Nonempty) :
    G.Connected ↔ ∀ {H}, H ≤c G → V(H).Nonempty → G ≤ H := by
  rw [connected_iff_forall_closed hG]
  exact ⟨fun h H hle hne ↦ (h hle hne).symm.le,
    fun h H hle hne ↦ (h hle hne).antisymm' hle.le⟩

/-- A nonempty closed subgraph of a connected graph is the whole graph. -/
theorem Connected.ext_of_isClosedSubgraph (hH : H ≤c G) (hne : V(H).Nonempty)
    (hG : G.Connected) : H = G := by
  rw [connected_iff_forall_closed (hne.mono hH.le.vertexSet_mono)] at hG
  exact hG hH hne

/-- Every connected-component subgraph is connected. -/
theorem IsConnectedComponentOf.connected (h : H.IsConnectedComponentOf G) : H.Connected :=
  h.anti_right le_rfl h.le

/-- The connected-component subgraphs of `G`. -/
abbrev ConnectedComponent (G : Graph α β) := {H : Graph α β // H.IsConnectedComponentOf G}

/-! ### Comparison with the underlying simple graph -/

/-- The actual vertices belonging to a component of the underlying simple graph. -/
def connectedComponentVertexSet (G : Graph α β)
    (C : G.toSimpleGraph.ConnectedComponent) : Set α :=
  Subtype.val '' C.supp

/-- A point belongs to the lifted vertex set exactly when it has a proof of membership in the
ambient graph whose corresponding actual vertex lies in the simple component. -/
@[simp]
theorem mem_connectedComponentVertexSet_iff {C : G.toSimpleGraph.ConnectedComponent} {x : α} :
    x ∈ connectedComponentVertexSet G C ↔
      ∃ hx : x ∈ V(G), (Subtype.mk x hx : V(G)) ∈ C.supp := by
  rw [connectedComponentVertexSet, Subtype.coe_image]
  rfl

/-- The multigraph induced on a component of its underlying simple graph.  It retains all loops
and all parallel-edge identities whose endpoints lie in the component. -/
def connectedComponentSubgraph (G : Graph α β)
    (C : G.toSimpleGraph.ConnectedComponent) : Graph α β :=
  G.induce (connectedComponentVertexSet G C)

@[simp]
theorem vertexSet_connectedComponentSubgraph (C : G.toSimpleGraph.ConnectedComponent) :
    V(G.connectedComponentSubgraph C) = connectedComponentVertexSet G C := (rfl)

/-- Links of a component subgraph are precisely the ambient links with both endpoints in its
component vertex set. -/
@[simp]
theorem connectedComponentSubgraph_isLink (C : G.toSimpleGraph.ConnectedComponent)
    (e : β) (x y : α) :
    (G.connectedComponentSubgraph C).IsLink e x y ↔
      G.IsLink e x y ∧ x ∈ connectedComponentVertexSet G C ∧
        y ∈ connectedComponentVertexSet G C := by
  simp [connectedComponentSubgraph]

/-- The edges of a component subgraph are the ambient edges with both endpoints in its component
vertex set. -/
theorem edgeSet_connectedComponentSubgraph (C : G.toSimpleGraph.ConnectedComponent) :
    E(G.connectedComponentSubgraph C) =
      {e | ∃ x y, G.IsLink e x y ∧ x ∈ connectedComponentVertexSet G C ∧
        y ∈ connectedComponentVertexSet G C} := by
  simp [connectedComponentSubgraph, Graph.edgeSet_induce]

/-- The component subgraph induced by a simple connected component is a subgraph of the
multigraph. -/
theorem connectedComponentSubgraph_le (C : G.toSimpleGraph.ConnectedComponent) :
    G.connectedComponentSubgraph C ≤ G :=
  G.induce_le fun _ hx ↦ (mem_connectedComponentVertexSet_iff.mp hx).1

/-- The component subgraph induced by a simple connected component is closed in the multigraph. -/
theorem connectedComponentSubgraph_isClosedSubgraph
    (C : G.toSimpleGraph.ConnectedComponent) : G.connectedComponentSubgraph C ≤c G := by
  refine IsClosedSubgraph.mk' (G.connectedComponentSubgraph_le C) ?_
  intro e x hex hx
  obtain ⟨vx, hvxC, rfl⟩ := hx
  obtain ⟨y, hxy⟩ := hex
  let vy : V(G) := ⟨y, hxy.right_mem⟩
  have hvyC : vy ∈ C.supp := by
    by_cases h : vx = vy
    · simpa [h] using hvxC
    · apply (C.mem_supp_congr_adj ?_).mp hvxC
      rw [Graph.toSimpleGraph_adj]
      exact ⟨h, ⟨e, hxy⟩⟩
  exact ⟨vx, vy, hxy, ⟨vx, hvxC, rfl⟩, ⟨vy, hvyC, rfl⟩⟩

/-- The component subgraph induced by a simple connected component is nonempty. -/
theorem connectedComponentVertexSet_nonempty (C : G.toSimpleGraph.ConnectedComponent) :
    (connectedComponentVertexSet G C).Nonempty := by
  obtain ⟨v, hv⟩ := C.nonempty_supp
  exact ⟨v, v, hv, rfl⟩

/-- A closed subgraph sharing a vertex with a simple component contains the whole component
subgraph. -/
theorem connectedComponentSubgraph_le_of_isClosedSubgraph
    {C : G.toSimpleGraph.ConnectedComponent} (hH : H ≤c G) {x : V(G)} (hxC : x ∈ C.supp)
    (hxH : (x : α) ∈ V(H)) : G.connectedComponentSubgraph C ≤ H := by
  apply hH.isInducedSubgraph.le_of_le_subset (G.connectedComponentSubgraph_le C)
  intro y hy
  obtain ⟨_, hyC⟩ := mem_connectedComponentVertexSet_iff.mp hy
  exact hH.mem_vertexSet_of_reachable hxH
    (toSimpleGraph_reachable_iff.mp (C.reachable_of_mem_supp hxC hyC))

/-- Lifting an underlying simple component gives a connected component of the multigraph. -/
theorem connectedComponentSubgraph_isConnectedComponentOf
    (C : G.toSimpleGraph.ConnectedComponent) :
    (G.connectedComponentSubgraph C).IsConnectedComponentOf G := by
  refine ⟨⟨G.connectedComponentSubgraph_isClosedSubgraph C,
    G.connectedComponentVertexSet_nonempty C⟩, ?_⟩
  intro H hH hHG
  obtain ⟨x, hxH⟩ := hH.2
  obtain ⟨_, hxC⟩ := mem_connectedComponentVertexSet_iff.mp (hHG.vertexSet_mono hxH)
  exact connectedComponentSubgraph_le_of_isClosedSubgraph hH.1 hxC hxH

/-- Regard an underlying simple component as a connected-component subgraph. -/
def ConnectedComponent.ofSimple (C : G.toSimpleGraph.ConnectedComponent) :
    G.ConnectedComponent :=
  ⟨G.connectedComponentSubgraph C, G.connectedComponentSubgraph_isConnectedComponentOf C⟩

/-- The subgraph underlying the lifted simple component is its induced component subgraph. -/
@[simp]
theorem ConnectedComponent.coe_ofSimple (C : G.toSimpleGraph.ConnectedComponent) :
    (ConnectedComponent.ofSimple C : Graph α β) = G.connectedComponentSubgraph C := (rfl)

noncomputable section

/-- The underlying simple component containing a connected-component subgraph. -/
def ConnectedComponent.toSimple {G : Graph α β} (C : G.ConnectedComponent) :
    G.toSimpleGraph.ConnectedComponent :=
  G.toSimpleGraph.connectedComponentMk
    ⟨Classical.choose C.property.nonempty,
      C.property.le.vertexSet_mono (Classical.choose_spec C.property.nonempty)⟩

/-- A connected-component subgraph is the induced graph on the support of its underlying simple
component. -/
@[simp]
theorem ConnectedComponent.ofSimple_toSimple {G : Graph α β}
    (C : G.ConnectedComponent) : ofSimple C.toSimple = C := by
  have hle : G.connectedComponentSubgraph C.toSimple ≤ C :=
    connectedComponentSubgraph_le_of_isClosedSubgraph C.property.isClosedSubgraph
      SimpleGraph.ConnectedComponent.connectedComponentMk_mem
      (Classical.choose_spec C.property.nonempty)
  apply Subtype.ext
  apply le_antisymm
  · exact hle
  · exact C.property.le_of_le
      ⟨G.connectedComponentSubgraph_isClosedSubgraph C.toSimple,
        G.connectedComponentVertexSet_nonempty C.toSimple⟩ hle

/-- The support of the underlying simple component is exactly the actual vertex set of the
component subgraph. -/
theorem ConnectedComponent.mem_supp_toSimple_iff {G : Graph α β} (C : G.ConnectedComponent)
    (x : V(G)) : x ∈ C.toSimple.supp ↔ (x : α) ∈ V(C.val) := by
  have hC : G.connectedComponentSubgraph C.toSimple = C.val :=
    congrArg Subtype.val C.ofSimple_toSimple
  rw [← hC, vertexSet_connectedComponentSubgraph, mem_connectedComponentVertexSet_iff]
  simp

/-- A vertex lies in the underlying simple component of a connected-component subgraph exactly
when it is a vertex of that subgraph. -/
@[simp]
theorem ConnectedComponent.connectedComponentMk_eq_toSimple_iff {G : Graph α β}
    (C : G.ConnectedComponent) (x : V(G)) :
    G.toSimpleGraph.connectedComponentMk x = C.toSimple ↔ (x : α) ∈ V(C.val) := by
  rw [← SimpleGraph.ConnectedComponent.mem_supp_iff, C.mem_supp_toSimple_iff]

/-- Passing from an underlying simple component to its component subgraph and back recovers the
simple component. -/
@[simp]
theorem ConnectedComponent.toSimple_ofSimple (C : G.toSimpleGraph.ConnectedComponent) :
    (ofSimple C).toSimple = C := by
  rw [ConnectedComponent.toSimple]
  apply SimpleGraph.ConnectedComponent.eq_of_common_vertex
  · exact SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  · have hx := Classical.choose_spec (ofSimple C).property.nonempty
    exact (mem_connectedComponentVertexSet_iff.mp hx).2

/-- Connected-component subgraphs are equivalent to connected components of the underlying simple
graph. -/
def connectedComponentEquiv (G : Graph α β) :
    G.ConnectedComponent ≃ G.toSimpleGraph.ConnectedComponent where
  toFun := ConnectedComponent.toSimple
  invFun := ConnectedComponent.ofSimple
  left_inv := ConnectedComponent.ofSimple_toSimple
  right_inv := ConnectedComponent.toSimple_ofSimple

/-- The component equivalence sends a component subgraph to its underlying simple component. -/
@[simp]
theorem connectedComponentEquiv_apply (C : G.ConnectedComponent) :
    G.connectedComponentEquiv C = C.toSimple := (rfl)

/-- The inverse component equivalence induces the ambient multigraph on a simple component. -/
@[simp]
theorem connectedComponentEquiv_symm_apply (C : G.toSimpleGraph.ConnectedComponent) :
    G.connectedComponentEquiv.symm C = ConnectedComponent.ofSimple C := (rfl)

/-- Two connected components sharing a vertex are equal. -/
theorem IsConnectedComponentOf.eq_of_mem_of_mem (hH : H.IsConnectedComponentOf G)
    (hK : K.IsConnectedComponentOf G) {x : α} (hxH : x ∈ V(H)) (hxK : x ∈ V(K)) : H = K := by
  let vx : V(G) := ⟨x, hH.le.vertexSet_mono hxH⟩
  have h : ConnectedComponent.toSimple ⟨H, hH⟩ = ConnectedComponent.toSimple ⟨K, hK⟩ := by
    rw [← (ConnectedComponent.connectedComponentMk_eq_toSimple_iff _ vx).mpr hxH,
      ← (ConnectedComponent.connectedComponentMk_eq_toSimple_iff _ vx).mpr hxK]
  exact congrArg Subtype.val (G.connectedComponentEquiv.injective h)

/-- Two connected-component subgraphs sharing a vertex are equal. -/
theorem ConnectedComponent.eq_of_mem_of_mem {C D : G.ConnectedComponent} {x : α}
    (hxC : x ∈ V(C.val)) (hxD : x ∈ V(D.val)) : C = D :=
  Subtype.ext (C.property.eq_of_mem_of_mem D.property hxC hxD)

/-- Two actual vertices have the same simple component exactly when they are reachable from each
other. -/
theorem toSimpleGraph_connectedComponentMk_eq_iff {z w : V(G)} :
    G.toSimpleGraph.connectedComponentMk z = G.toSimpleGraph.connectedComponentMk w ↔
      G.Reachable z w := by
  rw [SimpleGraph.ConnectedComponent.eq, toSimpleGraph_reachable_iff]

/-- The connected-component subgraph containing an actual vertex. -/
def connectedComponentOf (G : Graph α β) (x : α) (hx : x ∈ V(G)) : G.ConnectedComponent :=
  ConnectedComponent.ofSimple (G.toSimpleGraph.connectedComponentMk ⟨x, hx⟩)

/-- The underlying simple component of the component of `x` is the simple component of `x`. -/
@[simp]
theorem ConnectedComponent.toSimple_connectedComponentOf {x : α} (hx : x ∈ V(G)) :
    (G.connectedComponentOf x hx).toSimple = G.toSimpleGraph.connectedComponentMk ⟨x, hx⟩ :=
  toSimple_ofSimple _

/-- A vertex lies in the component of `x` exactly when it is reachable from `x`. -/
@[simp]
theorem mem_vertexSet_connectedComponentOf_iff {x y : α} (hx : x ∈ V(G)) :
    y ∈ V((G.connectedComponentOf x hx).val) ↔ G.Reachable x y := by
  rw [connectedComponentOf, ConnectedComponent.coe_ofSimple,
    vertexSet_connectedComponentSubgraph, mem_connectedComponentVertexSet_iff]
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq, toSimpleGraph_reachable_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨h.right_mem, h.symm⟩⟩

/-- A vertex lies in its own connected component. -/
theorem mem_vertexSet_connectedComponentOf_self {x : α} (hx : x ∈ V(G)) :
    x ∈ V((G.connectedComponentOf x hx).val) :=
  (mem_vertexSet_connectedComponentOf_iff hx).mpr (Reachable.refl hx)

/-- An isolated actual vertex induces a connected component. Any loops at the vertex remain in
the induced component. -/
theorem _root_.SimpleGraph.IsIsolated.isConnectedComponentOf_induce_singleton
    {x : V(G)} (hx : G.toSimpleGraph.IsIsolated x) :
    (G.induce {(x : α)}).IsConnectedComponentOf G := by
  have hV : V((G.connectedComponentOf x x.property).val) = {(x : α)} := by
    ext y
    rw [mem_vertexSet_connectedComponentOf_iff x.property, Set.mem_singleton_iff]
    constructor
    · intro hxy
      by_contra hne
      have hne' : x ≠ (⟨y, hxy.right_mem⟩ : V(G)) := by
        intro h
        exact hne (congrArg Subtype.val h).symm
      exact (SimpleGraph.not_reachable_of_neighborSet_left_eq_empty hne'
        hx.neighborSet_eq_empty) (toSimpleGraph_reachable_iff.mpr hxy)
    · rintro rfl
      exact Reachable.refl x.property
  rw [← hV]
  simpa only [connectedComponentOf, ConnectedComponent.coe_ofSimple,
    connectedComponentSubgraph, vertexSet_induce] using
    (G.connectedComponentOf x x.property).property

/-- Two vertices have the same connected component exactly when they are reachable from each
other. -/
@[simp]
theorem connectedComponentOf_eq_connectedComponentOf_iff {x y : α} (hx : x ∈ V(G))
    (hy : y ∈ V(G)) :
    G.connectedComponentOf x hx = G.connectedComponentOf y hy ↔ G.Reachable x y := by
  rw [← G.connectedComponentEquiv.injective.eq_iff, connectedComponentEquiv_apply,
    connectedComponentEquiv_apply, ConnectedComponent.toSimple_connectedComponentOf,
    ConnectedComponent.toSimple_connectedComponentOf, SimpleGraph.ConnectedComponent.eq,
    toSimpleGraph_reachable_iff]

/-- A connected-component subgraph is the component of each of its vertices. -/
theorem ConnectedComponent.eq_connectedComponentOf {C : G.ConnectedComponent} {x : α}
    (hx : x ∈ V(C.val)) : C = G.connectedComponentOf x (C.property.le.vertexSet_mono hx) :=
  eq_of_mem_of_mem hx (mem_vertexSet_connectedComponentOf_self _)

/-- The component of an actual vertex is the ambient graph induced on the vertices reachable
from it. -/
theorem connectedComponentOf_eq_induce_reachable {x : α} (hx : x ∈ V(G)) :
    (G.connectedComponentOf x hx).val = G.induce {y | G.Reachable x y} := by
  have hC : V((G.connectedComponentOf x hx).val) = {y | G.Reachable x y} := by
    ext y
    simpa only [Set.mem_ofPred_eq] using
      (mem_vertexSet_connectedComponentOf_iff (y := y) hx)
  calc
    (G.connectedComponentOf x hx).val = G.induce V((G.connectedComponentOf x hx).val) :=
      (G.connectedComponentOf x hx).property.isInducedSubgraph.eq_induce_vertexSet
    _ = G.induce {y | G.Reachable x y} := congrArg (fun S ↦ G.induce S) hC

/-! ### Isolated vertices -/

/-- The connected component of an actual vertex isolated in the underlying simple graph is the
graph induced on that vertex. In particular, the component retains every loop at the vertex. -/
@[simp]
theorem connectedComponentOf_eq_induce_singleton_of_isIsolated {x : α} (hx : x ∈ V(G))
    (hxi : G.toSimpleGraph.IsIsolated ⟨x, hx⟩) :
    (G.connectedComponentOf x hx).val = G.induce {x} := by
  rw [connectedComponentOf_eq_induce_reachable hx]
  simp_rw [reachable_iff_eq_of_isIsolated hx hxi, Set.ofPred_eq_eq_singleton']

/-- For an actual vertex, the induced singleton is a connected component exactly when the vertex
is isolated in the underlying simple graph. Loops are retained by the induced subgraph and ignored
by the isolation predicate. -/
@[simp]
theorem isConnectedComponentOf_induce_singleton_iff_isIsolated {x : α} (hx : x ∈ V(G)) :
    (G.induce {x}).IsConnectedComponentOf G ↔
      G.toSimpleGraph.IsIsolated ⟨x, hx⟩ := by
  constructor
  · intro hC
    apply SimpleGraph.IsIsolated.of_neighborSet_eq_empty
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    rw [SimpleGraph.mem_neighborSet] at hy
    have hy' : (y : α) ∈ V(G.induce {x}) :=
      hC.isClosedSubgraph.mem_vertexSet_of_reachable
        (by simp only [vertexSet_induce, Set.mem_singleton_iff])
        (toSimpleGraph_reachable_iff.mp hy.reachable)
    exact hy.ne' (Subtype.ext
      (by simpa only [vertexSet_induce, Set.mem_singleton_iff] using hy'))
  · intro hxi
    rw [← connectedComponentOf_eq_induce_singleton_of_isIsolated hx hxi]
    exact (G.connectedComponentOf x hx).property

/-- If every edge at a vertex `x` of a component is a loop, then `x` is the only vertex of the
component. -/
theorem IsConnectedComponentOf.vertexSet_eq_singleton {x : α} (hH : H.IsConnectedComponentOf G)
    (hx : x ∈ V(H)) (h : ∀ e, ¬G.IsNonloopAt e x) : V(H) = {x} := by
  have hxG : x ∈ V(G) := hH.le.vertexSet_mono hx
  have hiso : G.toSimpleGraph.IsIsolated ⟨x, hxG⟩ := fun y hxy ↦ by
    rw [toSimpleGraph_adj] at hxy
    obtain ⟨hne, e, he⟩ := hxy
    exact h e ⟨y, fun hy ↦ hne (Subtype.ext hy.symm), he⟩
  rw [hH.eq_of_mem_of_mem hiso.isConnectedComponentOf_induce_singleton hx (by simp),
    vertexSet_induce]

/-- A subgraph is a connected component exactly when it is induced on a component of the
underlying simple graph. -/
theorem isConnectedComponentOf_iff_exists_eq_connectedComponentSubgraph :
    H.IsConnectedComponentOf G ↔
      ∃ C : G.toSimpleGraph.ConnectedComponent, H = G.connectedComponentSubgraph C := by
  refine ⟨fun h ↦ ⟨ConnectedComponent.toSimple ⟨H, h⟩, ?_⟩, ?_⟩
  · exact (congrArg Subtype.val (ConnectedComponent.ofSimple_toSimple ⟨H, h⟩)).symm
  · rintro ⟨C, rfl⟩
    exact G.connectedComponentSubgraph_isConnectedComponentOf C

/-! ### Connectedness and the component count -/

/-- Multigraph connectedness agrees with connectedness of the underlying simple graph. -/
@[simp ←]
theorem connected_iff_toSimpleGraph_connected : G.Connected ↔ G.toSimpleGraph.Connected := by
  constructor
  · intro hG
    obtain ⟨x, hxG⟩ := hG.nonempty
    let vx : V(G) := ⟨x, hxG⟩
    refine (SimpleGraph.connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨vx⟩⟩
    let C := G.toSimpleGraph.connectedComponentMk v
    have hCeq : G.connectedComponentSubgraph C = G :=
      (hG.ext_of_isClosedSubgraph (G.connectedComponentSubgraph_isClosedSubgraph C)
        (G.connectedComponentVertexSet_nonempty C))
    apply SimpleGraph.ConnectedComponent.exact
    have hu : (u : α) ∈ connectedComponentVertexSet G C := by
      rw [← vertexSet_connectedComponentSubgraph, hCeq]
      exact u.property
    exact (mem_connectedComponentVertexSet_iff.mp hu).2
  · intro hG
    obtain ⟨v⟩ := hG.nonempty
    refine (connected_iff_forall_closed_ge (G := G) ⟨v, v.property⟩).2
      fun {H} hHG ⟨x, hxH⟩ ↦ ?_
    let vx : V(G) := ⟨x, hHG.le.vertexSet_mono hxH⟩
    have hle := connectedComponentSubgraph_le_of_isClosedSubgraph hHG
      SimpleGraph.ConnectedComponent.connectedComponentMk_mem (x := vx) hxH
    refine hHG.isInducedSubgraph.le_of_le_subset le_rfl fun y hy ↦ hle.vertexSet_mono ?_
    exact mem_connectedComponentVertexSet_iff.mpr
      ⟨hy, SimpleGraph.ConnectedComponent.sound (hG ⟨y, hy⟩ vx)⟩

/-- A set `A` of vertices of `G` induces a connected multigraph if and only if it induces a
connected subgraph of the simplification of `G`. -/
theorem connected_induce_iff_connected_toSimpleGraph_induce {A : Set α} (hA : A ⊆ V(G)) :
    (G.induce A).Connected ↔ (G.toSimpleGraph.induce (Subtype.val ⁻¹' A)).Connected := by
  rw [connected_iff_toSimpleGraph_connected]
  exact (G.toSimpleGraphInduceIso A hA).connected_iff

/-- A simple graph is connected exactly when it is connected as a multigraph. This includes the
case where the vertex type `α` is empty, when neither representation is connected. -/
@[simp]
theorem connected_ofSimpleGraph_iff (H : SimpleGraph α) :
    (Graph.ofSimpleGraph H).Connected ↔ H.Connected :=
  connected_iff_toSimpleGraph_connected.trans (toSimpleGraphOfSimpleGraphIso H).connected_iff

/-- A multigraph is connected exactly when it has an actual vertex and any two actual vertices
are reachable from each other. -/
theorem connected_iff_forall_reachable :
    G.Connected ↔ V(G).Nonempty ∧ ∀ ⦃x y : α⦄, x ∈ V(G) → y ∈ V(G) → G.Reachable x y := by
  rw [connected_iff_toSimpleGraph_connected, SimpleGraph.connected_iff, and_comm]
  refine and_congr Set.nonempty_coe_sort ⟨fun h x y hx hy ↦ ?_, fun h u v ↦ ?_⟩
  · exact toSimpleGraph_reachable_iff.mp (h ⟨x, hx⟩ ⟨y, hy⟩)
  · exact toSimpleGraph_reachable_iff.mpr (h u.property v.property)

/-- Any two actual vertices of a connected multigraph are reachable from each other. -/
theorem Connected.reachable (hG : G.Connected) {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G)) :
    G.Reachable x y :=
  (connected_iff_forall_reachable.mp hG).2 hx hy

/-- A connected multigraph whose actual vertices are exactly two distinct points has an edge
joining them. -/
theorem Connected.adj_of_vertexSet_eq_pair (hG : G.Connected) {x y : α} (hV : V(G) = {x, y})
    (hxy : x ≠ y) : G.Adj x y := by
  have hx : x ∈ V(G) := by simp [hV]
  have hy : y ∈ V(G) := by simp [hV]
  obtain ⟨p, hp⟩ := (hG.reachable hx hy).exists_isPath
  cases p with
  | nil => exact absurd rfl hxy
  | @cons _ z _ e he q =>
    -- The first edge of a path leaves `x`, so it ends at the only other vertex `y`.
    have hzx : z ≠ x := fun h ↦
      hp.start_notMem_support_tail (by simpa [h] using q.start_mem_support)
    have hz : z ∈ ({x, y} : Set α) := hV ▸ he.right_mem
    rcases hz with rfl | rfl
    · exact absurd rfl hzx
    · exact he.adj

/-- The union of two compatible connected multigraphs sharing an actual vertex is connected. -/
theorem Compatible.connected_union (h : G.Compatible H) (hG : G.Connected) (hH : H.Connected)
    (hinter : (V(G) ∩ V(H)).Nonempty) : h.union.Connected := by
  obtain ⟨z, hzG, hzH⟩ := hinter
  refine connected_iff_forall_reachable.mpr
    ⟨⟨z, h.vertexSet_union.symm ▸ Or.inl hzG⟩, fun x y hx hy ↦ ?_⟩
  have hreach : ∀ {w}, w ∈ V(h.union) → h.union.Reachable z w := by
    intro w hw
    rw [h.vertexSet_union] at hw
    rcases hw with hw | hw
    · exact (hG.reachable hzG hw).mono h.left_le_union
    · exact (hH.reachable hzH hw).mono h.right_le_union
  exact (hreach hx).symm.trans (hreach hy)

/-- The graph traced by a walk is connected. -/
theorem Walk.connected_walkGraph {x y : α} (p : G.Walk x y) : (G.walkGraph p).Connected := by
  rw [connected_iff_forall_reachable]
  refine ⟨⟨x, by simp⟩, fun a b ha hb ↦ ?_⟩
  exact p.reachable_walkGraph_of_mem_support
    (by simpa only [Walk.vertexSet_walkGraph, Set.mem_ofPred_eq] using ha)
    (by simpa only [Walk.vertexSet_walkGraph, Set.mem_ofPred_eq] using hb)

/-- Finitely many actual vertices give finitely many connected-component subgraphs. -/
instance [Finite V(G)] : Finite G.ConnectedComponent :=
  G.connectedComponentEquiv.finite_iff.mpr inferInstance

/-- A multigraph without actual vertices has no connected-component subgraphs. -/
instance [IsEmpty V(G)] : IsEmpty G.ConnectedComponent :=
  G.connectedComponentEquiv.isEmpty

/-- The number of connected-component subgraphs of `G`, or `0` if there are infinitely many. -/
noncomputable def componentCount (G : Graph α β) : Nat :=
  Nat.card G.ConnectedComponent

/-- The component count is the cardinality of the native component-subgraph type. -/
theorem componentCount_def :
    G.componentCount = Nat.card G.ConnectedComponent := (rfl)

/-- The component count is the number of connected components of the underlying simple graph. -/
theorem componentCount_eq_natCard_toSimpleGraph :
    G.componentCount = Nat.card G.toSimpleGraph.ConnectedComponent := by
  rw [componentCount_def]
  exact Nat.card_congr G.connectedComponentEquiv

/-- A colouring constant on the retained edges gives equal colours at adjacent vertices
of the underlying simple graph of the spanning restriction. -/
theorem eq_of_restrict_toSimpleGraph_adj (G : Graph α β) {A : Set E(G)} {C : Type*}
    {σ : V(G) → C} (hσ : ∀ e ∈ A, ∀ x y : V(G), G.IsLink e x y → σ x = σ y)
    {x y : V(G)} (hxy : (G.restrict (Subtype.val '' A)).toSimpleGraph.Adj x y) :
    σ x = σ y := by
  obtain ⟨e, he⟩ := hxy.2
  rw [restrict_isLink] at he
  obtain ⟨⟨f, hf, rfl⟩, hlink⟩ := he
  exact hσ f hf x y hlink

/-- Assigning colours to the components of a spanning edge restriction is equivalent to
colouring all vertices so that each retained edge is monochromatic. The forward map
gives each vertex the colour of its connected component. -/
def restrictComponentColoringEquiv (G : Graph α β) (A : Set E(G)) (C : Type*) :
    ((G.restrict (Subtype.val '' A)).toSimpleGraph.ConnectedComponent → C) ≃
      { σ : V(G) → C // ∀ e ∈ A, ∀ x y : V(G), G.IsLink e x y → σ x = σ y } :=
  (SimpleGraph.ConnectedComponent.funEquiv _ C).trans <| Equiv.subtypeEquivRight fun σ ↦
    ⟨fun h e he x y hxy ↦ by
      by_cases hne : x = y
      · rw [hne]
      · have hlink : (G.restrict (Subtype.val '' A)).IsLink e x y := by
          rw [restrict_isLink]
          exact ⟨⟨e, he, rfl⟩, hxy⟩
        exact h (hlink.toSimpleGraph_adj fun heq ↦ hne (Subtype.ext heq)),
     fun h _ _ hxy ↦ G.eq_of_restrict_toSimpleGraph_adj h hxy⟩

/-- The colouring induced by a component colouring evaluates at the vertex's component. -/
@[simp]
theorem restrictComponentColoringEquiv_apply (G : Graph α β) (A : Set E(G)) {C : Type*}
    (c : (G.restrict (Subtype.val '' A)).toSimpleGraph.ConnectedComponent → C) (x : V(G)) :
    (G.restrictComponentColoringEquiv A C c).val x =
      c ((G.restrict (Subtype.val '' A)).toSimpleGraph.connectedComponentMk x) := by
  -- `Equiv.trans` and `Equiv.subtypeEquivRight` unfold to `funEquiv` on the underlying values.
  exact SimpleGraph.ConnectedComponent.funEquiv_apply_coe _ c x

/-- The inverse component colouring takes the original vertex colour at its component. -/
@[simp]
theorem restrictComponentColoringEquiv_symm_apply_connectedComponentMk
    (G : Graph α β) (A : Set E(G)) {C : Type*}
    (σ : {σ : V(G) → C // ∀ e ∈ A, ∀ x y : V(G), G.IsLink e x y → σ x = σ y})
    (x : V(G)) :
    (G.restrictComponentColoringEquiv A C).symm σ
      ((G.restrict (Subtype.val '' A)).toSimpleGraph.connectedComponentMk x) = σ.val x := by
  -- `Equiv.trans` and `Equiv.subtypeEquivRight` unfold to `funEquiv` on the underlying values.
  exact SimpleGraph.ConnectedComponent.funEquiv_symm_apply_mk _ _ x

/-- If a spanning edge restriction has finitely many components, the number of vertex
colourings that are monochromatic on its retained edges is the number of colours raised to
the component count, with both cardinalities taken using `Nat.card`. -/
theorem natCard_colorings_eq_pow_componentCount (G : Graph α β) (A : Set E(G)) (C : Type*)
    [Finite (G.restrict (Subtype.val '' A)).ConnectedComponent] :
    Nat.card {σ : V(G) → C // ∀ e ∈ A, ∀ x y : V(G), G.IsLink e x y → σ x = σ y} =
      Nat.card C ^ (G.restrict (Subtype.val '' A)).componentCount := by
  have : Finite (G.restrict (Subtype.val '' A)).toSimpleGraph.ConnectedComponent :=
    Finite.of_equiv _ (G.restrict (Subtype.val '' A)).connectedComponentEquiv
  rw [← Nat.card_congr (G.restrictComponentColoringEquiv A C), Nat.card_fun,
    componentCount_eq_natCard_toSimpleGraph]

/-- The component count of a simple graph regarded as a multigraph is its usual number of
connected components. -/
theorem componentCount_ofSimpleGraph (H : SimpleGraph α) :
    (Graph.ofSimpleGraph H).componentCount = Nat.card H.ConnectedComponent := by
  rw [componentCount_eq_natCard_toSimpleGraph]
  exact Nat.card_congr (Graph.toSimpleGraphOfSimpleGraphIso H).connectedComponentEquiv

/-- A multigraph with finitely many components has no components exactly when it has no actual
vertices. -/
@[simp]
theorem componentCount_eq_zero_iff [Finite G.ConnectedComponent] :
    G.componentCount = 0 ↔ V(G) = ∅ := by
  simp [componentCount_def, Nat.card_eq_zero, not_infinite_iff_finite.mpr ‹_›,
    G.connectedComponentEquiv.isEmpty_congr, SimpleGraph.isEmpty_connectedComponent_iff]

/-- A multigraph has one component exactly when it is connected. -/
@[simp]
theorem componentCount_eq_one_iff : G.componentCount = 1 ↔ G.Connected := by
  rw [componentCount_eq_natCard_toSimpleGraph,
    SimpleGraph.card_connectedComponent_eq_one_iff, ← connected_iff_toSimpleGraph_connected]

/-- A multigraph with finitely many actual vertices has at most as many components as actual
vertices. -/
theorem componentCount_le_ncard_vertexSet [Finite V(G)] : G.componentCount ≤ V(G).ncard := by
  rw [componentCount_eq_natCard_toSimpleGraph, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_surjective G.toSimpleGraph.connectedComponentMk
    fun C ↦ C.ind fun v ↦ ⟨v, rfl⟩

/-! ### Subgraph inclusions -/

/-- Along a subgraph inclusion `H ≤ G`, the simple component of `z` in `H` maps to the simple
component of `w` in `G` exactly when `w` is reachable from `z` in `G`. -/
theorem map_toSimpleGraphHomOfLE_connectedComponentMk_eq_iff (hHG : H ≤ G) {z : V(H)}
    {w : V(G)} : (H.toSimpleGraph.connectedComponentMk z).map (toSimpleGraphHomOfLE hHG) =
      G.toSimpleGraph.connectedComponentMk w ↔ G.Reachable z w := by
  rw [SimpleGraph.ConnectedComponent.map_mk, toSimpleGraph_connectedComponentMk_eq_iff,
    coe_toSimpleGraphHomOfLE_apply]

/-- Along a subgraph inclusion `H ≤ G`, the simple components in `H` of `z` and `w` have the same
image exactly when `w` is reachable from `z` in `G`. -/
theorem map_toSimpleGraphHomOfLE_connectedComponentMk_eq_map_iff (hHG : H ≤ G) {z w : V(H)} :
    (H.toSimpleGraph.connectedComponentMk z).map (toSimpleGraphHomOfLE hHG) =
      (H.toSimpleGraph.connectedComponentMk w).map (toSimpleGraphHomOfLE hHG) ↔
        G.Reachable z w := by
  rw [SimpleGraph.ConnectedComponent.map_mk _ w,
    map_toSimpleGraphHomOfLE_connectedComponentMk_eq_iff, coe_toSimpleGraphHomOfLE_apply]

/-- A subgraph inclusion maps each native connected component to the ambient connected component
containing it. -/
def ConnectedComponent.mapOfLE (hHG : H ≤ G) : H.ConnectedComponent → G.ConnectedComponent :=
  fun C ↦ ConnectedComponent.ofSimple
    (SimpleGraph.ConnectedComponent.map (toSimpleGraphHomOfLE hHG) C.toSimple)

/-- The component containing a vertex maps along an inclusion to the ambient component containing
that vertex. -/
@[simp]
theorem ConnectedComponent.mapOfLE_connectedComponentOf (hHG : H ≤ G) {x : α}
    (hx : x ∈ V(H)) :
    ConnectedComponent.mapOfLE hHG (H.connectedComponentOf x hx) =
      G.connectedComponentOf x (hHG.vertexSet_mono hx) := by
  apply G.connectedComponentEquiv.injective
  simp only [ConnectedComponent.mapOfLE, connectedComponentEquiv_apply,
    ConnectedComponent.toSimple_ofSimple, ConnectedComponent.toSimple_connectedComponentOf]
  exact (map_toSimpleGraphHomOfLE_connectedComponentMk_eq_iff hHG).mpr
    (Reachable.refl (hHG.vertexSet_mono hx))

/-- Every vertex of a component remains in the ambient component obtained by mapping along a
subgraph inclusion. -/
theorem ConnectedComponent.mem_vertexSet_mapOfLE (hHG : H ≤ G) (C : H.ConnectedComponent)
    {x : α} (hx : x ∈ V(C.val)) : x ∈ V((ConnectedComponent.mapOfLE hHG C).val) := by
  have hxH : x ∈ V(H) := C.property.le.vertexSet_mono hx
  rw [C.eq_connectedComponentOf hx, ConnectedComponent.mapOfLE_connectedComponentOf]
  exact mem_vertexSet_connectedComponentOf_self (hHG.vertexSet_mono hxH)

/-- A component maps along a subgraph inclusion to exactly the ambient component containing all
of its vertices. -/
theorem ConnectedComponent.mapOfLE_eq_iff (hHG : H ≤ G) {C : H.ConnectedComponent}
    {D : G.ConnectedComponent} :
    ConnectedComponent.mapOfLE hHG C = D ↔ V(C.val) ⊆ V(D.val) := by
  constructor
  · intro h x hx
    rw [← h]
    exact C.mem_vertexSet_mapOfLE hHG hx
  · intro h
    obtain ⟨x, hx⟩ := C.property.nonempty
    exact ConnectedComponent.eq_of_mem_of_mem (C.mem_vertexSet_mapOfLE hHG hx) (h hx)

/-- A component containing a vertex of a subgraph lies in the range of the component map along
the subgraph inclusion. -/
theorem ConnectedComponent.exists_mapOfLE_eq_of_mem (hHG : H ≤ G)
    {C : G.ConnectedComponent} {x : α} (hxC : x ∈ V(C.val)) (hxH : x ∈ V(H)) :
    ∃ D, ConnectedComponent.mapOfLE hHG D = C := by
  refine ⟨H.connectedComponentOf x hxH, ?_⟩
  rw [ConnectedComponent.mapOfLE_connectedComponentOf]
  exact ConnectedComponent.eq_of_mem_of_mem
    (mem_vertexSet_connectedComponentOf_self (hHG.vertexSet_mono hxH)) hxC

/-- Mapping components along a spanning-subgraph inclusion is surjective. -/
theorem ConnectedComponent.mapOfLE_surjective (hHG : H ≤s G) :
    Function.Surjective (ConnectedComponent.mapOfLE hHG.le) := by
  intro C
  obtain ⟨x, hxC⟩ := C.property.nonempty
  exact C.exists_mapOfLE_eq_of_mem hHG.le hxC
    (hHG.vertexSet_eq.symm ▸ C.property.le.vertexSet_mono hxC)

/-- If deleting a finite set of vertices leaves finitely many connected components, then the
original graph also has finitely many connected components. -/
theorem finite_connectedComponent_of_finite_deleteVerts (S : Set α) [Finite S]
    [Finite (G.deleteVerts S).ConnectedComponent] : Finite G.ConnectedComponent := by
  classical
  let _ : Finite ↥(S ∩ V(G)) := Finite.of_injective
    (fun x : ↥(S ∩ V(G)) ↦ (⟨x.val, x.property.1⟩ : ↥S))
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  let f : ↥(S ∩ V(G)) ⊕ (G.deleteVerts S).ConnectedComponent → G.ConnectedComponent
    | Sum.inl x => G.connectedComponentOf x.val x.property.2
    | Sum.inr C => ConnectedComponent.mapOfLE deleteVerts_le C
  apply Finite.of_surjective f
  intro C
  obtain ⟨x, hxC⟩ := C.property.nonempty
  have hxG : x ∈ V(G) := C.property.le.vertexSet_mono hxC
  by_cases hxS : x ∈ S
  · refine ⟨Sum.inl ⟨x, hxS, hxG⟩, ?_⟩
    exact ConnectedComponent.eq_of_mem_of_mem
      (mem_vertexSet_connectedComponentOf_self hxG) hxC
  · have hx : x ∈ V(G.deleteVerts S) := by simp [hxG, hxS]
    obtain ⟨D, hD⟩ := C.exists_mapOfLE_eq_of_mem deleteVerts_le hxC hx
    exact ⟨Sum.inr D, hD⟩

/-! ### Basic examples -/

/-- The empty graph has no connected components. -/
@[simp]
theorem componentCount_bot : (⊥ : Graph α β).componentCount = 0 := by
  have : Finite V((⊥ : Graph α β)) := by rw [vertexSet_bot]; infer_instance
  exact componentCount_eq_zero_iff.mpr vertexSet_bot

/-- A graph with a single actual vertex is connected, whatever loops it carries. -/
theorem connected_of_vertexSet_eq_singleton {x : α} (h : V(G) = {x}) : G.Connected := by
  rw [connected_iff_toSimpleGraph_connected]
  have : Nonempty V(G) := ⟨⟨x, h ▸ Set.mem_singleton x⟩⟩
  have : Subsingleton V(G) := by rw [h]; infer_instance
  exact .of_subsingleton

/-- A graph with a single actual vertex has exactly one component, whatever loops it carries. -/
theorem componentCount_eq_one_of_vertexSet_eq_singleton {x : α} (h : V(G) = {x}) :
    G.componentCount = 1 :=
  componentCount_eq_one_iff.mpr (connected_of_vertexSet_eq_singleton h)

/-- A single isolated vertex is one connected component. -/
@[simp]
theorem componentCount_noEdge_singleton (x : α) : (noEdge {x} β).componentCount = 1 :=
  componentCount_eq_one_of_vertexSet_eq_singleton (vertexSet_noEdge _ _)

/-- Two vertices joined by a nonempty set of edges form one component.  When `x = y` the edges
are loops at a single vertex; otherwise they are parallel edges joining `x` to `y`. -/
@[simp]
theorem componentCount_banana {x y : α} {F : Set β} (hF : F.Nonempty) :
    (banana x y F).componentCount = 1 := by
  obtain ⟨e, he⟩ := hF
  rw [componentCount_eq_one_iff, connected_iff_toSimpleGraph_connected]
  refine (SimpleGraph.connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨⟨x, by simp⟩⟩⟩
  by_cases huv : u = v
  · exact huv ▸ SimpleGraph.Reachable.rfl
  refine SimpleGraph.Adj.reachable ⟨huv, e, ?_⟩
  obtain ⟨u, hu⟩ := u
  obtain ⟨v, hv⟩ := v
  simp only [vertexSet_banana, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  simp only [Subtype.mk.injEq] at huv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all

end

end Graph

namespace SimpleGraph.Subgraph

/-- `S.toGraph` is connected as a multigraph if and only if `S` is connected as a simple-graph
subgraph. -/
@[simp]
theorem connected_toGraph_iff {α : Type u} {H : SimpleGraph α} {S : H.Subgraph} :
    S.toGraph.Connected ↔ S.Connected := by
  rw [Graph.connected_iff_toSimpleGraph_connected, ← S.toSimpleGraphToGraphIso.symm.connected_iff,
    ← Subgraph.connected_iff']

end SimpleGraph.Subgraph
