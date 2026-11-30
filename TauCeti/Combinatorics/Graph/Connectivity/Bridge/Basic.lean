/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Graph.Simple
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps

import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Bridges and forests of multigraphs

Mathlib defines a bridge of a multigraph `G : Graph α β` as an edge `e` forming a singleton edge
cut, `Graph.IsBridge`.  This file characterizes bridges through edge-labelled walks:

* `Graph.IsLink.isBridge_iff_not_reachable_deleteEdges`: an edge joining `x` and `y` is a bridge
  exactly when `x` and `y` are not reachable from each other once the edge is deleted.
* `Graph.isBridge_iff_exists_not_reachable_deleteEdges`: the same criterion with the ends of the
  edge quantified existentially.
* `Graph.IsLink.isBridge_iff_forall_walk_mem_edges`: equivalently, every walk between the ends of
  the edge traverses it.
* `Graph.isBridge_iff_forall_cycle_notMem`: an actual edge is a bridge exactly when it lies on no
  cycle.

Consequently loops are never bridges, and neither is an edge having a distinct parallel edge.

Deleting an edge joining `x` and `y` affects only the connected component containing them:
`Graph.IsLink.reachable_iff_reachable_deleteEdges_or` shows that this component splits into the
components of `x` and of `y` in the deletion, which are distinct exactly when the edge is a
bridge, and `Graph.IsLink.reachable_deleteEdges_iff_of_not_reachable` that reachability elsewhere
is unchanged.  Counting components, `Graph.isBridge_iff_componentCount_deleteEdges_eq_add_one`
shows that, when there are finitely many components, an edge is a bridge exactly when deleting it
increases the number of connected components by one; deleting any other edge leaves the number
unchanged (`Graph.componentCount_deleteEdges_of_not_isBridge`).  Collecting the bridges into
`Graph.bridgeSet`, `Graph.componentCount_deleteEdges_of_subset_bridgeSet_of_finite` shows that,
with finitely many components, deleting a finite set of bridges adds one component per deleted
bridge.  With finitely many actual vertices, `G` has finitely many bridges
(`Graph.finite_bridgeSet`) and deleting all of them leaves exactly
`G.componentCount + G.bridgeSet.ncard` components (`Graph.componentCount_deleteEdges_bridgeSet`).
Deleting every bridge leaves a graph without bridges
(`Graph.not_isBridge_deleteEdges_bridgeSet`).

A multigraph is a forest, `Graph.IsForest`, when it has no cycles; since loops and pairs of
parallel edges are cycles of multigraphs, a forest has neither.
`Graph.isForest_iff_forall_isBridge` shows that a multigraph is a forest exactly when every actual
edge is a bridge.  In a forest, a walk is a path exactly when it is a trail
(`Graph.IsForest.isPath_iff_isTrail`).  Only the component counts assume finiteness: of the
components when deleting one bridge or finitely many bridges, and of the actual vertices when
deleting all bridges; the other statements need no finiteness assumptions.

The statements follow the corresponding results for simple graphs in Mathlib,
`SimpleGraph.isBridge_iff`, `SimpleGraph.isBridge_iff_forall_walk_mem_edges`,
`SimpleGraph.isBridge_iff_forall_cycle_notMem`, `SimpleGraph.IsBridge.notMem_edges_of_isCycle`,
`SimpleGraph.isAcyclic_iff_forall_isBridge`, `SimpleGraph.IsAcyclic.isPath_iff_isTrail`, and
`SimpleGraph.IsAcyclic.anti`, adapted to multigraphs whose walks record edge identities. The proof
of `Graph.isForest_iff_forall_isBridge` is adapted from Mathlib's proof of
`SimpleGraph.isAcyclic_iff_forall_isBridge`.
-/

public section

open Set

universe u v

namespace Graph

variable {α : Type u} {β : Type v} {G H : Graph α β} {e f : β} {x y u w : α}

/-! ### Bridges and deletion -/

/-- The ends of a link of a bridge are not reachable from each other once the bridge is
deleted. -/
theorem IsBridge.not_reachable_deleteEdges (he : G.IsBridge e) (h : G.IsLink e x y) :
    ¬ (G.deleteEdges {e}).Reachable x y := by
  obtain ⟨S, -, hS, hx, hy⟩ := he.isEdgeCut_singleton.exists_of_isLink h (mem_singleton e)
  exact hS ▸ G.not_reachable_deleteEdges_edgeCut hx hy

/-- An edge joining `x` and `y` is a bridge exactly when deleting it leaves `y` unreachable
from `x`. -/
theorem IsLink.isBridge_iff_not_reachable_deleteEdges (h : G.IsLink e x y) :
    G.IsBridge e ↔ ¬ (G.deleteEdges {e}).Reachable x y := by
  refine ⟨fun he ↦ he.not_reachable_deleteEdges h, fun hxy ↦ ?_⟩
  refine isEdgeCut_iff.mpr ⟨{z | (G.deleteEdges {e}).Reachable x z}, subset_antisymm ?_ ?_⟩
  · exact G.edgeCut_setOf_reachable_deleteEdges_subset {e} x
  · rw [singleton_subset_iff, Graph.mem_edgeCut_iff]
    refine ⟨x, y, h, Reachable.refl ?_, hxy⟩
    rw [vertexSet_deleteEdges]
    exact h.left_mem

/-- An edge is a bridge exactly when it links two vertices that are not reachable from each other
once it is deleted. -/
theorem isBridge_iff_exists_not_reachable_deleteEdges :
    G.IsBridge e ↔ ∃ x y, G.IsLink e x y ∧ ¬ (G.deleteEdges {e}).Reachable x y := by
  refine ⟨fun he ↦ ?_, fun ⟨_, _, h, hxy⟩ ↦ h.isBridge_iff_not_reachable_deleteEdges.mpr hxy⟩
  obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet he.mem_edgeSet
  exact ⟨x, y, h, he.not_reachable_deleteEdges h⟩

/-- An edge joining `x` and `y` is a bridge exactly when every walk from `x` to `y` traverses
it. -/
theorem IsLink.isBridge_iff_forall_walk_mem_edges (h : G.IsLink e x y) :
    G.IsBridge e ↔ ∀ p : G.Walk x y, e ∈ p.edges := by
  rw [h.isBridge_iff_not_reachable_deleteEdges, reachable_deleteEdges_iff_exists_walk]
  simp only [mem_singleton_iff, h.left_mem, true_and, not_exists, not_forall, not_not]
  exact forall_congr' fun p ↦ ⟨fun ⟨_, hf, hfe⟩ ↦ hfe ▸ hf, fun he ↦ ⟨e, he, rfl⟩⟩

/-- A loop is never a bridge. -/
theorem IsLoopAt.not_isBridge (h : G.IsLoopAt e x) : ¬ G.IsBridge e := fun he ↦ by
  obtain ⟨S, -, hS⟩ := he.isEdgeCut_singleton.exists_edgeCut
  exact h.notMem_edgeCut (hS ▸ mem_singleton e)

/-- An edge with a distinct parallel edge is not a bridge. -/
theorem IsLink.not_isBridge_of_isLink_of_ne (he : G.IsLink e x y) (hf : G.IsLink f x y)
    (hfe : f ≠ e) : ¬ G.IsBridge e := by
  rw [he.isBridge_iff_not_reachable_deleteEdges, not_not]
  apply IsLink.reachable (e := f)
  rw [deleteEdges_isLink]
  exact ⟨hf, hfe⟩

/-- The set of bridges of `G`. -/
def bridgeSet (G : Graph α β) : Set β := {e | G.IsBridge e}

@[simp]
theorem mem_bridgeSet : e ∈ G.bridgeSet ↔ G.IsBridge e := Iff.rfl

/-- Every bridge is an actual edge. -/
theorem bridgeSet_subset_edgeSet (G : Graph α β) : G.bridgeSet ⊆ E(G) :=
  fun _ he ↦ IsBridge.mem_edgeSet he

/-- The ends of an edge that is not a bridge remain reachable from each other after deleting
all bridges. -/
theorem IsLink.reachable_deleteEdges_bridgeSet (h : G.IsLink e x y) (he : ¬ G.IsBridge e) :
    (G.deleteEdges G.bridgeSet).Reachable x y :=
  IsLink.reachable (e := e) ((deleteEdges_isLink ..).mpr ⟨h, he⟩)

/-! ### Bridges and connected components -/

/-- The map from components after deleting `e` to components of the original graph. -/
noncomputable def deleteEdgeComponentMap (G : Graph α β) (e : β) :
    (G.deleteEdges {e}).ConnectedComponent → G.ConnectedComponent :=
  ConnectedComponent.mapOfLE deleteEdges_le

/-- The component of a vertex after edge deletion maps to its component in the original graph. -/
@[simp]
theorem deleteEdgeComponentMap_connectedComponentOf (G : Graph α β) (e : β) (z : α)
    (hz : z ∈ V(G.deleteEdges {e})) :
    G.deleteEdgeComponentMap e ((G.deleteEdges {e}).connectedComponentOf z hz) =
      G.connectedComponentOf z (deleteEdges_le.vertexSet_mono hz) :=
  ConnectedComponent.mapOfLE_connectedComponentOf deleteEdges_le hz

/-- Deleting one edge does not remove any connected component: every original component is the
image of a component after deletion. -/
theorem deleteEdgeComponentMap_surjective (G : Graph α β) (e : β) :
    Function.Surjective (G.deleteEdgeComponentMap e) := by
  intro C
  obtain ⟨z, hzC⟩ := C.property.nonempty
  have hzG : z ∈ V(G) := C.property.le.vertexSet_mono hzC
  have hz : z ∈ V(G.deleteEdges {e}) := by simpa using hzG
  refine ⟨(G.deleteEdges {e}).connectedComponentOf z hz, ?_⟩
  rw [deleteEdgeComponentMap_connectedComponentOf]
  exact ConnectedComponent.eq_of_mem_of_mem
    (mem_vertexSet_connectedComponentOf_self hzG) hzC

/-- The components after deleting an edge that map to the original component of its ends are
exactly the components containing the two ends. They may coincide when the edge is not a bridge. -/
theorem IsLink.deleteEdgeComponentMap_eq_iff (h : G.IsLink e x y)
    (C : (G.deleteEdges {e}).ConnectedComponent) :
    G.deleteEdgeComponentMap e C = G.connectedComponentOf x h.left_mem ↔
      C = (G.deleteEdges {e}).connectedComponentOf x (by simpa using h.left_mem) ∨
      C = (G.deleteEdges {e}).connectedComponentOf y (by simpa using h.right_mem) := by
  have hx : x ∈ V(G.deleteEdges {e}) := by simpa using h.left_mem
  have hy : y ∈ V(G.deleteEdges {e}) := by simpa using h.right_mem
  constructor
  · intro hC
    obtain ⟨z, hzC⟩ := C.property.nonempty
    have hz : z ∈ V(G.deleteEdges {e}) := C.property.le.vertexSet_mono hzC
    have hxz : G.Reachable x z := by
      apply Reachable.symm
      rw [← connectedComponentOf_eq_connectedComponentOf_iff
        (deleteEdges_le.vertexSet_mono hz) h.left_mem]
      calc
        G.connectedComponentOf z (deleteEdges_le.vertexSet_mono hz) =
            G.deleteEdgeComponentMap e
              ((G.deleteEdges {e}).connectedComponentOf z hz) :=
          (deleteEdgeComponentMap_connectedComponentOf G e z hz).symm
        _ = G.deleteEdgeComponentMap e C :=
          congrArg (G.deleteEdgeComponentMap e) (C.eq_connectedComponentOf hzC).symm
        _ = G.connectedComponentOf x h.left_mem := hC
    rcases h.reachable_iff_reachable_deleteEdges_or.mp hxz with hxz | hyz
    · left
      rw [C.eq_connectedComponentOf hzC,
        connectedComponentOf_eq_connectedComponentOf_iff hz hx]
      exact hxz.symm
    · right
      rw [C.eq_connectedComponentOf hzC,
        connectedComponentOf_eq_connectedComponentOf_iff hz hy]
      exact hyz.symm
  · rintro (rfl | rfl)
    · exact deleteEdgeComponentMap_connectedComponentOf G e x hx
    · rw [deleteEdgeComponentMap_connectedComponentOf,
        connectedComponentOf_eq_connectedComponentOf_iff]
      exact h.reachable.symm

/-- An edge is a bridge exactly when deleting it puts its two ends in distinct connected
components. -/
theorem IsLink.isBridge_iff_connectedComponentOf_deleteEdges_ne (h : G.IsLink e x y) :
    G.IsBridge e ↔
      (G.deleteEdges {e}).connectedComponentOf x (by simpa using h.left_mem) ≠
        (G.deleteEdges {e}).connectedComponentOf y (by simpa using h.right_mem) := by
  rw [h.isBridge_iff_not_reachable_deleteEdges, ne_eq,
    connectedComponentOf_eq_connectedComponentOf_iff]

/-- Deleting an edge that is not a bridge does not change reachability. -/
theorem reachable_deleteEdges_iff_of_not_isBridge (he : ¬ G.IsBridge e) :
    (G.deleteEdges {e}).Reachable u v ↔ G.Reachable u v := by
  refine ⟨Reachable.mono deleteEdges_le, fun huv ↦ ?_⟩
  by_cases heG : e ∈ E(G)
  · obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet heG
    have hxy : (G.deleteEdges {e}).Reachable x y := by
      simpa [h.isBridge_iff_not_reachable_deleteEdges] using he
    refine (h.reachable_deleteEdges_or_reachable huv).elim id fun hux ↦ ?_
    have hvx : G.Reachable v x := huv.symm.trans hux
    -- Both `u` and `v` lie on the side of `x` or of `y`, which are joined in the deletion.
    have hside : ∀ {w}, G.Reachable w x → (G.deleteEdges {e}).Reachable x w := fun hw ↦
      (h.reachable_iff_reachable_deleteEdges_or.mp hw.symm).elim id hxy.trans
    exact (hside hux).symm.trans (hside hvx)
  · obtain ⟨hu, ⟨p⟩⟩ := reachable_def.mp huv
    exact reachable_deleteEdges_iff_exists_walk.mpr
      ⟨hu, p, fun f hf hfe ↦ heG (hfe ▸ p.edges_subset_edgeSet hf)⟩

/-- Deleting an edge that is not a bridge leaves the number of connected components unchanged. -/
theorem componentCount_deleteEdges_of_not_isBridge (he : ¬ G.IsBridge e) :
    (G.deleteEdges {e}).componentCount = G.componentCount := by
  have hle : G.deleteEdges {e} ≤ G := deleteEdges_le
  rw [componentCount_eq_natCard_toSimpleGraph, componentCount_eq_natCard_toSimpleGraph]
  refine Nat.card_congr (Equiv.ofBijective
    (SimpleGraph.ConnectedComponent.map (toSimpleGraphHomOfLE hle)) ⟨fun C D hCD ↦ ?_, fun C ↦ ?_⟩)
  · induction C using SimpleGraph.ConnectedComponent.ind with | h z => ?_
    induction D using SimpleGraph.ConnectedComponent.ind with | h w => ?_
    rw [toSimpleGraph_connectedComponentMk_eq_iff, reachable_deleteEdges_iff_of_not_isBridge he]
    exact (map_toSimpleGraphHomOfLE_connectedComponentMk_eq_map_iff hle).mp hCD
  · induction C using SimpleGraph.ConnectedComponent.ind with | h z => ?_
    exact ⟨_, (map_toSimpleGraphHomOfLE_connectedComponentMk_eq_iff hle).mpr
      (Reachable.refl z.property)⟩

/-- Deleting a bridge increases the number of connected components by exactly one: the
component containing its ends splits into the components of its two ends, and every other
component is unchanged. -/
theorem IsBridge.componentCount_deleteEdges [Finite G.ConnectedComponent] (he : G.IsBridge e) :
    (G.deleteEdges {e}).componentCount = G.componentCount + 1 := by
  classical
  obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet he.mem_edgeSet
  have hle : G.deleteEdges {e} ≤ G := deleteEdges_le
  let mk := (G.deleteEdges {e}).toSimpleGraph.connectedComponentMk
  let A := mk ⟨y, by simpa using h.right_mem⟩
  -- A vertex reachable from `x` but outside the component of `y` stays reachable from `x`.
  have hside : ∀ {z}, mk z ≠ A → G.Reachable x z → (G.deleteEdges {e}).Reachable x z :=
    fun hz hxz ↦ (h.reachable_iff_reachable_deleteEdges_or.mp hxz).resolve_right fun hyz ↦
      hz (toSimpleGraph_connectedComponentMk_eq_iff.mpr hyz.symm)
  -- Away from the component of `y` in the deletion, the induced map of components is bijective.
  let ψ : {C // C ≠ A} → G.toSimpleGraph.ConnectedComponent :=
    fun C ↦ SimpleGraph.ConnectedComponent.map (toSimpleGraphHomOfLE hle) C
  have hψ : Function.Bijective ψ := by
    refine ⟨fun ⟨C, hC⟩ ⟨D, hD⟩ hCD ↦ ?_, fun C ↦ ?_⟩
    · induction C using SimpleGraph.ConnectedComponent.ind with | h z => ?_
      induction D using SimpleGraph.ConnectedComponent.ind with | h w => ?_
      have hzw : G.Reachable z w :=
        (map_toSimpleGraphHomOfLE_connectedComponentMk_eq_map_iff hle).mp hCD
      rw [Subtype.mk.injEq]
      refine toSimpleGraph_connectedComponentMk_eq_iff.mpr
        ((h.reachable_deleteEdges_or_reachable hzw).elim id fun hzx ↦ ?_)
      exact (hside hC hzx.symm).symm.trans (hside hD (hzx.symm.trans hzw))
    · induction C using SimpleGraph.ConnectedComponent.ind with | h z => ?_
      by_cases hz : mk ⟨z, by simp⟩ = A
      · refine ⟨⟨mk ⟨x, by simpa using h.left_mem⟩,
          fun hxA ↦ he.not_reachable_deleteEdges h
            (toSimpleGraph_connectedComponentMk_eq_iff.mp hxA)⟩,
          (map_toSimpleGraphHomOfLE_connectedComponentMk_eq_iff hle).mpr ?_⟩
        exact h.reachable.trans ((toSimpleGraph_connectedComponentMk_eq_iff.mp hz).symm.mono hle)
      · refine ⟨⟨_, hz⟩, ?_⟩
        exact (map_toSimpleGraphHomOfLE_connectedComponentMk_eq_iff hle).mpr
          (Reachable.refl z.property)
  have : Finite G.toSimpleGraph.ConnectedComponent := Finite.of_equiv _ G.connectedComponentEquiv
  have : Finite {C // C ≠ A} := Finite.of_equiv _ (Equiv.ofBijective ψ hψ).symm
  rw [componentCount_eq_natCard_toSimpleGraph, componentCount_eq_natCard_toSimpleGraph,
    ← Nat.card_congr (Equiv.optionSubtypeNe A), Finite.card_option,
    Nat.card_congr (Equiv.ofBijective ψ hψ)]

/-- **Bridges by component counts.**  With finitely many connected components, an edge is a
bridge exactly when deleting it increases the number of connected components by one. -/
theorem isBridge_iff_componentCount_deleteEdges_eq_add_one [Finite G.ConnectedComponent] :
    G.IsBridge e ↔ (G.deleteEdges {e}).componentCount = G.componentCount + 1 :=
  ⟨IsBridge.componentCount_deleteEdges, fun h ↦ by_contra fun he ↦ by
    simp [componentCount_deleteEdges_of_not_isBridge he] at h⟩

/-- With finitely many connected components, deleting a finite set of bridges increases the
number of connected components by the number of deleted bridges. -/
theorem componentCount_deleteEdges_of_subset_bridgeSet_of_finite [Finite G.ConnectedComponent]
    {F : Set β} (hF : F ⊆ G.bridgeSet) (hFfin : F.Finite) :
    (G.deleteEdges F).componentCount = G.componentCount + F.ncard := by
  induction F, hFfin using Set.Finite.induction_on with
  | empty => simp
  | @insert e F heF hFfin ih =>
    have he : G.IsBridge e := hF (mem_insert e F)
    -- A bridge of `G` remains a bridge after deleting other edges.
    have he' : (G.deleteEdges F).IsBridge e :=
      he.anti_of_mem deleteEdges_le (by simpa using ⟨he.mem_edgeSet, heF⟩)
    have hcount := ih ((subset_insert e F).trans hF)
    -- The ends of `e` are vertices, so the count is positive and hence the components finite.
    have hG : G.componentCount ≠ 0 := by
      obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet he.mem_edgeSet
      rw [Ne, componentCount_eq_zero_iff]
      exact (nonempty_of_mem h.left_mem).ne_empty
    have : Finite (G.deleteEdges F).ConnectedComponent :=
      Nat.finite_of_card_ne_zero (by rw [← componentCount_def, hcount]; omega)
    rw [ncard_insert_of_notMem heF hFfin, ← union_singleton, ← deleteEdges_deleteEdges,
      he'.componentCount_deleteEdges, hcount, add_assoc]

/-- A multigraph with finitely many actual vertices has finitely many bridges. -/
theorem finite_bridgeSet [Finite V(G)] : G.bridgeSet.Finite := by
  by_contra h
  obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_ncard_eq h (V(G).ncard + 1)
  have hFfin : F.Finite := finite_of_ncard_pos (by omega)
  have : Finite V(G.deleteEdges F) := by rwa [vertexSet_deleteEdges]
  have hle := (G.deleteEdges F).componentCount_le_ncard_vertexSet
  rw [componentCount_deleteEdges_of_subset_bridgeSet_of_finite hF hFfin,
    vertexSet_deleteEdges] at hle
  omega

/-- With finitely many actual vertices, deleting a set of bridges increases the number of connected
components by the number of deleted bridges. -/
theorem componentCount_deleteEdges_of_subset_bridgeSet [Finite V(G)] {F : Set β}
    (hF : F ⊆ G.bridgeSet) : (G.deleteEdges F).componentCount = G.componentCount + F.ncard :=
  componentCount_deleteEdges_of_subset_bridgeSet_of_finite hF (finite_bridgeSet.subset hF)

/-- **Counting bridges.**  With finitely many actual vertices, deleting all bridges leaves as
many connected components as `G` has components and bridges together. -/
theorem componentCount_deleteEdges_bridgeSet [Finite V(G)] :
    (G.deleteEdges G.bridgeSet).componentCount = G.componentCount + G.bridgeSet.ncard :=
  componentCount_deleteEdges_of_subset_bridgeSet subset_rfl

/-! ### Bridges and cycles -/

/-- A bridge lies on no closed trail. -/
theorem IsBridge.notMem_edges_of_isTrail (he : G.IsBridge e) {p : G.Walk u u}
    (hp : p.IsTrail) : e ∉ p.edges := by
  intro hep
  obtain ⟨x, y, h, q, r, rfl⟩ := Walk.mem_edges_iff_exists_append.mp hep
  rw [Walk.isTrail_def, Walk.edges_append, Walk.edges_cons] at hp
  have hq : e ∉ q.edges := fun heq ↦ List.disjoint_of_nodup_append hp heq (by simp)
  have hr : e ∉ r.edges := ((List.nodup_append.mp hp).2.1).notMem
  rw [(h.symm).isBridge_iff_forall_walk_mem_edges] at he
  simpa [Walk.edges_append, hq, hr] using he (r.append q)

/-- A bridge lies on no cycle. -/
theorem IsBridge.notMem_edges_of_isCycle (he : G.IsBridge e) {p : G.Walk u u}
    (hp : p.IsCycle) : e ∉ p.edges :=
  he.notMem_edges_of_isTrail hp.isTrail

/-- An actual edge is a bridge exactly when it lies on no cycle. -/
theorem isBridge_iff_forall_cycle_notMem (he : e ∈ E(G)) :
    G.IsBridge e ↔ ∀ ⦃u : α⦄ (p : G.Walk u u), p.IsCycle → e ∉ p.edges := by
  refine ⟨fun hb _ _ hp ↦ hb.notMem_edges_of_isCycle hp, fun hcyc ↦ ?_⟩
  obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet he
  rw [h.isBridge_iff_not_reachable_deleteEdges]
  intro hr
  classical
  obtain ⟨-, q, hq⟩ := reachable_deleteEdges_iff_exists_walk.mp hr.symm
  refine hcyc (.cons e h q.bypass) ?_ (by simp)
  exact (Walk.cons_isCycle_iff ..).mpr
    ⟨q.bypass_isPath, fun hm ↦ hq e (q.edges_bypass_subset_edges hm) rfl⟩

/-- An edge on a cycle in a subgraph is not a bridge in the containing graph. -/
theorem Walk.IsCycle.not_isBridge_of_le {K : Graph α β} (hKG : K ≤ G)
    {p : K.Walk x x} (hp : p.IsCycle) (he : e ∈ p.edges) : ¬ G.IsBridge e := by
  intro hbridge
  exact hbridge.notMem_edges_of_isCycle (hp.mapLe hKG) (by
    simpa only [Walk.edges_mapLe_eq_edges] using he)

/-- No edge of the graph traced by a cycle is a bridge. -/
theorem Walk.IsCycle.not_isBridge_walkGraph {p : G.Walk x x} (hp : p.IsCycle)
    (e : β) : ¬ (G.walkGraph p).IsBridge e := by
  intro he
  have hpos : 0 < p.length := Nat.pos_of_ne_zero fun h ↦ hp.not_nil (Walk.length_eq_zero_iff.mp h)
  let q := p.transfer (p.walkGraph_le_of_pos hpos) fun f hf ↦
    (p.mem_edgeSet_walkGraph f).mpr hf
  have hq : q.IsCycle := (Walk.isCycle_transfer (p.walkGraph_le_of_pos hpos) p _).mpr hp
  exact hq.not_isBridge_of_le le_rfl (by
    simpa only [q, Walk.edges_transfer] using (p.mem_edgeSet_walkGraph e).mp he.mem_edgeSet) he

/-- Deleting all bridges leaves a graph without bridges. -/
theorem not_isBridge_deleteEdges_bridgeSet (G : Graph α β) (e : β) :
    ¬ (G.deleteEdges G.bridgeSet).IsBridge e := by
  intro he
  obtain ⟨heG, hnb⟩ : e ∈ E(G) ∧ ¬ G.IsBridge e := by simpa using he.mem_edgeSet
  -- A non-bridge lies on a cycle of `G`, which uses no bridge and so survives the deletion.
  obtain ⟨u, p, hp, hep⟩ : ∃ u, ∃ p : G.Walk u u, p.IsCycle ∧ e ∈ p.edges := by
    simpa [isBridge_iff_forall_cycle_notMem heG] using hnb
  have hpD : ∀ f ∈ p.edges, f ∈ E(G.deleteEdges G.bridgeSet) := fun f hf ↦ by
    simpa using ⟨p.edges_subset_edgeSet hf, fun hfb ↦ hfb.notMem_edges_of_isCycle hp hf⟩
  exact he.notMem_edges_of_isCycle ((Walk.isCycle_transfer deleteEdges_le p hpD).mpr hp)
    (by simpa using hep)

/-! ### Forests -/

/-- A multigraph is a forest if it has no cycles. Loops and pairs of distinct parallel edges
form cycles, so a forest has neither. -/
def IsForest (G : Graph α β) : Prop := ∀ ⦃u : α⦄ (p : G.Walk u u), ¬ p.IsCycle

theorem isForest_def : G.IsForest ↔ ∀ ⦃u : α⦄ (p : G.Walk u u), ¬ p.IsCycle := Iff.rfl

/-- A multigraph is a forest exactly when every actual edge is a bridge. -/
theorem isForest_iff_forall_isBridge : G.IsForest ↔ ∀ ⦃e⦄, e ∈ E(G) → G.IsBridge e := by
  refine ⟨fun hG e he ↦ (isBridge_iff_forall_cycle_notMem he).mpr fun _ p hp ↦ (hG p hp).elim,
    fun hG u p hp ↦ ?_⟩
  obtain ⟨e, he⟩ := p.edges.exists_mem_of_ne_nil <| by simp [hp.not_nil]
  exact (hG (p.edges_subset_edgeSet he)).notMem_edges_of_isCycle hp he

/-- Every actual edge of a forest is a bridge. -/
theorem IsForest.isBridge (hG : G.IsForest) (he : e ∈ E(G)) : G.IsBridge e :=
  isForest_iff_forall_isBridge.mp hG he

/-- A subgraph of a forest is a forest. -/
theorem IsForest.anti (hHG : H ≤ G) (hG : G.IsForest) : H.IsForest :=
  fun _ p hp ↦ hG (p.mapLe hHG) ((Walk.isCycle_mapLe hHG p).mpr hp)

/-- A forest has no loops. -/
theorem IsForest.loopless (hG : G.IsForest) : G.Loopless where
  not_isLoopAt _ _ h := hG h.toWalk h.isCycle_toWalk

/-- Two edges of a forest joining the same ends are equal. -/
theorem IsForest.eq_of_isLink (hG : G.IsForest) (he : G.IsLink e x y) (hf : G.IsLink f x y) :
    f = e := by
  by_contra hfe
  exact he.not_isBridge_of_isLink_of_ne hf hfe (hG.isBridge he.edge_mem)

/-- In a forest, a walk is a path exactly when it traverses no edge identity more than once. -/
theorem IsForest.isPath_iff_isTrail (hG : G.IsForest) (p : G.Walk x y) :
    p.IsPath ↔ p.IsTrail := by
  refine ⟨Walk.IsPath.isTrail, fun hp ↦ ?_⟩
  induction p with
  | nil => simp
  | @cons x y z e h p ih =>
      rw [Walk.isTrail_cons] at hp
      rw [Walk.isPath_cons]
      refine ⟨ih hp.1, fun hx ↦ ?_⟩
      classical
      let q := p.takeUntil x hx
      have hq : q.IsPath := (ih hp.1).takeUntil hx
      have heq : e ∉ q.edges := fun he ↦ hp.2 (p.edges_takeUntil_subset_edges hx he)
      exact hG (Walk.cons e h q) ((Walk.cons_isCycle_iff ..).2 ⟨hq, heq⟩)

/-- Every walk between the endpoints of a path in a forest traverses every edge of that path. -/
theorem IsForest.edges_subset_of_isPath (hG : G.IsForest) {p : G.Walk x y} (hp : p.IsPath)
    (q : G.Walk x y) : p.edges ⊆ q.edges := by
  induction p with
  | nil => simp
  | @cons x y z e h p ih =>
      have hp' : p.IsPath := ((Walk.isPath_cons e h p).1 hp).1
      have hep : e ∉ p.edges := ((Walk.isTrail_cons e h p).1 hp.isTrail).2
      intro f hf
      simp only [Walk.edges_cons, List.mem_cons] at hf
      rcases hf with rfl | hf
      · have heq := (h.isBridge_iff_forall_walk_mem_edges.1 (hG.isBridge h.edge_mem))
          (q.append p.reverse)
        simp only [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at heq
        exact heq.resolve_right hep
      · have hfq := ih hp' (h.toWalk.reverse.append q) hf
        simp only [Walk.edges_append, Walk.edges_reverse, IsLink.edges_toWalk,
          List.reverse_singleton, List.mem_append, List.mem_singleton] at hfq
        exact hfq.resolve_left fun hfe ↦ hep (hfe ▸ hf)

/-- Two paths in a forest with the same endpoints are equal. -/
theorem IsForest.eq_of_isPath (hG : G.IsForest) {p q : G.Walk x y}
    (hp : p.IsPath) (hq : q.IsPath) : p = q := by
  induction p with
  | nil =>
      cases q with
      | nil => rfl
      | cons e h q => exact ((Walk.isPath_cons e h q).mp hq).2 q.end_mem_support |>.elim
  | @cons x z y e h p ih =>
      cases q with
      | nil => exact ((Walk.isPath_cons e h p).mp hp).2 p.end_mem_support |>.elim
      | @cons _ w _ f hf q =>
          have he : e ∈ (Walk.cons f hf q).edges :=
            hG.edges_subset_of_isPath hp (Walk.cons f hf q) (by simp)
          simp only [Walk.edges_cons, List.mem_cons] at he
          have hef : e = f := he.resolve_right fun heq ↦
            ((Walk.isPath_cons f hf q).mp hq).2 (q.mem_support_of_isLink_of_mem_edges h heq)
          subst f
          obtain rfl := h.right_unique hf
          exact congrArg (Walk.cons e h)
            (ih ((Walk.isPath_cons e h p).mp hp).1 ((Walk.isPath_cons e hf q).mp hq).1)

/-- A graph with no edges is a forest. -/
@[simp]
theorem isForest_noEdge (X : Set α) : (noEdge X β).IsForest :=
  isForest_iff_forall_isBridge.mpr fun _ he ↦ by simp at he

/-! ### Graphs on two vertices -/

/-- The single edge joining two distinct vertices is a bridge. -/
theorem isBridge_banana_singleton (huw : u ≠ w) (e : β) : (banana u w {e}).IsBridge e :=
  isEdgeCut_iff.mpr ⟨{u}, edgeCut_banana_singleton huw {e}⟩

/-- Two distinct vertices joined by a single edge form a forest. -/
theorem isForest_banana_singleton (huw : u ≠ w) (e : β) : (banana u w {e}).IsForest :=
  isForest_iff_forall_isBridge.mpr fun f hf ↦ by
    rw [edgeSet_banana, mem_singleton_iff] at hf
    exact hf ▸ isBridge_banana_singleton huw e

/-- No edge of a graph on two vertices with several edges is a bridge. -/
theorem not_isBridge_banana {F : Set β} (hf : f ∈ F) (hfe : f ≠ e) :
    ¬ (banana u w F).IsBridge e := fun h ↦ by
  have he : e ∈ F := by simpa using h.mem_edgeSet
  exact IsLink.not_isBridge_of_isLink_of_ne (x := u) (y := w) (by simp [he]) (by simp [hf]) hfe h

end Graph
