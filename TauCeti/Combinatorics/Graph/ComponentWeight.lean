/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.FlapWeight
public import TauCeti.Combinatorics.Graph.Incidence.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Weights of the components left by an edge set of a multigraph

Give the vertices of a multigraph `G` real weights. This file studies the condition that every
component of `G - F` has weight at most a given number, for a set `F` of edges, and compares it with
the condition `Graph.FlapsWeighAtMost` on the components of `G - X`, for a set `X` of vertices.

Let `F` consist of the edges at `X` that are not loops. Then the components of `G - F` are those of
`G - X` together with the single vertices of `X`. So, for arbitrary weights, the components of
`G - F` have weight at most `a` if and only if those of `G - X` do and every vertex in `X` has
weight at most `a`. If the weights are nonnegative and only finitely many of them are nonzero, then
a vertex of weight more than `a` rules out every set of edges, not only this one, since deleting
edges keeps every vertex and a component weighs at least as much as each of its vertices.

## Main definitions

* `Graph.ComponentsWeighAtMost`: every component of `G - F` has weight at most a given number.

## Main results

* `Graph.componentsWeighAtMost_congr`: only the edges of `F` that are not loops matter.
* `Graph.componentsWeighAtMost_edgeSet`: deleting all edges leaves components of weight at most `a`
  if and only if every vertex has weight at most `a`.
* `Graph.componentsWeighAtMost_iff_flapsWeighAtMost`: if the edges of `F` that are not loops
  are the edges at `X` that are not loops, then `F` leaves components of weight at most `a` if and
  only if `X` does and every vertex in `X` has weight at most `a`.
* `Graph.FlapsWeighAtMost.exists_componentsWeighAtMost`: a set of vertices of weight at most `a`
  that leaves components of weight at most `a` can be replaced by a set of edges whose `Set.ncard`
  is at most the sum of the degrees in the vertex set. If `G` has finitely many edges, this bounds
  their number. `Graph.FlapsWeighAtMost.exists_componentsWeighAtMost_of_nonloopIncidenceCount_le`
  is the form for a finite vertex set with bounded degrees.
* `Graph.ComponentsWeighAtMost.weight_le`: for nonnegative weights, finitely many of them nonzero,
  no vertex is heavier than the bound on the components that an edge set leaves.
* `Graph.ComponentsWeighAtMost.flapsWeighAtMost`: for nonnegative weights, finitely many of them
  nonzero, a set of vertices meeting every edge of `F` that is not a loop leaves components of
  weight at most `a` if `F` does.

## References

* G. Joret, W. Lochet and M. T. Seweryn, *Edge separators for graphs excluding a minor*,
  Electron. J. Combin. 30 (2023), no. 4, Paper 4.12, <https://doi.org/10.37236/11744>, Section 1.
-/

public section

open Set

namespace Graph

variable {V E : Type*} {G H : Graph V E} {w : V → ℝ} {F F' : Set E} {X : Set V} {a b c : ℝ}

/-- Every component of `G - F` has weight at most `a`. The components are those of the simple graph
underlying `G - F`, which has the same vertices as `G`. -/
def ComponentsWeighAtMost (G : Graph V E) (w : V → ℝ) (F : Set E) (a : ℝ) : Prop :=
  ∀ C : (G.deleteEdges F).toSimpleGraph.ConnectedComponent, ∑ᶠ v ∈ C.supp, w v ≤ a

/-- The defining description of `ComponentsWeighAtMost` by the components of the simple graph
underlying `G - F`. -/
theorem componentsWeighAtMost_def : G.ComponentsWeighAtMost w F a ↔
    ∀ C : (G.deleteEdges F).toSimpleGraph.ConnectedComponent, ∑ᶠ v ∈ C.supp, w v ≤ a :=
  .rfl

/-- Deleting no edges leaves the components of `G`. -/
@[simp]
theorem componentsWeighAtMost_empty : G.ComponentsWeighAtMost w ∅ a ↔
    ∀ C : G.toSimpleGraph.ConnectedComponent, ∑ᶠ v ∈ C.supp, w v ≤ a := by
  rw [componentsWeighAtMost_def, deleteEdges_empty]

/-- Only the edges of `F` that are not loops matter for the components of `G - F`. -/
theorem componentsWeighAtMost_congr (h : ∀ e x, G.IsNonloopAt e x → (e ∈ F ↔ e ∈ F')) :
    G.ComponentsWeighAtMost w F a ↔ G.ComponentsWeighAtMost w F' a := by
  have hadj : (G.deleteEdges F).toSimpleGraph = (G.deleteEdges F').toSimpleGraph := by
    ext x y
    simp only [toSimpleGraph_adj]
    refine and_congr_right fun hne ↦ exists_congr fun e ↦ ?_
    rw [deleteEdges_isLink, deleteEdges_isLink]
    exact and_congr_right fun he ↦ not_congr (h e x ⟨y, fun h ↦ hne (Subtype.ext h.symm), he⟩)
  rw [componentsWeighAtMost_def, componentsWeighAtMost_def, hadj]
  exact .rfl

/-- Deleting edges outside the actual edge set has no effect on the components. -/
@[simp]
theorem componentsWeighAtMost_inter_edgeSet_iff :
    G.ComponentsWeighAtMost w (E(G) ∩ F) a ↔ G.ComponentsWeighAtMost w F a := by
  rw [componentsWeighAtMost_def, componentsWeighAtMost_def, deleteEdges_inter_edgeSet]

/-- The weights of the components of `G - F` are those of the component subgraphs of `G - F`. -/
theorem componentsWeighAtMost_iff_forall_isConnectedComponentOf : G.ComponentsWeighAtMost w F a ↔
    ∀ H : Graph V E, H.IsConnectedComponentOf (G.deleteEdges F) → ∑ᶠ v ∈ V(H), w v ≤ a := by
  have hC (C : (G.deleteEdges F).toSimpleGraph.ConnectedComponent) :
      (G.deleteEdges F).connectedComponentVertexSet C = Subtype.val '' C.supp := by
    ext
    simp
  simp only [isConnectedComponentOf_iff_exists_eq_connectedComponentSubgraph, forall_exists_index,
    forall_eq_apply_imp_iff, vertexSet_connectedComponentSubgraph, hC,
    finsum_mem_image Subtype.val_injective.injOn, componentsWeighAtMost_def]

/-- The weights of the components of `G - X` are those of the component subgraphs of `G - X`. -/
theorem flapsWeighAtMost_iff_forall_isConnectedComponentOf : G.FlapsWeighAtMost w X a ↔
    ∀ H : Graph V E, H.IsConnectedComponentOf (G.deleteVerts X) → ∑ᶠ v ∈ V(H), w v ≤ a := by
  rw [flapsWeighAtMost_def, ← componentsWeighAtMost_empty,
    componentsWeighAtMost_iff_forall_isConnectedComponentOf, deleteEdges_empty]

/-- The bound on the weights of the components can be increased. -/
theorem ComponentsWeighAtMost.mono (h : G.ComponentsWeighAtMost w F a) (hab : a ≤ b) :
    G.ComponentsWeighAtMost w F b :=
  fun C ↦ (h C).trans hab

/-- Multiplying the weights and the bound by a positive constant does not change the condition on
the components. -/
theorem componentsWeighAtMost_const_mul_iff (hc : 0 < c) :
    G.ComponentsWeighAtMost (fun v ↦ c * w v) F (c * a) ↔ G.ComponentsWeighAtMost w F a := by
  simp only [componentsWeighAtMost_def, ← mul_finsum_mem, mul_le_mul_iff_right₀ hc]

/-- For nonnegative weights, finitely many of them nonzero, deleting more edges does not increase
the greatest weight of a component. -/
theorem ComponentsWeighAtMost.superset (h : G.ComponentsWeighAtMost w F a)
    (hfin : (V(G) ∩ Function.support w).Finite) (hw : ∀ v ∈ V(G), 0 ≤ w v) (hFF' : F ⊆ F') :
    G.ComponentsWeighAtMost w F' a := by
  have hle := G.deleteEdges_anti_right hFF'
  exact forall_connectedComponent_finsum_le_of_adj (by rwa [vertexSet_deleteEdges])
    (by rwa [vertexSet_deleteEdges]) hle.vertexSet_mono (fun _ _ _ hxy ↦ hxy.mono hle) h

/-! ### From vertices to edges -/

/-- Suppose that every edge in `F` that is not a loop has an end in `X`, and that `F` contains every
edge at `X` that is not a loop. Then the components of `G - F` have weight at most `a` if and only
if the components of `G - X` do and every vertex of `G` in `X` has weight at most `a`. -/
theorem componentsWeighAtMost_iff_flapsWeighAtMost
    (hFX : ∀ e ∈ F, ∀ x y, G.IsLink e x y → x ≠ y → x ∈ X ∨ y ∈ X)
    (hXF : ∀ x ∈ X, ∀ e, G.IsNonloopAt e x → e ∈ F) :
    G.ComponentsWeighAtMost w F a ↔ G.FlapsWeighAtMost w X a ∧ ∀ x ∈ V(G) ∩ X, w x ≤ a := by
  -- Loops do not affect the components, so `F` may be assumed to contain none.
  wlog hF : ∀ e ∈ F, ∃ x, G.IsNonloopAt e x generalizing F
  · rw [componentsWeighAtMost_congr (F' := {e ∈ F | ∃ x, G.IsNonloopAt e x})
      fun e x he ↦ ⟨fun h ↦ ⟨h, x, he⟩, fun h ↦ h.1⟩]
    exact this (fun e he ↦ hFX e he.1) (fun x hx e he ↦ ⟨hXF x hx e he, x, he⟩) fun e he ↦ he.2
  replace hFX : ∀ e ∈ F, ∀ x y, G.IsLink e x y → x ∈ X ∨ y ∈ X := fun e he x y hxy ↦
    hFX e he x y hxy fun h ↦ (hF e he).elim fun z hz ↦ hz.not_isLoopAt x (h ▸ hxy)
  rw [componentsWeighAtMost_iff_forall_isConnectedComponentOf,
    flapsWeighAtMost_iff_forall_isConnectedComponentOf]
  have hX := deleteVerts_isClosedSubgraph_deleteEdges hFX hXF
  -- A component containing a vertex of `X` consists of this vertex.
  have key {H : Graph V E} {x : V} (hH : H.IsConnectedComponentOf (G.deleteEdges F))
      (hx : x ∈ V(H)) (hxX : x ∈ X) : ∑ᶠ v ∈ V(H), w v = w x := by
    rw [hH.vertexSet_eq_singleton hx fun e he ↦ ?_, finsum_mem_singleton]
    exact ((deleteEdges_inc ..).mp he.inc).2 (hXF x hxX e (he.mono deleteEdges_le))
  refine ⟨fun h ↦ ⟨fun H hH ↦ h H (hH.of_isClosedSubgraph hX), fun x ⟨hx, hxX⟩ ↦ ?_⟩,
    fun ⟨h, hxX⟩ H hH ↦ ?_⟩
  · have hx' : x ∈ V(G.deleteEdges F) := by rwa [vertexSet_deleteEdges]
    let C := (G.deleteEdges F).connectedComponentOf x hx'
    exact (key C.property (mem_vertexSet_connectedComponentOf_self hx') hxX).symm.trans_le
      (h _ C.property)
  · by_cases hdis : Disjoint V(H) X
    · refine h H (hH.anti_right (hX.isInducedSubgraph.le_of_le_subset hH.le fun v hv ↦ ?_) hX.le)
      rw [vertexSet_deleteVerts]
      exact ⟨by simpa using hH.le.vertexSet_mono hv, disjoint_left.mp hdis hv⟩
    · obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp hdis
      exact (key hH hx hx').trans_le (hxX x ⟨by simpa using hH.le.vertexSet_mono hx, hx'⟩)

/-- Delete the edges at `X` that are not loops. The remaining components have weight at most `a` if
and only if the components of `G - X` do and every vertex of `G` in `X` has weight at most `a`. -/
theorem componentsWeighAtMost_biUnion_incidenceSet_sdiff_loopSet_iff :
    G.ComponentsWeighAtMost w (⋃ x ∈ X, G.incidenceSet x \ G.loopSet x) a ↔
      G.FlapsWeighAtMost w X a ∧ ∀ x ∈ V(G) ∩ X, w x ≤ a := by
  refine componentsWeighAtMost_iff_flapsWeighAtMost (fun e he x y hxy _ ↦ ?_)
    fun x hx e he ↦ mem_biUnion hx (isNonloopAt_iff_inc_not_isLoopAt.mp he)
  obtain ⟨z, hz, hez⟩ := mem_iUnion₂.mp he
  obtain rfl | rfl := hez.1.eq_or_eq_of_isLink hxy
  exacts [.inl hz, .inr hz]

/-- Deleting all edges leaves components of weight at most `a` if and only if every vertex has
weight at most `a`. -/
@[simp]
theorem componentsWeighAtMost_edgeSet :
    G.ComponentsWeighAtMost w E(G) a ↔ ∀ v ∈ V(G), w v ≤ a := by
  simp [componentsWeighAtMost_iff_flapsWeighAtMost (G := G) (F := E(G)) (X := V(G))
    (fun _ _ _ _ h _ ↦ .inl h.left_mem) fun _ _ _ h ↦ h.edge_mem]

/-- For nonnegative weights, finitely many of them nonzero, no vertex is heavier than the bound on
the weights of the components that an edge set leaves. -/
theorem ComponentsWeighAtMost.weight_le (h : G.ComponentsWeighAtMost w F a)
    (hfin : (V(G) ∩ Function.support w).Finite) (hw : ∀ v ∈ V(G), 0 ≤ w v) {v : V}
    (hv : v ∈ V(G)) : w v ≤ a :=
  componentsWeighAtMost_edgeSet.mp
    ((componentsWeighAtMost_inter_edgeSet_iff.mpr h).superset hfin hw inter_subset_left) v hv

/-- **From vertex separators to edge separators.** Let `X` be a set of vertices of weight at most
`a` such that every component of `G - X` has weight at most `a`. Then some set of edges leaves
components of weight at most `a`, and its `Set.ncard` is at most the sum over `X` of the numbers of
edges at a vertex that are not loops. If `G` has finitely many edges, this is a bound on the number
of edges in the set; in general the set may be infinite, and then its `Set.ncard` is `0`. -/
theorem FlapsWeighAtMost.exists_componentsWeighAtMost (h : G.FlapsWeighAtMost w X a)
    (hwX : ∀ x ∈ V(G) ∩ X, w x ≤ a) :
    ∃ F ⊆ E(G), F.ncard ≤ ∑ᶠ x ∈ X, G.nonloopIncidenceCount x ∧ G.ComponentsWeighAtMost w F a :=
  ⟨_, iUnion₂_subset fun x _ ↦ sdiff_subset.trans (G.incidenceSet_subset_edgeSet x),
    G.ncard_biUnion_incidenceSet_sdiff_loopSet_le X,
    componentsWeighAtMost_biUnion_incidenceSet_sdiff_loopSet_iff.mpr ⟨h, hwX⟩⟩

/-- **From vertex separators to edge separators, for bounded degrees.** Let `X` be a finite set of
vertices of weight at most `a`, each with at most `Δ` edges that are not loops, such that every
component of `G - X` has weight at most `a`. Then some set of edges leaves components of weight at
most `a`, and its `Set.ncard` is at most `Δ` times the number of vertices in `X`. As in
`Graph.FlapsWeighAtMost.exists_componentsWeighAtMost`, this is a bound on the number of edges in the
set if `G` has finitely many edges. -/
theorem FlapsWeighAtMost.exists_componentsWeighAtMost_of_nonloopIncidenceCount_le
    (h : G.FlapsWeighAtMost w X a) (hwX : ∀ x ∈ V(G) ∩ X, w x ≤ a) (hX : X.Finite) {Δ : ℕ}
    (hΔ : ∀ x ∈ X, G.nonloopIncidenceCount x ≤ Δ) :
    ∃ F ⊆ E(G), F.ncard ≤ Δ * X.ncard ∧ G.ComponentsWeighAtMost w F a := by
  obtain ⟨F, hFE, hF, hFw⟩ := h.exists_componentsWeighAtMost hwX
  refine ⟨F, hFE, hF.trans ?_, hFw⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hX, ncard_eq_toFinset_card X hX, mul_comm, ← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun x hx ↦ hΔ x (hX.mem_toFinset.mp hx)

/-! ### From edges to vertices -/

/-- **From edge separators to vertex separators.** For nonnegative weights, finitely many of them
nonzero, if every component of `G - F` has weight at most `a` and the set `X` contains an end of
every edge of `F` that is not a loop, then every component of `G - X` has weight at most `a`. -/
theorem ComponentsWeighAtMost.flapsWeighAtMost (h : G.ComponentsWeighAtMost w F a)
    (hfin : (V(G) ∩ Function.support w).Finite) (hw : ∀ v ∈ V(G), 0 ≤ w v)
    (hX : ∀ e ∈ F, ∀ x y, G.IsLink e x y → x ≠ y → x ∈ X ∨ y ∈ X) :
    G.FlapsWeighAtMost w X a := by
  refine flapsWeighAtMost_def.mpr <| forall_connectedComponent_finsum_le_of_adj
    (G := G.deleteEdges F) (H := G.deleteVerts X) (by rwa [vertexSet_deleteEdges])
    (by rwa [vertexSet_deleteEdges]) (by simp [sdiff_subset]) (fun x y hne ⟨e, he⟩ ↦ ⟨e, ?_⟩) h
  rw [deleteVerts_isLink] at he
  rw [deleteEdges_isLink]
  exact ⟨he.1, fun heF ↦ (hX e heF x y he.1 hne).elim he.2.1 he.2.2⟩

/-- For nonnegative weights, finitely many of them nonzero, suppose that a finite set `F` of edges
leaves components of weight at most `a`. Then some set of at most as many vertices contains an end
of every edge of `F` and leaves components of weight at most `a`. -/
theorem ComponentsWeighAtMost.exists_flapsWeighAtMost (h : G.ComponentsWeighAtMost w F a)
    (hfin : (V(G) ∩ Function.support w).Finite) (hw : ∀ v ∈ V(G), 0 ≤ w v) (hF : F.Finite) :
    ∃ X ⊆ V(G), X.ncard ≤ F.ncard ∧ (∀ e ∈ F, ∀ x y, G.IsLink e x y → x ∈ X ∨ y ∈ X) ∧
      G.FlapsWeighAtMost w X a := by
  choose f y hf using fun e : E(G) ↦ G.exists_isLink_of_mem_edgeSet e.property
  have hX : ∀ e ∈ F, ∀ x z, G.IsLink e x z →
      x ∈ f '' (Subtype.val ⁻¹' F) ∨ z ∈ f '' (Subtype.val ⁻¹' F) := by
    intro e he x z hxz
    have hmem : f ⟨e, hxz.edge_mem⟩ ∈ f '' (Subtype.val ⁻¹' F) := mem_image_of_mem f he
    obtain h | h := (hf ⟨e, hxz.edge_mem⟩).inc_left.eq_or_eq_of_isLink hxz
    exacts [.inl (h ▸ hmem), .inr (h ▸ hmem)]
  refine ⟨_, image_subset_iff.mpr fun e _ ↦ (hf e).left_mem, ?_, hX,
    h.flapsWeighAtMost hfin hw fun e he x z hxz _ ↦ hX e he x z hxz⟩
  calc (f '' (Subtype.val ⁻¹' F)).ncard ≤ (Subtype.val ⁻¹' F : Set E(G)).ncard :=
        ncard_image_le (hF.preimage Subtype.val_injective.injOn)
    _ = (Subtype.val '' (Subtype.val ⁻¹' F : Set E(G))).ncard :=
        (ncard_image_of_injective _ Subtype.val_injective).symm
    _ ≤ F.ncard := ncard_le_ncard (image_preimage_subset _ _) hF

end Graph
