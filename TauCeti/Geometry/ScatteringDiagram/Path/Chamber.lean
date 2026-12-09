/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Basic
public import TauCeti.Topology.Connected.Adjacency

/-!
# Chamber adjacency for wall families

The chambers of a region are the connected components of its wall complement.
Their adjacency graph joins distinct chambers whose closures meet inside the
region away from singular support. An admissible segment in a convex region
joins its endpoint chambers by a walk in this graph. For a finite family of
codimension-one polyhedra, two such segments suffice to connect any pair of
chambers in an open convex region. This also applies locally to locally finite
families by retaining the walls that meet a small ball.

## Attribution

Adapted from `Mei/Geometry/Convex/Polyhedron/Chamber.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author Codex.
-/

public section

open Set

namespace TauCeti

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The chambers in a region, with adjacency at regular common closure points in that region. -/
def chamberAdjacencyGraph (W : ι → Set V) (U : Set V) :
    SimpleGraph (ConnectedComponents ↥(U \ ⋃ i, W i)) :=
  componentAdjacencyGraph (U \ ⋃ i, W i) (U \ singularSupport W)

/-- Two distinct chambers are adjacent exactly when their closures share a point of the region
outside the singular support. -/
@[simp]
theorem chamberAdjacencyGraph_adj {W : ι → Set V} {U : Set V}
    {C D : ConnectedComponents ↥(U \ ⋃ i, W i)} :
    (chamberAdjacencyGraph W U).Adj C D ↔ C ≠ D ∧
      ∃ x ∈ U \ singularSupport W, x ∈ closure C.carrierIn ∧ x ∈ closure D.carrierIn :=
  componentAdjacencyGraph_adj

end TauCeti

namespace Convex

open TauCeti

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : ι → Set V} {U : Set V}

/-- The endpoint chambers of an admissible segment in a convex region are joined by
an adjacency walk. The walls meeting the segment may be crossed simultaneously. -/
theorem chamberAdjacencyGraph_reachable_of_admissibleSegment [Finite ι] (hU : Convex ℝ U)
    {x y : ↥(U \ ⋃ i, W i)}
    (e : WallComplement.AdmissibleSegment
      ⟨x.val, fun i hi => x.property.2 (mem_iUnion_of_mem i hi)⟩
      ⟨y.val, fun i hi => y.property.2 (mem_iUnion_of_mem i hi)⟩) :
    (chamberAdjacencyGraph W U).Reachable
      (ConnectedComponents.mk x) (ConnectedComponents.mk y) := by
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      AffineMap.lineMap x.val y.val t ∈ U := hU.lineMap_mem x.property.1 y.property.1 ht
  have hfin : {t ∈ Icc (0 : ℝ) 1 |
      AffineMap.lineMap x.val y.val t ∉ U \ ⋃ i, W i}.Finite := by
    refine (e.finite_crossings.image Prod.snd).subset ?_
    intro t ht
    have hw : AffineMap.lineMap x.val y.val t ∈ ⋃ i, W i := by
      by_contra hn
      exact ht.2 ⟨hseg t ht.1, hn⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hw
    exact ⟨(i, t), WallComplement.mem_crossings _ _ i t |>.mpr ⟨ht.1, hi⟩, rfl⟩
  have hwalk := reachable_componentAdjacencyGraph_of_continuousOn
    (s := U \ ⋃ i, W i) (R := U \ singularSupport W)
    (f := AffineMap.lineMap x.val y.val) AffineMap.lineMap_continuous.continuousOn
    (zero_le_one : (0 : ℝ) ≤ 1)
    (by simpa only [AffineMap.lineMap_apply_zero] using x.property)
    (by simpa only [AffineMap.lineMap_apply_one] using y.property)
    hfin (fun t ht _ => ⟨hseg t ht, e.regular t ht⟩)
  simpa only [chamberAdjacencyGraph, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one] using hwalk

/-- The chambers of an open convex region cut by finitely many codimension-one polyhedra
are pairwise joined by walks in the chamber adjacency graph. -/
theorem chamberAdjacencyGraph_preconnected [Finite ι] (hU : Convex ℝ U) (hopen : IsOpen U)
    (hpoly : ∀ i, IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V) :
    (chamberAdjacencyGraph W U).Preconnected := by
  intro C D
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe D
  let a : WallComplement W := ⟨x.val, fun i hi => x.property.2 (mem_iUnion_of_mem i hi)⟩
  let b : WallComplement W := ⟨y.val, fun i hi => y.property.2 (mem_iUnion_of_mem i hi)⟩
  obtain ⟨z, hz, hzoff, htrans, hreg⟩ :=
    exists_mem_open_two_transverse_lineMaps W hpoly hdim a.notMem b.notMem hopen
      ⟨x.val, x.property.1⟩
  let c : WallComplement W := ⟨z, hzoff⟩
  let p : ↥(U \ ⋃ i, W i) := ⟨z, hz, by simpa only [mem_iUnion, not_exists] using hzoff⟩
  have e : WallComplement.AdmissibleSegment a c :=
    ⟨fun i _ => (htrans i).1, fun t _ => (hreg t).1⟩
  have f : WallComplement.AdmissibleSegment b c :=
    ⟨fun i _ => (htrans i).2, fun t _ => (hreg t).2⟩
  exact (hU.chamberAdjacencyGraph_reachable_of_admissibleSegment (x := x) (y := p) e).trans
    (hU.chamberAdjacencyGraph_reachable_of_admissibleSegment (x := y) (y := p) f).symm

/-- A nonempty open convex region cut by finitely many codimension-one polyhedra
has a connected chamber adjacency graph. -/
theorem chamberAdjacencyGraph_connected [Finite ι] (hU : Convex ℝ U) (hopen : IsOpen U)
    (hne : U.Nonempty) (hpoly : ∀ i, IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V) :
    (chamberAdjacencyGraph W U).Connected := by
  use hU.chamberAdjacencyGraph_preconnected hopen hpoly hdim
  suffices (U \ ⋃ i, W i).Nonempty by
    obtain ⟨x, hx⟩ := this
    exact ⟨ConnectedComponents.mk ⟨x, hx⟩⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa using hne
  let : FiniteDimensional ℝ V := .of_finrank_pos (by
    rw [← hdim (Classical.arbitrary ι)]
    exact Nat.succ_pos _)
  obtain ⟨x, hx, hgeneric⟩ := AffineSubspace.exists_mem_open_genericLocus
    (fun i => affineSpan ℝ (W i))
    (fun i => (affineSpan ℝ (W i)).ne_top_of_finrank_direction_add_one_eq (hdim i)) hopen hne
  refine ⟨x, hx, fun hw => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hw
  exact hgeneric i (subset_affineSpan ℝ _ hi)

/-- Connectivity only requires finiteness of the walls meeting the open convex region. -/
theorem chamberAdjacencyGraph_connected_of_finite (hU : Convex ℝ U) (hopen : IsOpen U)
    (hne : U.Nonempty) (hfin : {i | (W i ∩ U).Nonempty}.Finite)
    (hpoly : ∀ i, IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V) :
    (chamberAdjacencyGraph W U).Connected := by
  let S : Set ι := {i | (W i ∩ U).Nonempty}
  let : Finite S := hfin.to_subtype
  let W' : S → Set V := fun i => W i
  have hcomp : U \ ⋃ i, W' i = U \ ⋃ i, W i := by
    rw [sdiff_eq_sdiff_iff_inf_eq_inf, inter_comm U, inter_comm U]
    simp only [iUnion_inter, W', S, iUnion_subtype, mem_ofPred_eq, iUnion_nonempty_self]
  have hreg : U \ singularSupport W' = U \ singularSupport W :=
    sdiff_singularSupport_subtype W U (fun i => (hpoly i).isClosed)
  have hconn := hU.chamberAdjacencyGraph_connected hopen hne
    (W := W') (fun i => hpoly i) (fun i => hdim i)
  unfold chamberAdjacencyGraph at hconn ⊢
  rwa [hcomp, hreg] at hconn

end Convex

namespace LocallyFinite

open TauCeti

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : ι → Set V}

/-- Near any point of a locally finite family of codimension-one polyhedra, the chambers
in every sufficiently small positive-radius ball have connected adjacency graph. -/
theorem exists_chamberAdjacencyGraph_ball_connected (hloc : LocallyFinite W)
    (hpoly : ∀ i, IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)
    (x : V) :
    ∃ ε > 0, ∀ r ∈ Ioc 0 ε, (chamberAdjacencyGraph W (Metric.ball x r)).Connected := by
  obtain ⟨ε, hε, hfin⟩ := hloc.exists_mem_basis (Metric.nhds_basis_ball (x := x))
  refine ⟨ε, hε, fun r hr => (convex_ball x r).chamberAdjacencyGraph_connected_of_finite
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hr.1) ?_ hpoly hdim⟩
  exact hfin.subset fun i hi => hi.mono (inter_subset_inter_right _ (Metric.ball_subset_ball hr.2))

end LocallyFinite
