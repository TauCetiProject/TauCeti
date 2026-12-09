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

variable {V ι : Type*}

/-- View an off-wall point in a region as a representative of one of its chambers. -/
def WallComplement.toRegion {W : ι → Set V} {U : Set V}
    (x : WallComplement W) (hx : x.val ∈ U) : ↥(U \ ⋃ i, W i) :=
  ⟨x.val, hx, fun h => (not_exists.mpr x.notMem) (mem_iUnion.mp h)⟩

/-- Passing to the wall complement of a region preserves the ambient point. -/
@[simp]
theorem WallComplement.toRegion_val {W : ι → Set V} {U : Set V}
    (x : WallComplement W) (hx : x.val ∈ U) : (x.toRegion hx).val = x.val := (rfl)

/-- View a point of the region's wall complement as an ambient off-wall point. -/
def WallComplement.ofRegion {W : ι → Set V} {U : Set V}
    (z : ↥(U \ ⋃ i, W i)) : WallComplement W :=
  ⟨z.val, fun i hi => z.property.2 (mem_iUnion_of_mem i hi)⟩

/-- Passing to the ambient wall complement preserves the ambient point. -/
@[simp]
theorem WallComplement.ofRegion_val {W : ι → Set V} {U : Set V}
    (z : ↥(U \ ⋃ i, W i)) : (ofRegion z).val = z.val := (rfl)

/-- Passing to the ambient wall complement and back recovers the original point. -/
@[simp]
theorem WallComplement.toRegion_ofRegion {W : ι → Set V} {U : Set V}
    (z : ↥(U \ ⋃ i, W i)) (hz : (ofRegion z).val ∈ U) :
    (ofRegion z).toRegion hz = z :=
  Subtype.ext (ofRegion_val z)

/-- Passing to the region's wall complement and back recovers the original point. -/
@[simp]
theorem WallComplement.ofRegion_toRegion {W : ι → Set V} {U : Set V}
    (x : WallComplement W) (hx : x.val ∈ U) : ofRegion (x.toRegion hx) = x := (rfl)

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The chambers in a region, with adjacency at regular common closure points in that region. -/
def chamberAdjacencyGraph (W : ι → Set V) (U : Set V) :
    SimpleGraph (ConnectedComponents ↥(U \ ⋃ i, W i)) :=
  componentAdjacencyGraph (U \ ⋃ i, W i) (U \ singularSupport W)

/-- The chamber graph is the component adjacency graph with regular witnesses in the region. -/
theorem chamberAdjacencyGraph_def (W : ι → Set V) (U : Set V) :
    chamberAdjacencyGraph W U = componentAdjacencyGraph (U \ ⋃ i, W i)
      (U \ singularSupport W) := (rfl)

/-- Two distinct chambers are adjacent exactly when their closures share a point of the region
outside the singular support. -/
@[simp]
theorem chamberAdjacencyGraph_adj {W : ι → Set V} {U : Set V}
    {C D : ConnectedComponents ↥(U \ ⋃ i, W i)} :
    (chamberAdjacencyGraph W U).Adj C D ↔ C ≠ D ∧
      ∃ x ∈ U \ singularSupport W, x ∈ closure C.carrierIn ∧ x ∈ closure D.carrierIn := by
  rw [chamberAdjacencyGraph_def, componentAdjacencyGraph_adj]

end TauCeti

namespace Convex

open TauCeti

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : ι → Set V} {U : Set V}

/-- The endpoint chambers of an admissible segment in a convex region are joined by
an adjacency walk. Crossings occur at finitely many regular points, and coplanar walls
can be crossed at the same point. -/
theorem reachable_chamberAdjacencyGraph_of_admissibleSegment [Finite ι] (hU : Convex ℝ U)
    {x y : WallComplement W} (hx : x.val ∈ U) (hy : y.val ∈ U)
    (e : WallComplement.AdmissibleSegment x y) :
    (chamberAdjacencyGraph W U).Reachable
      (ConnectedComponents.mk (x.toRegion hx)) (ConnectedComponents.mk (y.toRegion hy)) := by
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      AffineMap.lineMap x.val y.val t ∈ U := hU.lineMap_mem hx hy ht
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
    (by simpa only [AffineMap.lineMap_apply_zero, WallComplement.toRegion_val] using
      (x.toRegion hx).property)
    (by simpa only [AffineMap.lineMap_apply_one, WallComplement.toRegion_val] using
      (y.toRegion hy).property)
    hfin (fun t ht _ => ⟨hseg t ht, e.regular t ht⟩)
  simpa only [chamberAdjacencyGraph_def, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, WallComplement.toRegion] using hwalk

end Convex

namespace TauCeti.AdmissiblePLPath

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : ι → Set V} {U : Set V} {x y : WallComplement W}

/-- An admissible polygonal path with vertices in a convex region joins its endpoint
chambers by an adjacency walk. -/
theorem reachable_chamberAdjacencyGraph [Finite ι] (p : AdmissiblePLPath x y)
    (hU : Convex ℝ U) (hp : ∀ z ∈ p.vertices, z.val ∈ U) :
    (chamberAdjacencyGraph W U).Reachable
      (ConnectedComponents.mk (x.toRegion (hp x p.start_mem_vertices)))
      (ConnectedComponents.mk (y.toRegion (hp y p.end_mem_vertices))) := by
  induction p with
  | nil => exact .rfl
  | @cons u v p e ih =>
    have hprefix (z) (hz : z ∈ p.vertices) : z.val ∈ U :=
      hp z ((Quiver.Path.mem_vertices_cons p e).mpr (Or.inl hz))
    exact (ih hprefix).trans (hU.reachable_chamberAdjacencyGraph_of_admissibleSegment
      (hprefix u p.end_mem_vertices) (hp v (p.cons e).end_mem_vertices) e.down)

end TauCeti.AdmissiblePLPath

namespace Convex

open TauCeti

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : ι → Set V} {U : Set V}

/-- The chambers of an open convex region cut by finitely many codimension-one polyhedra
are pairwise joined by walks in the chamber adjacency graph. -/
theorem preconnected_chamberAdjacencyGraph [Finite ι] (hU : Convex ℝ U) (hopen : IsOpen U)
    (hpoly : ∀ i, IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V) :
    (chamberAdjacencyGraph W U).Preconnected := by
  intro C D
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe D
  have hx : (WallComplement.ofRegion x).val ∈ U := by
    simpa only [WallComplement.ofRegion_val] using x.property.1
  have hy : (WallComplement.ofRegion y).val ∈ U := by
    simpa only [WallComplement.ofRegion_val] using y.property.1
  obtain ⟨p, _, hp⟩ := AdmissiblePLPath.exists_length_eq_two_vertices_mem_of_isOpen
    hpoly hdim hopen hx hy
  simpa only [WallComplement.toRegion_ofRegion] using p.reachable_chamberAdjacencyGraph hU hp

/-- A nonempty open convex region cut by finitely many codimension-one polyhedra
has a connected chamber adjacency graph. -/
theorem connected_chamberAdjacencyGraph [Finite ι] (hU : Convex ℝ U) (hopen : IsOpen U)
    (hne : U.Nonempty) (hpoly : ∀ i, IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V) :
    (chamberAdjacencyGraph W U).Connected := by
  use hU.preconnected_chamberAdjacencyGraph hopen hpoly hdim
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
theorem connected_chamberAdjacencyGraph_of_finite (hU : Convex ℝ U) (hopen : IsOpen U)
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
  have hconn := hU.connected_chamberAdjacencyGraph hopen hne
    (W := W') (fun i => hpoly i) (fun i => hdim i)
  rw [chamberAdjacencyGraph_def] at hconn ⊢
  rwa [hcomp, hreg] at hconn

end Convex

namespace LocallyFinite

open TauCeti

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : ι → Set V}

/-- Near any point of a locally finite family of codimension-one polyhedra, the chambers
in every sufficiently small positive-radius ball have connected adjacency graph. -/
theorem exists_connected_chamberAdjacencyGraph_ball (hloc : LocallyFinite W)
    (hpoly : ∀ i, IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)
    (x : V) :
    ∃ ε > 0, ∀ r ∈ Ioc 0 ε, (chamberAdjacencyGraph W (Metric.ball x r)).Connected := by
  obtain ⟨ε, hε, hfin⟩ := hloc.exists_mem_basis (Metric.nhds_basis_ball (x := x))
  refine ⟨ε, hε, fun r hr => (convex_ball x r).connected_chamberAdjacencyGraph_of_finite
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hr.1) ?_ hpoly hdim⟩
  exact hfin.subset fun i hi => hi.mono (inter_subset_inter_right _ (Metric.ball_subset_ball hr.2))

end LocallyFinite
