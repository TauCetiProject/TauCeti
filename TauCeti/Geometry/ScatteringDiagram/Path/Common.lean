/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pi
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Basic

/-!
# Common admissible paths for countably many wall families

Between endpoints off every wall, the free vertices giving a common admissible
two-segment path for countably many finite wall families are dense. Thus a single
polygonal path can be tested at every order of a wall diagram. Each family retains
its own singular support: intersections between walls from different families need
not be singular for either one.

The construction chooses a vertex avoiding the stronger exceptional arrangement
for the union of all walls. Only the free vertex is constrained to a prescribed
open set; the two segments need not stay there. This does not assert preservation
of the crossings of an already prescribed path.

The common path quiver and its projections are adapted from
`Mei/Geometry/Convex/Polyhedron/CommonPath.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original authors: Codex, Claude.
-/

public section

open Set

namespace TauCeti

variable {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Countable J]
  {ι : J → Type*} [∀ j, Countable (ι j)]

/-- With endpoints off all walls, the free vertices making both segments admissible
for every family form a dense set. The families may themselves be countable;
for finite families each resulting path has finitely many crossings at each level. -/
theorem dense_common_admissibleSegments
    (W : ∀ j, ι j → Set V) (hpoly : ∀ j i, IsConvexPolyhedron (W j i))
    (hdim : ∀ j i,
      Module.finrank ℝ (affineSpan ℝ (W j i)).direction + 1 = Module.finrank ℝ V)
    {x y : V} (hx : ∀ j i, x ∉ W j i) (hy : ∀ j i, y ∉ W j i) :
    Dense {z : V | ∃ hz : ∀ j i, z ∉ W j i, ∀ j,
      WallComplement.AdmissibleSegment (⟨x, hx j⟩ : WallComplement (W j)) ⟨z, hz j⟩ ∧
      WallComplement.AdmissibleSegment (⟨z, hz j⟩ : WallComplement (W j)) ⟨y, hy j⟩} := by
  rw [dense_iff_inter_open]
  intro U hU hne
  let allWalls : (Σ j, ι j) → Set V := fun p => W p.1 p.2
  let x' : WallComplement allWalls := ⟨x, fun p => hx p.1 p.2⟩
  let y' : WallComplement allWalls := ⟨y, fun p => hy p.1 p.2⟩
  obtain ⟨z, hzU, hspoke⟩ := WallComplement.exists_mem_open_admissible_spokes (W := allWalls)
    (fun p => hpoly p.1 p.2) (fun p => hdim p.1 p.2) ![x', y'] hU hne
  refine ⟨z.val, hzU, fun j i => z.notMem ⟨j, i⟩, fun j => ?_⟩
  let F := WallComplement.restrictPrefunctor allWalls (Sigma.mk j)
  have exz : x' ⟶ z := PLift.up (hspoke 0)
  have ezy : z ⟶ y' := PLift.up (hspoke 1).symm
  -- The restricted family computes to `W j`, and `F.obj` keeps each ambient endpoint.
  exact ⟨show WallComplement.AdmissibleSegment (⟨x, hx j⟩ : WallComplement (W j))
      ⟨z.val, fun i => z.notMem ⟨j, i⟩⟩ from (F.map exz).down,
    show WallComplement.AdmissibleSegment (⟨z.val, fun i => z.notMem ⟨j, i⟩⟩ : WallComplement (W j))
      ⟨y, hy j⟩ from (F.map ezy).down⟩

end TauCeti

namespace TauCeti

variable {V J : Type*} {ι : J → Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Points off all walls in a family of wall families. A path between these points is
admissible for each family separately. -/
@[ext]
structure CommonWallComplement (W : ∀ j, ι j → Set V) where
  /-- The ambient point. -/
  val : V
  /-- The point is off every wall at every index. -/
  notMem : ∀ j i, val ∉ W j i

namespace CommonWallComplement

variable {W : ∀ j, ι j → Set V}

/-- View an allowed point in the complement of the walls at a single index. -/
@[expose]
def project (x : CommonWallComplement W) (j : J) : WallComplement (W j) :=
  ⟨x.val, x.notMem j⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
@[simp]
theorem project_val (x : CommonWallComplement W) (j : J) :
    (x.project j).val = x.val := (rfl)

/-- Edges are affine segments admissible for each wall family. -/
instance : Quiver (CommonWallComplement W) where
  Hom x y := PLift (∀ j, WallComplement.AdmissibleSegment (x.project j) (y.project j))

/-- Forget the admissibility conditions at all indices except the chosen one. The object map
computes to the projected endpoints so that the path projection has the natural endpoint types. -/
@[expose]
def projectPrefunctor (j : J) : CommonWallComplement W ⥤q WallComplement (W j) where
  obj x := x.project j
  map e := ⟨e.down j⟩

@[simp]
theorem projectPrefunctor_obj (j : J) (x : CommonWallComplement W) :
    (projectPrefunctor j).obj x = x.project j := (rfl)

/-- Projecting a common path preserves its ambient vertex list. -/
theorem vertices_projectPrefunctor (j : J) {x y : CommonWallComplement W}
    (p : Quiver.Path x y) :
    ((projectPrefunctor j).mapPath p).vertices.map WallComplement.val =
      p.vertices.map CommonWallComplement.val := by
  simp [Prefunctor.vertices_mapPath, List.map_map, Function.comp_def]

/-- Reversing an edge preserves admissibility at every index. -/
instance : Quiver.HasInvolutiveReverse (CommonWallComplement W) where
  reverse' e := ⟨fun j => (e.down j).symm⟩
  inv' _ := PLift.ext (Subsingleton.elim _ _)

/-- Projection commutes with edge and path reversal. -/
instance (j : J) : (projectPrefunctor (W := W) j).MapReverse where
  map_reverse' _ := PLift.ext (Subsingleton.elim _ _)

/-- Two common endpoints can be joined by a two-segment path whose middle vertex lies in
a prescribed nonempty open set. -/
theorem exists_two_edges_in [Countable J] [∀ j, Countable (ι j)]
    (hpoly : ∀ j i, IsConvexPolyhedron (W j i))
    (hdim : ∀ j i, Module.finrank ℝ (affineSpan ℝ (W j i)).direction + 1 = Module.finrank ℝ V)
    (x y : CommonWallComplement W) {U : Set V} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (z : CommonWallComplement W) (_ : x ⟶ z) (_ : z ⟶ y), z.val ∈ U := by
  obtain ⟨v, hv, hwall, hseg⟩ :=
    (dense_common_admissibleSegments W hpoly hdim x.notMem y.notMem).inter_open_nonempty U hU hne
  exact ⟨⟨v, hwall⟩, ⟨fun j => (hseg j).1⟩, ⟨fun j => (hseg j).2⟩, hv⟩

end CommonWallComplement
end TauCeti
