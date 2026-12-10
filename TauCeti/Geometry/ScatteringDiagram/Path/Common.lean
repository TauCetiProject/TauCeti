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
