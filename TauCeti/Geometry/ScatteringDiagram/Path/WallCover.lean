/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Basic

/-!
# Admissible paths under wall covers

When each closed wall is covered by pieces with the same affine span, every point
singular for the original walls is singular for the covering family. A path admissible
for the covering walls therefore gives a path through the original wall family with
the same vertices and segments. The cover may include extra walls.

Adapted from `Mei/Geometry/Convex/Polyhedron/Path/Coarsening.lean` in
[Mei](https://github.com/yuma-mizuno-lean/Mei) at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Like `WallComplement.restrictPrefunctor`,
the wall-cover map specializes `WallComplement.coarsenPrefunctor`.
-/

public section

open Set

namespace TauCeti

variable {V ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : ι → Set V} {W' : κ → Set V}
  (hclosed : ∀ j, IsClosed (W j))
  (hcover : ∀ j x, x ∈ W j → ∃ a, x ∈ W' a ∧ W' a ⊆ W j ∧
    affineSpan ℝ (W' a) = affineSpan ℝ (W j))

namespace WallComplement

include hclosed hcover in
/-- Forget the additional cuts of a wall cover, preserving ambient points and segments. -/
def wallCoverPrefunctor : WallComplement W' ⥤q WallComplement W :=
  coarsenPrefunctor (singularSupport_subset_of_wall_cover hclosed hcover) (fun j x hx => by
    obtain ⟨a, ha, _, hspan⟩ := hcover j x hx
    exact ⟨a, ha, le_of_eq (congrArg AffineSubspace.direction hspan.symm)⟩)

/-- The wall-cover map is the coarsening map induced by the same-span cover. -/
theorem wallCoverPrefunctor_def :
    wallCoverPrefunctor hclosed hcover =
      coarsenPrefunctor (singularSupport_subset_of_wall_cover hclosed hcover) (fun j x hx => by
        obtain ⟨a, ha, _, hspan⟩ := hcover j x hx
        exact ⟨a, ha, le_of_eq (congrArg AffineSubspace.direction hspan.symm)⟩) := (rfl)

/-- The vertex map keeps the same point in the ambient space. -/
@[simp]
theorem wallCoverPrefunctor_obj_val (x : WallComplement W') :
    ((wallCoverPrefunctor hclosed hcover).obj x).val = x.val := (rfl)

instance : (wallCoverPrefunctor hclosed hcover).MapReverse := by
  rw [wallCoverPrefunctor_def]
  infer_instance

/-- A target wall crossing occurs exactly when the segment crosses a same-span covering piece
contained in that wall, at the same parameter. -/
theorem mem_crossings_wallCoverPrefunctor (x y : WallComplement W') (j : ι) (t : ℝ) :
    (j, t) ∈ crossings ((wallCoverPrefunctor hclosed hcover).obj x)
      ((wallCoverPrefunctor hclosed hcover).obj y) ↔
      ∃ a, (a, t) ∈ crossings x y ∧ W' a ⊆ W j ∧
        affineSpan ℝ (W' a) = affineSpan ℝ (W j) := by
  simp only [mem_crossings, wallCoverPrefunctor_obj_val]
  constructor
  · rintro ⟨ht, hj⟩
    obtain ⟨a, ha, hsub, hspan⟩ := hcover j _ hj
    exact ⟨a, ⟨ht, ha⟩, hsub, hspan⟩
  · rintro ⟨a, ⟨ht, ha⟩, hsub, _⟩
    exact ⟨ht, hsub ha⟩

/-- If the segment crosses exactly one covering wall at exactly one parameter, the original
walls crossed are exactly those containing that wall, all at that parameter. -/
theorem mem_crossings_wallCoverPrefunctor_iff_of_singleton
    {x y : WallComplement W'} {a : κ} {t : ℝ} (ht : crossings x y = {(a, t)})
    (j : ι) (s : ℝ) :
    (j, s) ∈ crossings ((wallCoverPrefunctor hclosed hcover).obj x)
      ((wallCoverPrefunctor hclosed hcover).obj y) ↔ W' a ⊆ W j ∧ s = t := by
  constructor
  · intro hj
    obtain ⟨b, hb, hsub, -⟩ := (mem_crossings_wallCoverPrefunctor hclosed hcover x y j s).mp hj
    have ⟨rfl, rfl⟩ : b = a ∧ s = t := by simpa [ht] using hb
    exact ⟨hsub, rfl⟩
  · rintro ⟨hsub, hs⟩
    subst s
    have he := (mem_crossings x y a t).mp (by simp [ht])
    apply (mem_crossings _ _ j t).mpr
    simpa only [wallCoverPrefunctor_obj_val] using And.intro he.1 (hsub he.2)

end WallComplement
end TauCeti

namespace Quiver.Path

open TauCeti

variable {V ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : ι → Set V} {W' : κ → Set V}
  (hclosed : ∀ j, IsClosed (W j))
  (hcover : ∀ j x, x ∈ W j → ∃ a, x ∈ W' a ∧ W' a ⊆ W j ∧
    affineSpan ℝ (W' a) = affineSpan ℝ (W j))

/-- Reading a path in a covered wall family preserves its ambient vertex list. -/
theorem vertices_map_val_wallCoverPrefunctor {x y : WallComplement W'}
    (p : AdmissiblePLPath x y) :
    ((WallComplement.wallCoverPrefunctor hclosed hcover).mapPath p).vertices.map
      WallComplement.val = p.vertices.map WallComplement.val := by
  simp only [Prefunctor.vertices_mapPath, List.map_map, Function.comp_def,
    WallComplement.wallCoverPrefunctor_obj_val]

/-- Forgetting the additional cuts of a wall cover preserves the continuous realization,
with endpoints identified by their ambient values. -/
@[simp]
theorem toContinuousPath_wallCoverPrefunctor {x y : WallComplement W'}
    (p : AdmissiblePLPath x y) :
    toContinuousPath ((WallComplement.wallCoverPrefunctor hclosed hcover).mapPath p) =
      (toContinuousPath p).cast (WallComplement.wallCoverPrefunctor_obj_val hclosed hcover x)
        (WallComplement.wallCoverPrefunctor_obj_val hclosed hcover y) := by
  unfold WallComplement.wallCoverPrefunctor
  -- The public wall-cover map hides its body. Here the coarsening map's endpoints
  -- compute to the original ambient endpoints, so the endpoint cast is reflexive.
  rw [_root_.Path.cast_rfl_rfl]
  exact toContinuousPath_coarsenPrefunctor _ _ p

end Quiver.Path
