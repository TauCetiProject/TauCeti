/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Basic
public import TauCeti.Combinatorics.Quiver.Symmetric
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Admissible paths under wall covers

When each closed wall is covered by pieces with the same affine span, every point
singular for the original walls is singular for the covering family. A path admissible
for the covering walls therefore gives a path through the original wall family with
the same vertices and segments. The cover may include extra walls.

Adapted from `Mei/Geometry/Convex/Polyhedron/Path/Coarsening.lean` and
`Mei/Geometry/Convex/Polyhedron/SingularSupport.lean` in
[Mei](https://github.com/yuma-mizuno-lean/Mei) at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors.
-/

public section

open Set

namespace TauCeti

variable {V ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : ι → Set V} {W' : κ → Set V}
  (hclosed : ∀ j, IsClosed (W j))
  (hcover : ∀ j x, x ∈ W j → ∃ a, x ∈ W' a ∧ W' a ⊆ W j ∧
    affineSpan ℝ (W' a) = affineSpan ℝ (W j))

include hclosed hcover in
/-- Covering each closed wall by pieces of the same affine span can only enlarge the
singular support. -/
theorem singularSupport_subset_of_wall_cover : singularSupport W ⊆ singularSupport W' := by
  intro x hx
  by_contra hregular
  rcases mem_singularSupport.mp hx with ⟨j, hxj⟩ | ⟨j, l, hne, hxj, hxl⟩
  · obtain ⟨a, hxa, hsub, hspan⟩ := hcover j x (intrinsicFrontier_subset (hclosed j) hxj)
    rw [← intrinsicClosure_sdiff_intrinsicInterior] at hxj
    exact hxj.2 (intrinsicInterior_mono_of_affineSpan_eq hsub hspan
      (mem_intrinsicInterior_of_notMem_singularSupport hxa hregular))
  · obtain ⟨a, hxa, -, hspan⟩ := hcover j x hxj
    obtain ⟨b, hxb, -, hspan'⟩ := hcover l x hxl
    exact hregular (mem_singularSupport.mpr (Or.inr ⟨a, b, by rwa [hspan, hspan'], hxa, hxb⟩))

namespace WallComplement

include hclosed hcover in
/-- Forget the additional cuts of a wall cover, preserving ambient points and segments. -/
def wallCoverPrefunctor : WallComplement W' ⥤q WallComplement W where
  obj x := ⟨x.val, fun j hx => by
    obtain ⟨a, ha, -, -⟩ := hcover j x.val hx
    exact x.notMem a ha⟩
  map e := ⟨{
    transverse := by
      rintro j ⟨t, ht, hxj⟩
      obtain ⟨a, ha, -, hspan⟩ := hcover j _ hxj
      rw [← hspan]
      exact e.down.transverse a ⟨t, ht, ha⟩
    regular := fun t ht hs => e.down.regular t ht
      (singularSupport_subset_of_wall_cover hclosed hcover hs) }⟩

/-- The vertex map keeps the same point in the ambient space. -/
@[simp]
theorem wallCoverPrefunctor_obj_val (x : WallComplement W') :
    ((wallCoverPrefunctor hclosed hcover).obj x).val = x.val := (rfl)

instance : (wallCoverPrefunctor hclosed hcover).MapReverse where
  map_reverse' _ := Subsingleton.elim _ _

/-- Forgetting the additional cuts preserves the full ambient vertex list of a polygonal path. -/
theorem vertices_wallCoverPrefunctor {x y : WallComplement W'} (p : AdmissiblePLPath x y) :
    ((wallCoverPrefunctor hclosed hcover).mapPath p).vertices.map WallComplement.val =
      p.vertices.map WallComplement.val := by
  simp [Prefunctor.vertices_mapPath, List.map_map, Function.comp_def]

end WallComplement
end TauCeti
