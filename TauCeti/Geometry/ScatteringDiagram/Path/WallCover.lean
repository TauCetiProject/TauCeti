/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Basic
import TauCeti.Combinatorics.Quiver.Prefunctor
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Admissible paths through a wall cover

Suppose each member of a closed wall family is covered by members of a second
family contained in it and with the same affine span. Admissible paths for the
cover give admissible paths for the original family, with identical vertices.
This allows additional cuts and overlapping original walls.

Adapted from `Mei/Geometry/Convex/Polyhedron/Path/Coarsening.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original copyright (c) 2026 Mei contributors. Original author Codex.
-/

public section

open Set

namespace TauCeti

variable {V ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : ι → Set V} {U : κ → Set V}
  (hclosed : ∀ j, IsClosed (W j))
  (hcover : ∀ j x, x ∈ W j →
    ∃ a, x ∈ U a ∧ U a ⊆ W j ∧ affineSpan ℝ (U a) = affineSpan ℝ (W j))

include hclosed hcover in
/-- Subdividing each closed wall into a cover by subsets of the same affine span
can only enlarge the singular support. -/
theorem singularSupport_subset_of_wallCover : singularSupport W ⊆ singularSupport U := by
  intro x hx
  by_contra hreg
  rcases mem_singularSupport.mp hx with ⟨j, hxj⟩ | ⟨j, k, hdir, hxj, hxk⟩
  · obtain ⟨a, hxa, haj, hspan⟩ := hcover j x (intrinsicFrontier_subset (hclosed j) hxj)
    have hxi := intrinsicInterior_mono_of_affineSpan_eq haj hspan
      (mem_intrinsicInterior_of_notMem_singularSupport hxa hreg)
    rw [← intrinsicClosure_sdiff_intrinsicInterior] at hxj
    exact hxj.2 hxi
  · obtain ⟨a, hxa, _, ha⟩ := hcover j x hxj
    obtain ⟨b, hxb, _, hb⟩ := hcover k x hxk
    exact hdir (congrArg AffineSubspace.direction
      (ha.symm.trans ((affineSpan_eq_of_notMem_singularSupport hreg hxa hxb).trans hb)))

namespace WallComplement

/-- Forget the extra cuts of a wall cover, retaining the ambient endpoints and
the straight segment between them. -/
def wallCoverPrefunctor : WallComplement U ⥤q WallComplement W where
  obj x := ⟨x.val, fun j hx => by
    obtain ⟨a, ha, _, _⟩ := hcover j x.val hx
    exact x.notMem a ha⟩
  map e := ⟨{
    transverse j := by
      rintro ⟨t, ht, hj⟩
      obtain ⟨a, ha, _, hspan⟩ := hcover j _ hj
      rw [← hspan]
      exact e.down.transverse a ⟨t, ht, ha⟩
    regular t ht := fun hs =>
      e.down.regular t ht (singularSupport_subset_of_wallCover hclosed hcover hs) }⟩

/-- Forgetting artificial cuts commutes with reversal of admissible segments. -/
instance : (wallCoverPrefunctor hclosed hcover).MapReverse where
  map_reverse' _ := Subsingleton.elim _ _

/-- A wall-cover map leaves the ambient point of each vertex unchanged. -/
@[simp]
theorem wallCoverPrefunctor_obj_val (x : WallComplement U) :
    ((wallCoverPrefunctor hclosed hcover).obj x).val = x.val := (rfl)

/-- A wall-cover map leaves the entire ambient vertex list of an admissible path unchanged. -/
theorem vertices_wallCoverPrefunctor {x y : WallComplement U} (p : AdmissiblePLPath x y) :
    ((wallCoverPrefunctor hclosed hcover).mapPath p).vertices.map WallComplement.val =
      p.vertices.map WallComplement.val := by
  rw [Prefunctor.vertices_mapPath, List.map_map]
  simp only [Function.comp_def, wallCoverPrefunctor_obj_val]

end WallComplement
end TauCeti
