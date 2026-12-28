/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic

import TauCeti.Analysis.Convex.AffineSubspaceCover

/-!
# Common zero loci of affine functions on convex sets

For a finite family of affine maps on a nonempty convex set over a linearly ordered field,
`Convex.exists_mem_zero_iff_forall` finds a single point detecting which maps vanish on
the whole set. This supplies the active-inequality classification of polyhedral faces.
A segment between a strictly feasible point and a point violating one affine row
crosses that row at zero, while the other rows remain strict.

Adapted from `Mei/Geometry/Convex/Polyhedron/Face.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `3d2e9c869ee44c41ae9c7b5c6e2042898430d0ca` (Apache 2.0).
The single-active crossing lemma is adapted from
`Mei/Geometry/Convex/Polyhedron/Face/Facet.lean` at commit
`7f1e4c7714fb020473694755ad8748c8f15d0e7f`, with the same copyright and author.
-/

public section

open Set

section

variable {𝕜 V W ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V]
  [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]

/-- A nonempty convex set over a linearly ordered field has a point where each member of a finite
family of affine maps vanishes exactly when it vanishes on the whole set. -/
theorem Convex.exists_mem_zero_iff_forall {F : Set V} (hF : Convex 𝕜 F) (hne : F.Nonempty)
    [Finite ι] (g : ι → (V →ᵃ[𝕜] W)) :
    ∃ p ∈ F, ∀ j, g j p = 0 ↔ ∀ x ∈ F, g j x = 0 := by
  -- The image of `F` under the family is not covered by the coordinate kernels it leaves.
  have hcover : ¬ AffineMap.pi g '' F ⊆ ⋃ j : {j // ∃ x ∈ F, g j x ≠ 0},
      (LinearMap.ker (LinearMap.proj (R := 𝕜) (φ := fun _ : ι => W) j.val) : Set (ι → W)) := by
    rw [(hF.affine_image _).subset_iUnion_submodule_iff (hne.image _)]
    rintro ⟨⟨j, x, hx, hjx⟩, h⟩
    exact hjx (by simpa using h (mem_image_of_mem _ hx))
  obtain ⟨_, ⟨p, hp, rfl⟩, hpj⟩ := not_subset.mp hcover
  refine ⟨p, hp, fun j => ⟨fun hj x hx => ?_, fun h => h p hp⟩⟩
  by_contra hjx
  exact hpj (mem_iUnion.mpr ⟨⟨j, x, hx, hjx⟩, by simpa using hj⟩)

end

namespace TauCeti

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]

/-- The segment from a strictly feasible point to a point violating just row `j` crosses that
row at zero while all the other rows remain strict. -/
theorem exists_mem_openSegment_single_active (g : ι → (V →ᵃ[ℝ] ℝ)) (j : ι) {q x : V}
    (hq : ∀ l, g l q < 0) (hxj : 0 < g j x) (hx : ∀ l ≠ j, g l x ≤ 0) :
    ∃ p ∈ openSegment ℝ q x, g j p = 0 ∧ ∀ l ≠ j, g l p < 0 := by
  have hzero : 0 ∈ (g j) '' openSegment ℝ q x := by
    rw [image_openSegment, openSegment_eq_Ioo ((hq j).trans hxj)]
    exact ⟨hq j, hxj⟩
  obtain ⟨p, hp, hpj⟩ := hzero
  refine ⟨p, hp, hpj, fun l hl => ?_⟩
  rw [openSegment_eq_image_lineMap] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  rw [(g l).apply_lineMap, AffineMap.lineMap_apply_ring]
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr ht.2) (hq l))
    (mul_nonpos_of_nonneg_of_nonpos ht.1.le (hx l hl))

end TauCeti
