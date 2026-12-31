/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.RCLike.Basic

/-!
# Convexity with scalars in an `RCLike` field

The open half-planes `{z | r < im z}` and `{z | im z < r}` of an `RCLike` field are convex over
`ℝ`. These are the `RCLike` counterparts of Mathlib's `Complex.convex_halfSpace_im_gt` and
`Complex.convex_halfSpace_im_lt`; over `ℝ`, where `im = 0`, each is either empty or everything.

Let `𝕜` be `ℝ` or `ℂ` (`RCLike 𝕜`), ordered by `ComplexOrder`, and let `E` be a `𝕜`-module with a
compatible real structure (`IsScalarTower ℝ 𝕜 E`). The nonnegative elements of `𝕜` for this order
are exactly the images of the nonnegative reals, and its positive elements the images of the
positive reals. A convex combination with coefficients in `𝕜` is therefore a real convex
combination, and the segments, open segments and star-convex sets defined over `𝕜` are the real
ones. These complete Mathlib's `convex_RCLike_iff_convex_real`, the same comparison for convex
sets. They let a statement about segments of a complex topological vector space be proved, or
used, through the real theory, as calculus on locally convex spaces over `ℝ` or `ℂ` does when it
restricts a map to segments and lines.

## Main results

* `RCLike.convex_halfSpace_im_gt`, `RCLike.convex_halfSpace_im_lt`: the open half-planes above
  and below a horizontal line are convex.
* `TauCeti.segment_RCLike_eq_segment_real`: `segment 𝕜 x y = segment ℝ x y`.
* `TauCeti.openSegment_RCLike_eq_openSegment_real`: `openSegment 𝕜 x y = openSegment ℝ x y`.
* `TauCeti.starConvex_RCLike_iff_starConvex_real`: `StarConvex 𝕜 x s ↔ StarConvex ℝ x s`.
-/

public section

namespace RCLike

variable {K : Type*} [RCLike K]

/-- The open half-plane above a horizontal line is convex. -/
theorem convex_halfSpace_im_gt (r : ℝ) : Convex ℝ {z : K | r < im z} :=
  convex_halfSpace_gt imLm.isLinear r

/-- The open half-plane below a horizontal line is convex. -/
theorem convex_halfSpace_im_lt (r : ℝ) : Convex ℝ {z : K | im z < r} :=
  convex_halfSpace_lt imLm.isLinear r

end RCLike

open scoped ComplexOrder

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommMonoid E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E]

/-- Over `ℝ` or `ℂ`, ordered by `ComplexOrder`, the segment between two points is the real
segment. -/
theorem segment_RCLike_eq_segment_real (x y : E) : segment 𝕜 x y = segment ℝ x y := by
  refine Set.Subset.antisymm ?_ (segment.lift ℝ x y)
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  obtain ⟨r, hr, rfl⟩ := RCLike.nonneg_iff_exists_ofReal.mp ha
  obtain ⟨t, ht, rfl⟩ := RCLike.nonneg_iff_exists_ofReal.mp hb
  exact ⟨r, t, hr, ht, mod_cast hab, by simp only [RCLike.ofReal_alg, smul_one_smul]⟩

/-- Over `ℝ` or `ℂ`, ordered by `ComplexOrder`, the open segment between two points is the real
open segment. -/
theorem openSegment_RCLike_eq_openSegment_real (x y : E) :
    openSegment 𝕜 x y = openSegment ℝ x y := by
  refine Set.Subset.antisymm ?_ (openSegment.lift ℝ x y)
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  obtain ⟨r, hr, rfl⟩ := RCLike.pos_iff_exists_ofReal.mp ha
  obtain ⟨t, ht, rfl⟩ := RCLike.pos_iff_exists_ofReal.mp hb
  exact ⟨r, t, hr, ht, mod_cast hab, by simp only [RCLike.ofReal_alg, smul_one_smul]⟩

/-- Over `ℝ` or `ℂ`, ordered by `ComplexOrder`, a set is star-convex at a point exactly when it is
star-convex at that point over `ℝ`. -/
theorem starConvex_RCLike_iff_starConvex_real {x : E} {s : Set E} :
    StarConvex 𝕜 x s ↔ StarConvex ℝ x s := by
  simp only [starConvex_iff_segment_subset, segment_RCLike_eq_segment_real]

end TauCeti
