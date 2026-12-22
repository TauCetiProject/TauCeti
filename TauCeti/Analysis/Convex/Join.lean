/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Join
public import TauCeti.Analysis.Convex.Star

import Mathlib.Analysis.Convex.Between
import Mathlib.Tactic.Module

/-!
# Convex hulls with a point adjoined

Mathlib's `convexHull_insert` writes the convex hull of `insert a s` as the convex join of `{a}`
with the convex hull of `s`, provided `s` is nonempty. This file states the membership form with
no nonemptiness hypothesis: a point of the convex hull of `insert a s` is either `a` itself or
lies on a segment from `a` to a point of the convex hull of `s` (`TauCeti.mem_convexHull_insert`).
Consequently, if `x ∈ t` and `t` is star-convex about every point of `s`, then
`convexHull 𝕜 (insert x s) ⊆ t` (`TauCeti.convexHull_insert_subset_of_forall_starConvex`). No
convexity of `s` is needed, because the points about which `t` is star-convex form a convex set
(`Set.convex_setOf_starConvex`).

The convex join of a point `x` with any set is star-convex about `x`
(`TauCeti.starConvex_convexJoin_singleton_left`), and it lies in every set star-convex about `x`
that contains the set (`StarConvex.convexJoin_singleton_subset`).

The image of a convex join under an affine map is the convex join of the images
(`AffineMap.image_convexJoin`).

The convex join of `{a}` with the segment `[b, c]`, the triangle with vertices `a`, `b` and `c`, is
the image of the standard triangle `{z ≥ 0, z 0 + z 1 ≤ 1}` under the affine map
`z ↦ a + z 0 (b - a) + z 1 (c - a)` (`TauCeti.convexJoin_singleton_segment_eq_image`). This
parametrisation computes the volume of a triangle from the volume of the standard one.
-/

public section

open Set

namespace TauCeti

section LinearOrderedField

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {s t : Set E} {a x : E}

/-- A point of the convex hull of `insert a s` is either `a` or lies on a segment from `a` to a
point of the convex hull of `s`. Unlike `convexHull_insert`, this needs no nonemptiness of `s`. -/
theorem mem_convexHull_insert :
    x ∈ convexHull 𝕜 (insert a s) ↔ x = a ∨ ∃ y ∈ convexHull 𝕜 s, x ∈ segment 𝕜 a y := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  rw [convexHull_insert hs, convexJoin_singleton_left, mem_iUnion₂]
  refine ⟨fun ⟨y, hy, hxy⟩ => .inr ⟨y, hy, hxy⟩, ?_⟩
  rintro (rfl | ⟨y, hy, hxy⟩)
  · obtain ⟨y, hy⟩ := hs.convexHull (𝕜 := 𝕜)
    exact ⟨y, hy, left_mem_segment 𝕜 x y⟩
  · exact ⟨y, hy, hxy⟩

/-- If `x ∈ t` and `t` is star-convex about every point of `s`, then the convex hull of
`insert x s` lies in `t`. -/
theorem convexHull_insert_subset_of_forall_starConvex (hx : x ∈ t)
    (h : ∀ y ∈ s, StarConvex 𝕜 y t) : convexHull 𝕜 (insert x s) ⊆ t := by
  intro z hz
  rcases mem_convexHull_insert.1 hz with rfl | ⟨y, hy, hzy⟩
  · exact hx
  · exact StarConvex.segment_subset (t.convex_setOf_starConvex.convexHull_subset_iff.2 h hy) hx
      (segment_symm 𝕜 x y ▸ hzy)

/-- The convex join of `{a}` with the segment `[b, c]`, the triangle with vertices `a`, `b` and
`c`, is the image of the standard triangle `{z ≥ 0, z 0 + z 1 ≤ 1}` under the affine map
`z ↦ a + z 0 (b - a) + z 1 (c - a)`. -/
theorem convexJoin_singleton_segment_eq_image (a b c : E) :
    convexJoin 𝕜 {a} (segment 𝕜 b c) =
      (fun z : Fin 2 → 𝕜 ↦ a + z 0 • (b - a) + z 1 • (c - a)) ''
        {z | (∀ k, 0 ≤ z k) ∧ z 0 + z 1 ≤ 1} := by
  ext y
  rw [convexJoin_singleton_left, mem_iUnion₂]
  constructor
  · rintro ⟨p, ⟨a', b', ha', hb', hab', rfl⟩, ⟨s, t, hs, ht, hst, rfl⟩⟩
    refine ⟨![t * a', t * b'], ⟨fun k ↦ ?_, ?_⟩, ?_⟩
    · fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] <;> positivity
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    · obtain rfl : s = 1 - t := by linarith
      obtain rfl : a' = 1 - b' := by linarith
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      module
  · rintro ⟨z, ⟨hz0, hz1⟩, rfl⟩
    have h0 := hz0 0
    have h1 := hz0 1
    rcases (add_nonneg h0 h1).eq_or_lt with hs | hs
    · -- The apex itself.
      obtain ⟨hz0', hz1'⟩ : z 0 = 0 ∧ z 1 = 0 := ⟨by linarith, by linarith⟩
      refine ⟨b, left_mem_segment 𝕜 b c, ?_⟩
      simp only [hz0', hz1', zero_smul, add_zero]
      exact left_mem_segment 𝕜 a b
    · -- The point `a + s (p - a)` for `s = z 0 + z 1` and `p` on the segment `[b, c]`.
      set s := z 0 + z 1
      refine ⟨(z 0 / s) • b + (z 1 / s) • c,
        ⟨z 0 / s, z 1 / s, div_nonneg h0 hs.le, div_nonneg h1 hs.le,
          by rw [← add_div, div_self hs.ne'], rfl⟩,
        ⟨1 - s, s, by linarith, hs.le, by ring, ?_⟩⟩
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne']
      simp only [s]
      module

end LinearOrderedField

section OrderedSemiring

variable {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜] [AddCommMonoid E]
  [Module 𝕜 E]

/-- The convex join of `{x}` with any set, the union of the segments from `x` to its points, is
star-convex about `x`. -/
theorem starConvex_convexJoin_singleton_left (x : E) (t : Set E) :
    StarConvex 𝕜 x (convexJoin 𝕜 {x} t) := by
  rw [convexJoin_singleton_left]
  exact starConvex_iUnion₂ fun y _ ↦ (convex_segment x y).starConvex (left_mem_segment 𝕜 x y)

end OrderedSemiring

end TauCeti

/-- Coning a convex hull from a point outside the affine span of the base and an obstacle
preserves disjointness from the obstacle.

Adapted from `Mei/Analysis/Convex/Hull.lean` in [Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex. -/
theorem Disjoint.convexHull_insert_of_notMem_affineSpan
    {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup V] [Module 𝕜 V] {s t : Set V} {z : V}
    (h : Disjoint (convexHull 𝕜 s) t) (hz : z ∉ affineSpan 𝕜 (s ∪ t)) :
    Disjoint (convexHull 𝕜 (insert z s)) t := by
  refine Set.disjoint_left.mpr fun w hw hwt => ?_
  rcases TauCeti.mem_convexHull_insert.mp hw with rfl | ⟨y, hy, hwy⟩
  · exact hz (subset_affineSpan 𝕜 _ (Set.mem_union_right _ hwt))
  have hyA : y ∈ affineSpan 𝕜 (s ∪ t) :=
    affineSpan_mono 𝕜 Set.subset_union_left (convexHull_subset_affineSpan _ hy)
  exact hz (AffineSubspace.right_mem_of_wbtw (mem_segment_iff_wbtw.mp hwy).symm
    hyA (subset_affineSpan 𝕜 _ (Set.mem_union_right _ hwt))
    (ne_of_mem_of_not_mem hwt (h.notMem_of_mem_left hy)).symm)

section OrderedSemiring

variable {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  {s t : Set E} {x : E}

/-- The convex join of `{x}` with a subset `t` of a set `s` star-convex about `x`, the union of the
segments from `x` to the points of `t`, lies in `s`. -/
theorem StarConvex.convexJoin_singleton_subset (hs : StarConvex 𝕜 x s) (ht : t ⊆ s) :
    convexJoin 𝕜 {x} t ⊆ s := by
  rw [convexJoin_singleton_left]
  exact iUnion₂_subset fun y hy ↦ hs.segment_subset (ht hy)

end OrderedSemiring

section OrderedRing

variable {𝕜 E F : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddRightMono 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- The image of the convex join of two sets under an affine map is the convex join of their
images. -/
theorem AffineMap.image_convexJoin (f : E →ᵃ[𝕜] F) (s t : Set E) :
    f '' convexJoin 𝕜 s t = convexJoin 𝕜 (f '' s) (f '' t) := by
  simp_rw [convexJoin, image_iUnion₂, biUnion_image, image_segment]

end OrderedRing
