/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Join

/-!
# Convex hulls with a point adjoined

Mathlib's `convexHull_insert` writes the convex hull of `insert a s` as the convex join of `{a}`
with the convex hull of `s`, provided `s` is nonempty. This file states the membership form with
no nonemptiness hypothesis: a point of the convex hull of `insert a s` is either `a` itself or
lies on a segment from `a` to a point of the convex hull of `s` (`TauCeti.mem_convexHull_insert`).
Consequently, if `x ∈ t` and `t` is star-convex about every point of `s`, then
`convexHull 𝕜 (insert x s) ⊆ t` (`TauCeti.convexHull_insert_subset_of_forall_starConvex`). No
convexity of `s` is needed, because the points about which `t` is star-convex form a convex set.

The convex join of a point `x` with any set is star-convex about `x`
(`TauCeti.starConvex_convexJoin_singleton_left`), and it lies in every set star-convex about `x`
that contains the set (`StarConvex.convexJoin_singleton_subset`).
-/

public section

open Set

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
  -- The points about which `t` is star-convex form a convex set: if `t` is star-convex about
  -- `y₁` and `y₂`, it contains the triangle on `y₁`, `y₂` and any `z ∈ t`.
  have hconv : Convex 𝕜 {y | StarConvex 𝕜 y t} := by
    intro y₁ h₁ y₂ h₂ a b ha hb hab
    refine starConvex_iff_segment_subset.2 fun z hz ↦ ?_
    have hsub : convexHull 𝕜 {y₁, y₂, z} ⊆ t := by
      rw [← convexJoin_singleton_segment]
      exact h₁.convexJoin_singleton_subset (h₂.segment_subset hz)
    have hy : a • y₁ + b • y₂ ∈ convexHull 𝕜 {y₁, y₂, z} :=
      convex_convexHull 𝕜 _ (subset_convexHull 𝕜 _ (by simp)) (subset_convexHull 𝕜 _ (by simp))
        ha hb hab
    exact ((convex_convexHull 𝕜 _).segment_subset hy (subset_convexHull 𝕜 _ (by simp))).trans hsub
  intro z hz
  rcases mem_convexHull_insert.1 hz with rfl | ⟨y, hy, hzy⟩
  · exact hx
  · have hs : s ⊆ {y | StarConvex 𝕜 y t} := h
    exact StarConvex.segment_subset (convexHull_min hs hconv hy) hx (segment_symm 𝕜 x y ▸ hzy)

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
