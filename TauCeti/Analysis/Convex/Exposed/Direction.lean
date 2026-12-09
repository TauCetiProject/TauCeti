/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

/-!
# Directions of exposed sets

An exposing functional is constant on its exposed set and strictly smaller on the
other points of the parent set. It annihilates the direction of the exposed set.
These facts allow an exposing functional to serve as an outward conormal.

## Attribution

Adapted from `Mei/Analysis/Convex/Exposed.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original author: Codex. Original copyright: Mei contributors.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 V : Type*} [Ring 𝕜] [PartialOrder 𝕜] [TopologicalSpace 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] {P : Set V}

/-- Given one maximizer, the exposed set consists of the points with the same functional value. -/
theorem mem_toExposed_iff_of_mem (l : V →L[𝕜] 𝕜) {x y : V} (hy : y ∈ l.toExposed P) :
    x ∈ l.toExposed P ↔ x ∈ P ∧ l x = l y := by
  constructor
  · intro hx
    exact ⟨hx.1, le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)⟩
  · rintro ⟨hx, hxy⟩
    exact ⟨hx, fun z hz => hxy ▸ hy.2 z hz⟩

/-- The functional is strictly smaller away from the exposed set. -/
theorem apply_lt_of_notMem_toExposed (l : V →L[𝕜] 𝕜) {x y : V} (hx : x ∈ P)
    (hxF : x ∉ l.toExposed P) (hy : y ∈ l.toExposed P) : l x < l y :=
  lt_of_le_of_ne (hy.2 x hx) fun hxy => hxF ((l.mem_toExposed_iff_of_mem hy).mpr ⟨hx, hxy⟩)

/-- The functional is positive on the displacement from a non-maximizing point of the
parent set to a maximizer. -/
theorem apply_sub_pos_of_notMem_toExposed [AddRightStrictMono 𝕜] (l : V →L[𝕜] 𝕜) {x y : V}
    (hx : x ∈ P) (hxF : x ∉ l.toExposed P) (hy : y ∈ l.toExposed P) : 0 < l (y - x) := by
  rw [map_sub, sub_pos]
  exact l.apply_lt_of_notMem_toExposed hx hxF hy

/-- An exposing functional annihilates the direction of its exposed set. -/
theorem direction_affineSpan_toExposed_le_ker (l : V →L[𝕜] 𝕜) (P : Set V) :
    (affineSpan 𝕜 (l.toExposed P)).direction ≤ l.toLinearMap.ker := by
  rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact LinearMap.mem_ker.mpr (by
    simp only [ContinuousLinearMap.coe_coe, vsub_eq_sub, map_sub]
    exact sub_eq_zero.mpr ((l.mem_toExposed_iff_of_mem hy).mp hx).2)

/-- A vector with nonzero functional value lies outside the direction of the exposed set. -/
theorem notMem_direction_affineSpan_toExposed_of_ne_zero (l : V →L[𝕜] 𝕜) (P : Set V) {v : V}
    (hv : l v ≠ 0) : v ∉ (affineSpan 𝕜 (l.toExposed P)).direction :=
  fun h => hv (LinearMap.mem_ker.mp (l.direction_affineSpan_toExposed_le_ker P h))

end ContinuousLinearMap
