/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Projection

/-!
# Reflections in affine subspaces

The linear part of the reflection in an affine subspace is the reflection in its direction
(`EuclideanGeometry.linearIsometryEquiv_reflection`).
-/

public section

namespace EuclideanGeometry

variable {𝕜 V P : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- **The linear part of the reflection in an affine subspace** is the reflection in the direction
of the subspace. -/
@[simp]
theorem linearIsometryEquiv_reflection (s : AffineSubspace 𝕜 P) [Nonempty s]
    [s.direction.HasOrthogonalProjection] :
    (reflection s).linearIsometryEquiv = s.direction.reflection := by
  obtain ⟨x, hx⟩ := ‹Nonempty s›
  ext v
  have h := (reflection s).map_vadd x v
  rw [reflection_apply_of_mem s (v +ᵥ x) hx, (reflection_eq_self_iff x).2 hx, vadd_vsub] at h
  exact (vadd_right_cancel x h).symm

end EuclideanGeometry
