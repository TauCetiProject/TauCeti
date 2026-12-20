/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Orientation

import Mathlib.Tactic.TypeStar

/-!
# Determinant criteria for the canonical complex orientation

For manifolds with the same finite-dimensional complex model `E`, the tangent orientations in
the preferred charts are both `complexOrientation E`. The sign criteria therefore use the real
manifold derivative as an endomorphism of `E`. A nonzero determinant makes this derivative
invertible, which implies real differentiability by `mdifferentiableAt_of_isInvertible_mfderiv`.
In dimension zero the determinant is `1` and every map preserves the canonical orientation.

## Main results

* `TauCeti.isOrientationPreservingAt_complexManifoldOrientation_iff_det_pos`
* `TauCeti.isOrientationReversingAt_complexManifoldOrientation_iff_det_neg`
-/

public section

open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) 1 X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) 1 Y]
  {f : X → Y} {x : X}

/-- A map preserves the canonical complex orientations at a point exactly when its real
manifold derivative there has positive determinant. -/
theorem isOrientationPreservingAt_complexManifoldOrientation_iff_det_pos :
    (complexManifoldOrientation E X).IsOrientationPreservingAt
      (complexManifoldOrientation E Y) f x ↔
      0 < ContinuousLinearMap.det (M := E) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x) := by
  rw [Manifold.Orientation.isOrientationPreservingAt_iff]
  simp only [orientationAt_complexManifoldOrientation_eq_complexOrientation]
  constructor
  · rintro ⟨e, he, ho⟩
    rw [← he]
    exact (Orientation.map_eq_iff_det_pos (complexOrientation E) e.toLinearEquiv
      card_fin_two_mul_finrank_complex).1 ho
  · intro hd
    let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x
    let e := A.toContinuousLinearEquivOfDetNeZero hd.ne'
    have he : (e : E →L[ℝ] E) = A := A.coe_toContinuousLinearEquivOfDetNeZero hd.ne'
    refine ⟨e, he, (Orientation.map_eq_iff_det_pos (complexOrientation E) e.toLinearEquiv
      card_fin_two_mul_finrank_complex).2 ?_⟩
    change 0 < (e : E →L[ℝ] E).det
    rwa [he]

/-- A map reverses the canonical complex orientations at a point exactly when its real
manifold derivative there has negative determinant. -/
theorem isOrientationReversingAt_complexManifoldOrientation_iff_det_neg :
    (complexManifoldOrientation E X).IsOrientationReversingAt
      (complexManifoldOrientation E Y) f x ↔
      ContinuousLinearMap.det (M := E) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x) < 0 := by
  rw [Manifold.Orientation.isOrientationReversingAt_iff]
  simp only [orientationAt_complexManifoldOrientation_eq_complexOrientation]
  constructor
  · rintro ⟨e, he, ho⟩
    rw [← he]
    exact (Orientation.map_eq_neg_iff_det_neg (complexOrientation E) e.toLinearEquiv
      card_fin_two_mul_finrank_complex).1 ho
  · intro hd
    let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x
    let e := A.toContinuousLinearEquivOfDetNeZero hd.ne
    have he : (e : E →L[ℝ] E) = A := A.coe_toContinuousLinearEquivOfDetNeZero hd.ne
    refine ⟨e, he, (Orientation.map_eq_neg_iff_det_neg (complexOrientation E) e.toLinearEquiv
      card_fin_two_mul_finrank_complex).2 ?_⟩
    change (e : E →L[ℝ] E).det < 0
    rwa [he]

end TauCeti
