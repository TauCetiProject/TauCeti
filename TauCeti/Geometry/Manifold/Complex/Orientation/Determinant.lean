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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem det_toLinearEquiv_eq_of_coe_eq {A : E →L[ℝ] E} {e : E ≃L[ℝ] E}
    (he : e.toContinuousLinearMap = A) : LinearMap.det e.toLinearEquiv.toLinearMap = A.det := by
  rw [← he, ContinuousLinearMap.det, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]

variable [FiniteDimensional ℂ E]

private theorem exists_continuousLinearEquiv_of_det_ne_zero {A : E →L[ℝ] E}
    (hA : A.det ≠ 0) : ∃ e : E ≃L[ℝ] E, e.toContinuousLinearMap = A :=
  ⟨A.toContinuousLinearEquivOfDetNeZero hA, A.coe_toContinuousLinearEquivOfDetNeZero hA⟩

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) 1 X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) 1 Y]
  {f : X → Y} {x : X}

/-- A map preserves the canonical complex orientations at a point exactly when its real
manifold derivative there has positive determinant. -/
theorem isOrientationPreservingAt_complexManifoldOrientation_iff_det_pos :
    (complexManifoldOrientation E X).IsOrientationPreservingAt
      (complexManifoldOrientation E Y) f x ↔
      0 < ContinuousLinearMap.det (M := E) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x) := by
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x
  constructor
  · intro h
    obtain ⟨e, he, ho⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).1 h
    let e' : E ≃L[ℝ] E := e
    simp only [orientationAt_complexManifoldOrientation_eq_complexOrientation] at ho
    calc
      0 < LinearMap.det e'.toLinearEquiv.toLinearMap :=
        (Orientation.map_eq_iff_det_pos (complexOrientation E) e'.toLinearEquiv
          card_fin_two_mul_finrank_complex).1 ho
      _ = A.det := det_toLinearEquiv_eq_of_coe_eq (A := A) (e := e') he
  · intro hd
    obtain ⟨e, he⟩ := exists_continuousLinearEquiv_of_det_ne_zero (A := A) hd.ne'
    refine (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq _ _ _ _ e he).2 ?_
    simp only [orientationAt_complexManifoldOrientation_eq_complexOrientation]
    refine (Orientation.map_eq_iff_det_pos (complexOrientation E) e.toLinearEquiv
      card_fin_two_mul_finrank_complex).2 ?_
    rw [det_toLinearEquiv_eq_of_coe_eq he]
    exact hd

/-- A map reverses the canonical complex orientations at a point exactly when its real
manifold derivative there has negative determinant. -/
theorem isOrientationReversingAt_complexManifoldOrientation_iff_det_neg :
    (complexManifoldOrientation E X).IsOrientationReversingAt
      (complexManifoldOrientation E Y) f x ↔
      ContinuousLinearMap.det (M := E) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x) < 0 := by
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x
  constructor
  · intro h
    obtain ⟨e, he, ho⟩ := (Manifold.Orientation.isOrientationReversingAt_iff _ _ _ _).1 h
    let e' : E ≃L[ℝ] E := e
    simp only [orientationAt_complexManifoldOrientation_eq_complexOrientation] at ho
    calc
      A.det = LinearMap.det e'.toLinearEquiv.toLinearMap :=
        (det_toLinearEquiv_eq_of_coe_eq (A := A) (e := e') he).symm
      _ < 0 := (Orientation.map_eq_neg_iff_det_neg (complexOrientation E) e'.toLinearEquiv
        card_fin_two_mul_finrank_complex).1 ho
  · intro hd
    obtain ⟨e, he⟩ := exists_continuousLinearEquiv_of_det_ne_zero (A := A) hd.ne
    refine (Manifold.Orientation.isOrientationReversingAt_iff_of_coe_eq _ _ _ _ e he).2 ?_
    simp only [orientationAt_complexManifoldOrientation_eq_complexOrientation]
    refine (Orientation.map_eq_neg_iff_det_neg (complexOrientation E) e.toLinearEquiv
      card_fin_two_mul_finrank_complex).2 ?_
    rw [det_toLinearEquiv_eq_of_coe_eq he]
    exact hd

end TauCeti
