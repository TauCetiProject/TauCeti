/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Model
public import TauCeti.Geometry.Manifold.Corners.Orientation

/-!
# Determinants at the boundary hyperplane

A linear map preserving the boundary hyperplane has determinant equal to its normal factor
times the determinant of its restriction. This is the algebra behind outward-first orientation.
The linear model orientation is
characterized by prepending an outward vector, including in dimension zero. The proofs
specialize the general coordinate-face calculations at coordinate zero.
-/

public section

noncomputable section

namespace TauCeti

/-- Inserting zero in coordinate zero is the half-space boundary parametrization. -/
@[simp]
theorem euclideanQuadrantFaceParam_zero (n : ℕ) :
    euclideanQuadrantFaceParam (0 : Fin (n + 1)) = euclideanHalfSpaceBoundaryParam n := by
  ext v k
  refine Fin.cases ?_ (fun k ↦ ?_) k
  · simp
  · simpa only [Fin.succAbove_zero, euclideanHalfSpaceBoundaryParam_apply_succ] using
      euclideanQuadrantFaceParam_apply_succAbove (0 : Fin (n + 1)) v k

/-- Deleting coordinate zero is the half-space boundary projection. -/
@[simp]
theorem euclideanQuadrantFaceProj_zero (n : ℕ) :
    euclideanQuadrantFaceProj (0 : Fin (n + 1)) = euclideanHalfSpaceBoundaryProj n := by
  ext v k
  simp

end TauCeti

namespace ContinuousLinearMap

open TauCeti

/-- The determinant splits into the normal factor and the boundary restriction determinant. -/
theorem det_eq_normal_mul_boundary {n : ℕ}
    (A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {a : ℝ} (hA : ∀ v, A v 0 = a * v 0) :
    A.det = a * ((euclideanHalfSpaceBoundaryProj n).comp
      (A.comp (euclideanHalfSpaceBoundaryParam n))).det := by
  simpa using A.det_eq_normal_mul_quadrantFace 0 0 hA

end ContinuousLinearMap

namespace EuclideanSpace

open TauCeti

/-- The standard-basis determinant of the prepended family equals `v 0` times the
boundary family's standard-basis determinant. -/
theorem det_cons_boundary {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 1)))
    (w : Fin n → EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
      (Fin.cons v (fun i ↦ euclideanHalfSpaceBoundaryParam n (w i))) =
        v 0 * (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det w := by
  simpa using det_cons_quadrantFace 0 v w

end EuclideanSpace

namespace Orientation

open TauCeti

/-- The boundary model orientation is characterized by placing an outward vector first. -/
theorem halfSpaceBoundaryOrientation_spec {n : ℕ}
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1)))
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v 0 < 0)
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (b' : Module.Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (hb' : ⇑b' = Fin.cons v (fun i ↦ euclideanHalfSpaceBoundaryParam n (b i))) :
    b.orientation = halfSpaceBoundaryOrientation o ↔ b'.orientation = o := by
  simpa using quadrantFaceOrientation_spec o 0 hv b b' (by simpa using hb')

end Orientation
