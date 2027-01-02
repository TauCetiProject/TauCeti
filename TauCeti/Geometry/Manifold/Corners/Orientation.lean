/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Corners.Model
public import TauCeti.Geometry.Manifold.Boundary.LinearAlgebra.Basic
import Mathlib.Data.Fin.Parity
import TauCeti.LinearAlgebra.Ray

/-!
# Outward-first orientations of coordinate faces

The face with coordinate `i` zero in the positive quadrant has outward normal `-eᵢ`.
When its remaining coordinates retain their original order, its induced orientation has
sign `(-1)^(i+1)`. This file defines that orientation for either ambient orientation and
characterizes it by prepending any vector whose `i`th coordinate is negative.

The determinant formula for a linear map carrying one coordinate face to another keeps
track of both deleted coordinates. Together with positivity on the normal quotient, it
is the change-of-coordinates law needed to compare orientations in face charts.
The two induced orientations of a coordinate corner are opposite, using the same
parametrization of the corner in either order. Zero-dimensional faces are included.

The determinant and outward-first characterization proofs generalize the original formal
proofs of `ContinuousLinearMap.det_eq_normal_mul_boundary`,
`EuclideanSpace.det_cons_boundary`, and `Orientation.halfSpaceBoundaryOrientation_spec`.
Those half-space statements are now obtained by specializing these results at coordinate zero.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013),
  Chapters 15–16 (outward-first boundary orientations and manifolds with corners).
-/

public section

noncomputable section

open TauCeti

namespace EuclideanSpace

/-- Prepending a vector to a family in coordinate face `i` multiplies its determinant by
`(-1)^i` times the normal coordinate. -/
theorem det_cons_quadrantFace {n : ℕ} (i : Fin (n + 1))
    (v : EuclideanSpace ℝ (Fin (n + 1))) (w : Fin n → EuclideanSpace ℝ (Fin n)) :
    (basisFun (Fin (n + 1)) ℝ).toBasis.det
        (Fin.cons v (fun k ↦ euclideanQuadrantFaceParam i (w k))) =
      (-1 : ℝ) ^ (i : ℕ) * v i * (basisFun (Fin n) ℝ).toBasis.det w := by
  rw [Module.Basis.det_apply, Matrix.det_succ_row _ i]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, Fin.cons_zero, Fin.val_zero, add_zero, Fin.succAbove_zero]
    rw [Module.Basis.det_apply]
    congr 2
    ext j k
    simp [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  · intro j _ hj
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
    simp [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  · simp

end EuclideanSpace

namespace ContinuousLinearMap

/-- The determinant of a map carrying coordinate face `i` into coordinate face `j` splits
into its normal factor, the face determinant, and the signs of the two deleted coordinates.
The map and the normal factor may be singular. -/
theorem det_eq_normal_mul_quadrantFace {n : ℕ}
    (A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (i j : Fin (n + 1)) {a : ℝ} (hA : ∀ v, A v j = a * v i) :
    A.det = (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) * a *
      ((euclideanQuadrantFaceProj j).comp (A.comp (euclideanQuadrantFaceParam i))).det := by
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  let c := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let T := LinearMap.toMatrix b b A.toLinearMap
  have ht (k l : Fin (n + 1)) : T k l = A (b l) k := by
    simp [T, b, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  have hp (k : Fin n) : euclideanQuadrantFaceParam i (c k) = b (i.succAbove k) := by
    simp [b, c, EuclideanSpace.basisFun_apply, euclideanQuadrantFaceParam_def]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
  -- Fold the chosen coordinate matrix before expanding its determinant.
  change T.det = _
  rw [Matrix.det_succ_row _ j]
  rw [Finset.sum_eq_single i]
  · have hii : T j i = a := by simp [ht, hA, b, EuclideanSpace.basisFun_apply]
    rw [hii, add_comm (j : ℕ)]
    congr 2
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix c]
    congr 1
    ext k l
    simp only [Matrix.submatrix_apply, ht, LinearMap.toMatrix_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, hp]
    simp [c, OrthonormalBasis.coe_toBasis_repr_apply]
  · intro k _ hk
    have hzero : T j k = 0 := by simp [ht, hA, b, EuclideanSpace.basisFun_apply, hk]
    simp [hzero]
  · simp

end ContinuousLinearMap

namespace Orientation

/-- The outward-first orientation of coordinate face `i` of an oriented positive quadrant,
read in the original order of the remaining coordinates. -/
def quadrantFaceOrientation {n : ℕ}
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1)))
    (i : Fin (n + 1)) : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) :=
  (-1 : ℝˣ) ^ (i : ℕ) • halfSpaceBoundaryOrientation o

/-- Every coordinate face differs from the half-space boundary orientation by the sign
of moving its normal coordinate to the front. -/
theorem quadrantFaceOrientation_def {n : ℕ}
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1)))
    (i : Fin (n + 1)) : quadrantFaceOrientation o i =
      (-1 : ℝˣ) ^ (i : ℕ) • halfSpaceBoundaryOrientation o :=
  (rfl)

/-- The standard quadrant gives coordinate face `i` the sign `(-1)^(i+1)`. -/
@[simp]
theorem quadrantFaceOrientation_basisFun {n : ℕ} (i : Fin (n + 1)) :
    quadrantFaceOrientation (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation i =
      (-1 : ℝˣ) ^ ((i : ℕ) + 1) • (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation := by
  rw [quadrantFaceOrientation, halfSpaceBoundaryOrientation_basisFun, pow_succ,
    mul_smul, Module.Ray.neg_units_smul, one_smul]

/-- Reversing the ambient orientation reverses every face orientation. -/
@[simp]
theorem quadrantFaceOrientation_neg {n : ℕ}
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1)))
    (i : Fin (n + 1)) : quadrantFaceOrientation (-o) i = -quadrantFaceOrientation o i := by
  rw [quadrantFaceOrientation, halfSpaceBoundaryOrientation_neg, quadrantFaceOrientation,
    Module.Ray.units_smul_neg]

/-- At coordinate zero the quadrant face convention agrees with the half-space boundary. -/
@[simp]
theorem quadrantFaceOrientation_zero {n : ℕ}
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1))) :
    quadrantFaceOrientation o 0 = halfSpaceBoundaryOrientation o := by
  simp [quadrantFaceOrientation]

/-- A face basis is positive exactly when prepending an outward vector gives a positive
ambient basis. Only the normal coordinate of the outward vector matters. -/
theorem quadrantFaceOrientation_spec {n : ℕ}
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1)))
    (i : Fin (n + 1)) {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v i < 0)
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (b' : Module.Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (hb' : ⇑b' = Fin.cons v (fun k ↦ euclideanQuadrantFaceParam i (b k))) :
    b.orientation = quadrantFaceOrientation o i ↔ b'.orientation = o := by
  let e := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  let f := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hd : e.det b' = (-1 : ℝ) ^ (i : ℕ) * v i * f.det b := by
    rw [hb']
    exact EuclideanSpace.det_cons_quadrantFace i v b
  have he : halfSpaceBoundaryOrientation e.orientation = -f.orientation :=
    halfSpaceBoundaryOrientation_basisFun n
  have hp : b.orientation = f.orientation ↔ 0 < f.det b :=
    eq_comm.trans (f.orientation_eq_iff_det_pos b)
  have hn : b.orientation = -f.orientation ↔ f.det b < 0 := by
    rw [← f.orientation_ne_iff_eq_neg, ne_comm, b.orientation_ne_iff_eq_neg,
      f.orientation_eq_neg_iff_det_neg b]
  have hp' : b'.orientation = e.orientation ↔ 0 < e.det b' :=
    eq_comm.trans (e.orientation_eq_iff_det_pos b')
  have hn' : b'.orientation = -e.orientation ↔ e.det b' < 0 := by
    rw [← e.orientation_ne_iff_eq_neg, ne_comm, b'.orientation_ne_iff_eq_neg,
      e.orientation_eq_neg_iff_det_neg b']
  rcases e.orientation_eq_or_eq_neg o with rfl | rfl <;>
    rcases Nat.even_or_odd (i : ℕ) with hi | hi <;>
    simp only [quadrantFaceOrientation, hi.neg_one_pow, halfSpaceBoundaryOrientation_neg,
      he, Module.Ray.neg_units_smul, one_smul, Module.Ray.neg_neg, hp, hn, hp', hn', hd] <;>
    constructor <;> intro h <;> nlinarith

/-- An ambient linear equivalence and its restriction to a coordinate face transport the
outward-first face orientations compatibly if they preserve the outward normal ray in the
quotient. The normal condition tests the standard outward vector and permits tangential
components in its image. -/
theorem map_quadrantFaceOrientation {n : ℕ}
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1)))
    (i j : Fin (n + 1))
    (A : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hface : ∀ w, A (euclideanQuadrantFaceParam i w) = euclideanQuadrantFaceParam j (B w))
    (hout : A (-EuclideanSpace.single i 1) j < 0) :
    Orientation.map (Fin n) B (quadrantFaceOrientation o i) =
      quadrantFaceOrientation (Orientation.map (Fin (n + 1)) A o) j := by
  let e := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let v : EuclideanSpace ℝ (Fin (n + 1)) := -EuclideanSpace.single i 1
  have hv : v i < 0 := by simp [v]
  have hd : IsUnit (e.det (Fin.cons v (fun k ↦ euclideanQuadrantFaceParam i (b k)))) := by
    rw [EuclideanSpace.det_cons_quadrantFace, b.det_self]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by positivity) hv.ne) one_ne_zero)
  obtain ⟨hli, hspan⟩ := e.is_basis_iff_det.mpr hd
  let c := Module.Basis.mk hli hspan.ge
  have hc : ⇑c = Fin.cons v (fun k ↦ euclideanQuadrantFaceParam i (b k)) :=
    Module.Basis.coe_mk _ _
  have hAc : ⇑(c.map A) =
      Fin.cons (A v) (fun k ↦ euclideanQuadrantFaceParam j ((b.map B) k)) := by
    ext k
    refine Fin.cases ?_ (fun k ↦ ?_) k
    · simp [Module.Basis.map_apply, hc]
    · simp [Module.Basis.map_apply, hc, hface]
  apply ((b.map B).eq_iff_eq_orientation_iff _ _).mpr
  rw [Module.Basis.orientation_map, (Orientation.map (Fin n) B).injective.eq_iff]
  have hi := quadrantFaceOrientation_spec o i hv b c hc
  have hj := quadrantFaceOrientation_spec (Orientation.map (Fin (n + 1)) A o) j hout
    (b.map B) (c.map A) hAc
  rw [Module.Basis.orientation_map, Module.Basis.orientation_map,
    (Orientation.map (Fin (n + 1)) A).injective.eq_iff] at hj
  exact (eq_comm.trans hi).trans (eq_comm.trans hj).symm

/-- Each coordinate face orientation changes the standard-basis sign by `(-1)^(i+1)`,
including when the face is zero-dimensional. -/
@[simp↓]
theorem signBasis_quadrantFaceOrientation {n : ℕ}
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1)))
    (i : Fin (n + 1)) :
    signBasis (quadrantFaceOrientation o i) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis =
      (-1 : ℤˣ) ^ ((i : ℕ) + 1) *
        signBasis o (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis := by
  rw [quadrantFaceOrientation, pow_succ]
  rcases Nat.even_or_odd (i : ℕ) with hi | hi <;>
    simp [hi.neg_one_pow, Module.Ray.neg_units_smul, signBasis_halfSpaceBoundaryOrientation]

/-- The two orders of taking the boundary at a coordinate corner give opposite orientations,
read in the same order of the remaining coordinates. This is the sign cancellation for the
two lifts of every codimension-two corner. -/
theorem quadrantFaceOrientation_quadrantFaceOrientation {n : ℕ}
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1 + 1))) (Fin (n + 1 + 1)))
    (i : Fin (n + 1 + 1)) (j : Fin (n + 1)) :
    quadrantFaceOrientation (quadrantFaceOrientation o i) j =
      -quadrantFaceOrientation (quadrantFaceOrientation o (i.succAbove j)) (j.predAbove i) := by
  simp only [quadrantFaceOrientation,
    Module.Ray.units_smul_of_map_neg halfSpaceBoundaryOrientation_neg,
    smul_smul, ← pow_add]
  rw [add_comm (j : ℕ), add_comm (j.predAbove i : ℕ),
    Fin.neg_one_pow_succAbove_add_predAbove]
  simp [Module.Ray.neg_units_smul, Module.Ray.neg_neg]

end Orientation
