/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.Algebra.Quaternion.Splitting.SqAddSq

/-!
# Projective classes of integral quaternion matrices

`TauCeti.quaternionSplittingPGL` takes the projective class of a nonsingular matrix and
returns the identity for a singular matrix. Negation preserves this value and conjugation
inverts it. Under the conic equation the map is multiplicative on quaternions of nonzero
norm in the field.

The definition of `TauCeti.quaternionSplittingPGL` is adapted from the connection set
`lpsSet` in `ASGT/ExpanderGraphs/Constructions.lean` of B. Braams, `lean-ASGT`
(<https://github.com/bjbraams/lean-ASGT>).
-/

public section

open Matrix
open scoped MatrixGroups Quaternion

namespace TauCeti

section PGL

variable {K : Type*} [Field K] [DecidableEq K] {x y : K} {α : ℍ[ℤ]}

/-- The class in `PGL₂(K)` of the matrix `quaternionSplitting x y α`, with the junk value `1` if
the determinant of this matrix is `0`. -/
def quaternionSplittingPGL (x y : K) (α : ℍ[ℤ]) : PGL(2, K) :=
  if h : (quaternionSplitting x y α).det ≠ 0 then
    ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero _ h) else 1

/-- A matrix of nonzero determinant represents its class. -/
theorem quaternionSplittingPGL_of_det_ne_zero
    (h : (quaternionSplitting x y α).det ≠ 0) :
    quaternionSplittingPGL x y α =
      ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero _ h) :=
  dite_eq_left h

/-- The class has the junk value `1` when the determinant is `0`. -/
theorem quaternionSplittingPGL_of_det_eq_zero
    (h : (quaternionSplitting x y α).det = 0) : quaternionSplittingPGL x y α = 1 :=
  dite_eq_right (not_not.2 h)

/-- The matrix of `1` represents the identity class. -/
@[simp]
theorem quaternionSplittingPGL_one (x y : K) : quaternionSplittingPGL x y 1 = 1 := by
  have h : (quaternionSplitting x y 1).det ≠ 0 := by simp
  have hGL : GeneralLinearGroup.mkOfDetNeZero _ h = 1 := Units.ext (by simp)
  rw [quaternionSplittingPGL_of_det_ne_zero h, hGL, map_one]

/-- Opposite quaternions have the same class. -/
@[simp]
theorem quaternionSplittingPGL_neg (x y : K) (α : ℍ[ℤ]) :
    quaternionSplittingPGL x y (-α) = quaternionSplittingPGL x y α := by
  have hdet : (quaternionSplitting x y (-α)).det = (quaternionSplitting x y α).det := by
    simp [det_neg]
  by_cases h : (quaternionSplitting x y α).det = 0
  · rw [quaternionSplittingPGL_of_det_eq_zero h, quaternionSplittingPGL_of_det_eq_zero (hdet ▸ h)]
  · rw [quaternionSplittingPGL_of_det_ne_zero h,
      quaternionSplittingPGL_of_det_ne_zero (hdet ▸ h), ProjGenLinGroup.mk_eq_mk_iff]
    refine ⟨-1, Units.ext ?_⟩
    simp [scalar_apply, ← smul_one_eq_diagonal]

/-- Conjugate quaternions have inverse classes. -/
@[simp]
theorem quaternionSplittingPGL_star (x y : K) (α : ℍ[ℤ]) :
    quaternionSplittingPGL x y (star α) = (quaternionSplittingPGL x y α)⁻¹ := by
  have hdet : (quaternionSplitting x y (star α)).det = (quaternionSplitting x y α).det := by
    simp [det_adjugate]
  by_cases h : (quaternionSplitting x y α).det = 0
  · rw [quaternionSplittingPGL_of_det_eq_zero h, quaternionSplittingPGL_of_det_eq_zero (hdet ▸ h),
      inv_one]
  · rw [quaternionSplittingPGL_of_det_ne_zero h,
      quaternionSplittingPGL_of_det_ne_zero (hdet ▸ h), ← mul_eq_one_iff_eq_inv, ← map_mul]
    -- The product of the adjugate of a matrix with the matrix is a scalar matrix.
    convert ProjGenLinGroup.mk_scalar (n := Fin 2) (Units.mk0 _ h)
    refine Units.ext ?_
    simp [adjugate_mul, smul_one_eq_diagonal]

/-- For `x² + y² + 1 = 0`, taking classes is multiplicative on the quaternions whose norm is
nonzero in `K`. -/
theorem quaternionSplittingPGL_mul (h : x ^ 2 + y ^ 2 + 1 = 0) {β : ℍ[ℤ]}
    (hα : ((Quaternion.normSq α : ℤ) : K) ≠ 0) (hβ : ((Quaternion.normSq β : ℤ) : K) ≠ 0) :
    quaternionSplittingPGL x y (α * β) =
      quaternionSplittingPGL x y α * quaternionSplittingPGL x y β := by
  rw [← det_quaternionSplitting h] at hα hβ
  have hαβ : (quaternionSplitting x y (α * β)).det ≠ 0 := by
    rw [quaternionSplitting_mul h, det_mul]
    exact mul_ne_zero hα hβ
  rw [quaternionSplittingPGL_of_det_ne_zero hα, quaternionSplittingPGL_of_det_ne_zero hβ,
    quaternionSplittingPGL_of_det_ne_zero hαβ, ← map_mul]
  exact congrArg _ (Units.ext (by simp [quaternionSplitting_mul h]))

end PGL

end TauCeti
