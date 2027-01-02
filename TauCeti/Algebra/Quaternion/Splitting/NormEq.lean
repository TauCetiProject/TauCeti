/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TauCeti.Algebra.Quaternion.NormForm

/-!
# Quaternion matrices from a norm equation

Given a factorization `a = u * v` and a solution of `b = x² - a y²`, the matrices
`!![0, u; v, 0]` and `!![x, -(u * y); v * y, -x]` anticommute and square to the scalars
`a` and `b`. This gives a common representation for the Steinberg, opposite-parameter,
square-parameter and Hamilton quaternion splittings, without requiring any units.
-/

public section

open scoped Quaternion

namespace QuaternionAlgebra

variable {R : Type*} [CommRing R] {a b u v x y : R}

/-- Images of the quaternion generators from a factorization and a norm equation. -/
private def normEqMatrixBasis (ha : a = u * v) (hb : b = x ^ 2 - a * y ^ 2) :
    Basis (Matrix (Fin 2) (Fin 2) R) a 0 b where
  i := !![0, u; v, 0]
  j := !![x, -(u * y); v * y, -x]
  k := !![a * y, -(u * x); v * x, -(a * y)]
  i_mul_i := by simp [Matrix.one_fin_two, ha, mul_comm]
  j_mul_j := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, ha] <;> ring
  i_mul_j := by simp [ha, mul_assoc, mul_left_comm]
  j_mul_i := by simp [ha, mul_left_comm, mul_comm]

/-- The representation of `ℍ[R,a,b]` attached to `a = u * v` and `b = x² - a y²`. -/
def normEqToMatrix (ha : a = u * v) (hb : b = x ^ 2 - a * y ^ 2) :
    ℍ[R,a,b] →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  (normEqMatrixBasis ha hb).liftHom

/-- Entries of the representation attached to the norm equation. -/
theorem normEqToMatrix_apply (ha : a = u * v) (hb : b = x ^ 2 - a * y ^ 2) (q : ℍ[R,a,b]) :
    normEqToMatrix ha hb q =
      !![q.re + q.imJ * x + q.imK * (a * y), u * (q.imI - q.imJ * y - q.imK * x);
        v * (q.imI + q.imJ * y + q.imK * x), q.re - q.imJ * x - q.imK * (a * y)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normEqToMatrix, normEqMatrixBasis, Basis.lift, Algebra.algebraMap_eq_smul_one] <;> ring

/-- The determinant of the representation is the quaternion norm form. -/
@[simp]
theorem det_normEqToMatrix (ha : a = u * v) (hb : b = x ^ 2 - a * y ^ 2) (q : ℍ[R,a,b]) :
    (normEqToMatrix ha hb q).det = normForm a 0 b q := by
  rw [normEqToMatrix_apply, Matrix.det_fin_two_of, normForm_apply_coordinates]
  simp only [hb, ha]
  ring

/-- Quaternion conjugation acts by the adjugate in the representation. -/
@[simp]
theorem normEqToMatrix_star (ha : a = u * v) (hb : b = x ^ 2 - a * y ^ 2) (q : ℍ[R,a,b]) :
    normEqToMatrix ha hb (star q) = (normEqToMatrix ha hb q).adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [normEqToMatrix_apply] <;> ring

end QuaternionAlgebra
