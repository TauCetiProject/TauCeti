/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Sign.Basic
import TauCeti.Data.SignType.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# The signed adjugate

Let `A` be a matrix with rows `m` and columns `n` over a linearly ordered commutative ring. A
bijection `e : n ≃ m` makes it the square matrix `A.submatrix id e.symm`, whose determinant depends
on `e` only up to sign. So `|det|` does not depend on `e`. The *signed adjugate* of `A` is the
matrix `sign(det) • adj` with rows `n` and columns `m` (`Matrix.signedAdjugate`). It does not depend
on `e` either (`Matrix.signedAdjugate_eq`), and it is a two-sided inverse of `A` up to `|det|`
(`Matrix.mul_signedAdjugate`, `Matrix.signedAdjugate_mul`). For a matrix whose rows and columns have
no common order, these are the substitutes for the determinant and the adjugate.

## Main definitions

* `Matrix.signedAdjugate A e`: the signed adjugate of `A`.

## Main results

* `Matrix.signedAdjugate_eq`: the signed adjugate does not depend on the bijection.
* `Matrix.mul_signedAdjugate`, `Matrix.signedAdjugate_mul`: the adjugate identities.
* `Matrix.signedAdjugate_submatrix`: reindexing the rows and the columns.
-/

public section

namespace Matrix

variable {m n R : Type*}

variable [Fintype m] [DecidableEq m] [CommRing R] [LinearOrder R]

/-- **The signed adjugate** `sign(det) • adj` of a matrix `A` with rows `m` and columns `n`, squared
along a bijection `e : n ≃ m`. It is read back as a matrix with rows `n` and columns `m`, and does
not depend on `e` (`Matrix.signedAdjugate_eq`). -/
noncomputable def signedAdjugate (A : Matrix m n R) (e : n ≃ m) : Matrix n m R :=
  (SignType.sign (A.submatrix id e.symm).det : R) •
    (A.submatrix id e.symm).adjugate.submatrix e id

/-- The signed adjugate is `sign(det) • adj` of the matrix squared along the bijection. -/
theorem signedAdjugate_def (A : Matrix m n R) (e : n ≃ m) :
    A.signedAdjugate e = (SignType.sign (A.submatrix id e.symm).det : R) •
      (A.submatrix id e.symm).adjugate.submatrix e id := by
  rw [signedAdjugate]

/-- The signed adjugate of a square matrix is `sign(det) • adj`. -/
@[simp]
theorem signedAdjugate_refl (A : Matrix m m R) :
    A.signedAdjugate (Equiv.refl m) = (SignType.sign A.det : R) • A.adjugate := by
  simp [signedAdjugate_def]

variable [IsOrderedAddMonoid R]

/-- `A` times its signed adjugate is `|det| • 1`. -/
@[simp]
theorem mul_signedAdjugate [Fintype n] (A : Matrix m n R) (e : n ≃ m) :
    A * A.signedAdjugate e = |(A.submatrix id e.symm).det| • 1 := by
  have h (B : Matrix m m R) : A * B.submatrix e id = A.submatrix id e.symm * B := by
    rw [← submatrix_id_mul_left, submatrix_id_id]
  rw [signedAdjugate_def, Matrix.mul_smul, h, mul_adjugate, smul_smul, TauCeti.coe_sign_mul_self]

/-- The signed adjugate of `A` times `A` is `|det| • 1`. -/
@[simp]
theorem signedAdjugate_mul [DecidableEq n] (A : Matrix m n R) (e : n ≃ m) :
    A.signedAdjugate e * A = |(A.submatrix id e.symm).det| • 1 := by
  have h (B : Matrix m m R) :
      B.submatrix e id * A = (B * A.submatrix id e.symm).submatrix e e := by
    simp [submatrix_mul _ _ _ _ _ Function.bijective_id]
  rw [signedAdjugate_def, Matrix.smul_mul, h, adjugate_mul, submatrix_smul, Pi.smul_apply,
    Pi.smul_apply, submatrix_one_equiv, smul_smul, TauCeti.coe_sign_mul_self]

/-- **The signed adjugate does not depend on the bijection.** -/
theorem signedAdjugate_eq (A : Matrix m n R) (e e' : n ≃ m) :
    A.signedAdjugate e' = A.signedAdjugate e := by
  have h : A.submatrix id e'.symm = (A.submatrix id e.symm).submatrix id (e'.symm.trans e) := by
    ext
    simp
  -- The signs of the determinant and of the adjugate cancel.
  rw [signedAdjugate_def, h, adjugate_submatrix_id_perm, det_permute', signedAdjugate_def]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e'.symm.trans e)) with hs | hs <;>
    ext i j <;> simp [hs, Left.sign_neg]

/-- Reindexing the rows of `A` along `r` and its columns along `c` reindexes the signed adjugate. -/
theorem signedAdjugate_submatrix {m' n' : Type*} [Fintype m'] [DecidableEq m'] (A : Matrix m n R)
    (e : n ≃ m) (r : m' ≃ m) (c : n' ≃ n) (e' : n' ≃ m') :
    (A.submatrix r c).signedAdjugate e' = (A.signedAdjugate e).submatrix c r := by
  have h : (A.submatrix r c).submatrix id e'.symm =
      (A.submatrix id (c.symm.trans (e'.trans r)).symm).submatrix r r := by
    ext
    simp
  rw [A.signedAdjugate_eq (c.symm.trans (e'.trans r)) e, signedAdjugate_def, h,
    det_submatrix_equiv_self, adjugate_submatrix_equiv_self, signedAdjugate_def]
  ext
  simp

end Matrix
