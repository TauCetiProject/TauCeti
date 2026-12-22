/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Sign.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Reindex

/-!
# The signed adjugate

Let `A` be a matrix with rows `m` and columns `n` over a linearly ordered commutative ring. A
bijection `e : n ≃ m` makes it the square matrix `A.submatrix id e.symm`, whose determinant depends
on `e` only up to sign. So `|det|` does not depend on `e`. The *signed adjugate* of `A` is the
matrix `sign(det) • adj` with rows `n` and columns `m` (`Matrix.signedAdjugate`). It does not depend
on `e` either (`Matrix.signedAdjugate_eq`), and it is a two-sided inverse of `A` up to `|det|`
(`Matrix.mul_signedAdjugate`, `Matrix.signedAdjugate_mul`). For a matrix whose rows and columns have
no common order, these are the substitutes for the determinant and the adjugate.

A two-sided inverse `N` of `M` up to a non-zero-divisor `c` describes the vectors of the form
`M a` by congruences: `v` is one exactly when `c` divides every coordinate of `N v`
(`Matrix.exists_mulVec_eq_iff_forall_dvd`).

## Main definitions

* `Matrix.signedAdjugate A e`: the signed adjugate of `A`.

## Main results

* `Matrix.adjugate_submatrix_id_perm`: permuting the columns permutes the rows of the adjugate and
  multiplies it by the sign.
* `Matrix.abs_det_submatrix_id_symm_eq`: the absolute value of the determinant of a matrix squared
  along a bijection does not depend on the bijection.
* `Matrix.signedAdjugate_eq`: the signed adjugate does not depend on the bijection.
* `Matrix.mul_signedAdjugate`, `Matrix.signedAdjugate_mul`: the adjugate identities.
* `Matrix.signedAdjugate_submatrix`: reindexing the rows and the columns.
* `Matrix.exists_mulVec_eq_iff_forall_dvd`: the image of a matrix with an inverse up to a
  non-zero-divisor.
-/

public section

namespace Matrix

variable {m n R : Type*}

/-- **Solvability by congruences.** Let `N` be a two-sided inverse of `M` up to a non-zero-divisor
`c`. Then `M a = v` has a solution `a` exactly when `c` divides every coordinate of `N v`. -/
theorem exists_mulVec_eq_iff_forall_dvd [CommSemiring R] [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {M : Matrix m n R} {N : Matrix n m R} {c : R} (hc : IsLeftRegular c)
    (hMN : M * N = c • 1) (hNM : N * M = c • 1) {v : m → R} :
    (∃ a, M *ᵥ a = v) ↔ ∀ j, c ∣ (N *ᵥ v) j := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨a, rfl⟩ j
    rw [mulVec_mulVec, hNM, smul_mulVec, one_mulVec]
    exact dvd_mul_right _ _
  · choose a ha using h
    refine ⟨a, funext fun i ↦ hc ?_⟩
    have hv : c • (M *ᵥ a) = c • v := by
      rw [← mulVec_smul, show c • a = N *ᵥ v from (funext ha).symm, mulVec_mulVec, hMN,
        smul_mulVec, one_mulVec]
    exact congrFun hv i

variable [Fintype m] [DecidableEq m] [CommRing R]

/-- Permuting the columns of a square matrix permutes the rows of the adjugate, and multiplies it by
the sign of the permutation. -/
theorem adjugate_submatrix_id_perm (A : Matrix m m R) (σ : Equiv.Perm m) :
    (A.submatrix id σ).adjugate = (Equiv.Perm.sign σ : R) • A.adjugate.submatrix σ id := by
  -- `A.submatrix id σ` is the product of `A` with the permutation matrix `P`, whose inverse is `Q`.
  set P : Matrix m m R := (1 : Matrix m m R).submatrix id σ
  set Q : Matrix m m R := (1 : Matrix m m R).submatrix σ id
  have hPQ : P * Q = 1 := by rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id]
  have hP : P.det = Equiv.Perm.sign σ := by rw [det_permute', det_one, mul_one]
  have hA : A.submatrix id σ = A * P := by
    rw [← submatrix_id_id A, ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_one,
      submatrix_id_id]
  rw [hA, adjugate_mul_distrib, adjugate_eq_det_smul_of_mul_eq_one hPQ, hP, Matrix.smul_mul]
  congr 1
  nth_rw 1 [← submatrix_id_id A.adjugate]
  rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul]

variable [LinearOrder R]

/-- The absolute value of the determinant of a matrix squared along a bijection `e` of its column
index onto its row index does not depend on `e`. -/
theorem abs_det_submatrix_id_symm_eq (A : Matrix m n R) (e e' : n ≃ m) :
    |(A.submatrix id e'.symm).det| = |(A.submatrix id e.symm).det| := by
  rw [det_submatrix_id_symm_eq_sign_mul_det A e e']
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e'.symm.trans e)) with hs | hs <;> simp [hs]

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

/-- `sign a * a = |a|` when the order of the ring is only compatible with the addition. Mathlib's
`sign_mul_self` asks for a strictly ordered ring. -/
private theorem coe_sign_mul_self_eq_abs (a : R) : (SignType.sign a : R) * a = |a| := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · simp [sign_neg h, abs_of_neg h]
  · simp
  · simp [sign_pos h, abs_of_pos h]

/-- `A` times its signed adjugate is `|det| • 1`. -/
@[simp]
theorem mul_signedAdjugate [Fintype n] (A : Matrix m n R) (e : n ≃ m) :
    A * A.signedAdjugate e = |(A.submatrix id e.symm).det| • 1 := by
  have h : A = (A.submatrix id e.symm).submatrix id e := by simp
  rw [signedAdjugate_def, Matrix.mul_smul]
  nth_rw 2 [h]
  rw [submatrix_mul_equiv, mul_adjugate]
  simp [smul_smul, coe_sign_mul_self_eq_abs]

/-- The signed adjugate of `A` times `A` is `|det| • 1`. -/
@[simp]
theorem signedAdjugate_mul [DecidableEq n] (A : Matrix m n R) (e : n ≃ m) :
    A.signedAdjugate e * A = |(A.submatrix id e.symm).det| • 1 := by
  have h : A = (A.submatrix id e.symm).submatrix id e := by simp
  rw [signedAdjugate_def, Matrix.smul_mul]
  nth_rw 3 [h]
  rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, adjugate_mul]
  simp [submatrix_smul, smul_smul, coe_sign_mul_self_eq_abs]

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
