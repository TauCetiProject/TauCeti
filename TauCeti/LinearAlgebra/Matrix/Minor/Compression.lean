/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Minor
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Principal minors as determinants of compressions

Let `P` be the coordinate projection onto a finite set `s` of indices. The principal minor of a
square matrix `A` on `s` is the determinant of `1 + P (A - 1)`, a matrix of the full size. If
`V U = 1`, the principal minor of `V A U` on `s` has the same form, with the idempotent `U P V` in
place of `P`. In this form the principal minors of a conjugate of `A` can be compared with those
of `A` itself.

## Main results

* `Matrix.principalMinor_eq_det_one_add_diagonal_mul_sub_one`: `det_s A = det (1 + P (A - 1))`.
* `Matrix.principalMinor_mul_mul_eq_det_of_mul_eq_one`: if `V U = 1`, then
  `det_s (V A U) = det (1 + U P V (A - 1))`.
-/

public section

namespace Matrix

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- The principal minor of `A` on `s` is the determinant `det (1 + P (A - 1))` of the compression of
`A` to the coordinates in `s`, where `P` is the coordinate projection onto them. -/
theorem principalMinor_eq_det_one_add_diagonal_mul_sub_one [Fintype ι] (A : Matrix ι ι R)
    (s : Finset ι) :
    A.principalMinor s = (1 + diagonal (fun i ↦ if i ∈ s then 1 else 0) * (A - 1)).det := by
  -- `P = E Eᵀ` for the inclusion `E` of the coordinates in `s`, and `Eᵀ (A - 1) E = A_s - 1`.
  let E : Matrix ι s R := (1 : Matrix ι ι R).submatrix id Subtype.val
  have hP : diagonal (fun i ↦ if i ∈ s then 1 else 0) = E * Eᵀ := by
    ext i j
    simp only [Matrix.mul_apply, E, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply,
      diagonal_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_coe_sort s (fun x ↦ if j = x then if i = x then (1 : R) else 0 else 0),
      Finset.sum_ite_eq]
    by_cases hij : i = j <;> simp [hij]
  have hE : Eᵀ * (A - 1) * E = A.submatrix Subtype.val Subtype.val - 1 := by
    ext a b
    simp [E, Matrix.mul_apply, Matrix.one_apply]
  rw [hP, Matrix.mul_assoc, det_one_add_mul_comm, hE, add_sub_cancel, principalMinor_def]

/-- Let `V U = 1`, for instance `V = Uᴴ` for a unitary `U`. The principal minor of `V A U` on `s` is
`det (1 + U P V (A - 1))`, where `P` is the coordinate projection onto the coordinates in `s`: the
determinant of the compression of `A` to the range of the idempotent `U P V`. -/
theorem principalMinor_mul_mul_eq_det_of_mul_eq_one [Fintype ι] {U V : Matrix ι ι R}
    (hVU : V * U = 1) (A : Matrix ι ι R) (s : Finset ι) :
    (V * A * U).principalMinor s =
      (1 + U * diagonal (fun i ↦ if i ∈ s then 1 else 0) * V * (A - 1)).det := by
  set P : Matrix ι ι R := diagonal fun i ↦ if i ∈ s then 1 else 0
  have h : P * (V * A * U - 1) = P * V * (A - 1) * U := by
    calc P * (V * A * U - 1) = P * V * A * U - P * (V * U) := by
          simp only [hVU, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
      _ = P * V * (A - 1) * U := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc P V U]
  rw [principalMinor_eq_det_one_add_diagonal_mul_sub_one, h, det_one_add_mul_comm,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]

end Matrix
