/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# The trace pairing `tr (Aᵀ * B)` of matrices

The trace pairing `A : B = tr (Aᵀ * B)` is the entrywise (Frobenius) contraction
`∑ i, ∑ j, A i j * B i j` of two matrices of the same shape. This file collects its
coordinate-free properties over rings without a star structure, spelled with Mathlib's
`Matrix.trace`, transpose and multiplication.

Bilinearity is Mathlib's `Matrix.trace_add`, `Matrix.trace_smul`, `Matrix.add_mul` and
`Matrix.transpose_add`; compatibility with transposition, `tr (Aᵀ * B) = tr (A * Bᵀ)`, is
Mathlib's `Matrix.trace_transpose_mul` applied to `A` and `Bᵀ`.

## Main results

* `Matrix.trace_transpose_mul_eq_sum`: the trace pairing is the sum of entrywise products.
* `Matrix.trace_transpose_mul_comm`: the trace pairing is symmetric.
* `Matrix.sum_mul_transpose_eq_neg_of_skew`: transposition negates the pairing with a skew matrix.
* `Matrix.sum_mul_antisymmetrize_eq_of_skew`: the pairing with a skew matrix depends only on the
  skew part of the other matrix.
* `Matrix.IsSymm.trace_transpose_mul_eq_zero`: symmetric and skew-symmetric matrices are
  orthogonal for the trace pairing.
* `Matrix.trace_transpose_mul_self_nonneg`, `Matrix.trace_transpose_mul_self_eq_zero_iff`: over a
  strictly ordered ring the trace pairing is positive definite.
* `Matrix.mul_self_le_trace_transpose_mul_self`: the trace pairing of a matrix with itself bounds
  the square of each entry.
* `Matrix.trace_transpose_mul_of_transpose_mul_eq_one`: the congruence `A ↦ O A Oᵀ` by a matrix
  with orthonormal columns, in particular by an orthogonal matrix, preserves the trace pairing.
-/

public section

namespace Matrix

variable {l m n R : Type*} [Fintype m] [Fintype n]

/-- The trace pairing `tr (Aᵀ * B)` is the sum `∑ i, ∑ j, A i j * B i j` of entrywise products. -/
theorem trace_transpose_mul_eq_sum [AddCommMonoid R] [Mul R] (A B : Matrix m n R) :
    (Aᵀ * B).trace = ∑ i, ∑ j, A i j * B i j := by
  simp only [trace, diag, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_comm

/-- The trace pairing is symmetric: `tr (Aᵀ * B) = tr (Bᵀ * A)`. -/
theorem trace_transpose_mul_comm [AddCommMonoid R] [CommMagma R] (A B : Matrix m n R) :
    (Aᵀ * B).trace = (Bᵀ * A).trace := by
  rw [← trace_transpose, transpose_mul, transpose_transpose]

/-- Swapping the indices of the second array negates its contraction against a skew array. -/
theorem sum_mul_transpose_eq_neg_of_skew [NonUnitalRing R]
    (A U : n → n → R) (hA : ∀ i j, A i j = -A j i) :
    (∑ i, ∑ j, A i j * U j i) = -(∑ i, ∑ j, A i j * U i j) := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [hA j i, neg_mul]

/-- Contracting a skew array against a test array is unchanged by antisymmetrizing the test. -/
theorem sum_mul_antisymmetrize_eq_of_skew [Field R] [NeZero (2 : R)]
    (A U : n → n → R) (hA : ∀ i j, A i j = -A j i) :
    (∑ i, ∑ j, A i j * ((U i j - U j i) / 2)) = ∑ i, ∑ j, A i j * U i j := by
  calc
    _ = (∑ i, ∑ j, (A i j * U i j - A i j * U j i)) * (2 : R)⁻¹ := by
      simp only [div_eq_mul_inv, ← mul_assoc, mul_sub, Finset.sum_mul]
    _ = _ := by
      simp only [Finset.sum_sub_distrib, sum_mul_transpose_eq_neg_of_skew A U hA,
        sub_neg_eq_add, ← two_mul]
      rw [mul_comm (2 : R), mul_assoc, mul_inv_cancel₀ (NeZero.ne _), mul_one]

/-- A symmetric and a skew-symmetric matrix are orthogonal for the trace pairing. -/
theorem IsSymm.trace_transpose_mul_eq_zero [CommRing R] [NoZeroDivisors R] [CharZero R]
    {A B : Matrix n n R} (hA : A.IsSymm) (hB : Bᵀ = -B) : (Aᵀ * B).trace = 0 := by
  have h : (Aᵀ * B).trace = -(Aᵀ * B).trace := by
    conv_lhs => rw [trace_transpose_mul_comm, hB, Matrix.neg_mul, trace_neg, trace_mul_comm]
    rw [hA.eq]
  rwa [eq_neg_iff_add_eq_zero, add_self_eq_zero] at h

/-- Over an ordered ring the trace pairing of a matrix with itself is nonnegative. -/
theorem trace_transpose_mul_self_nonneg [Ring R] [LinearOrder R] [IsOrderedRing R]
    (A : Matrix m n R) : 0 ≤ (Aᵀ * A).trace := by
  rw [trace_transpose_mul_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)

/-- Over an ordered ring the square of each entry of `A` is at most the trace pairing
`tr (Aᵀ * A)`, the sum of the squares of all entries. -/
theorem mul_self_le_trace_transpose_mul_self [Ring R] [LinearOrder R] [IsOrderedRing R]
    (A : Matrix m n R) (i : m) (j : n) : A i j * A i j ≤ (Aᵀ * A).trace := by
  rw [trace_transpose_mul_eq_sum]
  calc A i j * A i j ≤ ∑ j', A i j' * A i j' :=
        Finset.single_le_sum (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', A i' j' * A i' j' :=
        Finset.single_le_sum (f := fun i' ↦ ∑ j', A i' j' * A i' j')
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i)

/-- Over a strictly ordered ring the trace pairing of a matrix with itself vanishes only at
zero. -/
@[simp]
theorem trace_transpose_mul_self_eq_zero_iff [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {A : Matrix m n R} : (Aᵀ * A).trace = 0 ↔ A = 0 := by
  rw [← vec_dotProduct_vec, dotProduct_self_eq_zero, vec_eq_zero_iff]

/-- Applying the congruence `A ↦ O A Oᵀ` to both arguments, for a matrix `O` with
orthonormal columns, `Oᵀ * O = 1`, preserves the trace pairing. This applies to every
orthogonal matrix, reflections included, through `Matrix.mem_orthogonalGroup_iff'`. -/
theorem trace_transpose_mul_of_transpose_mul_eq_one [Fintype l] [DecidableEq n] [CommSemiring R]
    {O : Matrix l n R} (hO : Oᵀ * O = 1) (A B : Matrix n n R) :
    ((O * A * Oᵀ)ᵀ * (O * B * Oᵀ)).trace = (Aᵀ * B).trace := by
  have h : (O * A * Oᵀ)ᵀ * (O * B * Oᵀ) = O * (Aᵀ * B) * Oᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Oᵀ O, hO, Matrix.one_mul]
  rw [h, trace_mul_cycle, ← Matrix.mul_assoc, hO, Matrix.one_mul]

end Matrix
