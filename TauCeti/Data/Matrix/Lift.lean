/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basis

/-!
# Algebra maps out of matrix algebras

An algebra map out of the matrix algebra `Mₙ(A)` is determined by two pieces of data: the images
`E a b` of the matrix units, which form a complete system of matrix units
(`E a b * E c d = δ_bc E a d` and `∑ₐ E a a = 1`), and an algebra map `φ` out of `A`, the image of
the scalar matrices, whose values commute with every `E a b`. Conversely, every such pair defines
the algebra map `M ↦ ∑_{a, b} φ (M a b) * E a b`. This is the universal property of
`Mₙ(A) ≅ A ⊗ Mₙ(R)`, stated without tensor products. It provides algebra maps out of a matrix
algebra, for instance inverses of maps onto one, from matrix units found in the target.

## Main definitions

* `Matrix.liftOfMatrixUnits`: the algebra map `Mₙ(A) →ₐ[R] B`, `M ↦ ∑_{a, b} φ (M a b) * E a b`.

## Main results

* `Matrix.liftOfMatrixUnits_single`, `Matrix.liftOfMatrixUnits_diagonal` and
  `Matrix.liftOfMatrixUnits_scalar`: the lift sends a matrix unit to `E a b`, a diagonal matrix
  to `∑ₐ φ (x a) * E a a` and a scalar matrix to its value under `φ`.
* `Matrix.algHom_ext`: algebra maps out of `Mₙ(A)` agreeing on the scalar matrices and on the
  matrix units are equal.
-/

public section

namespace Matrix

variable {n R A B : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- A matrix is the sum over its entries of the scalar matrix of each entry times the
corresponding matrix unit. -/
theorem eq_sum_sum_scalar_mul_single (M : Matrix n n A) :
    M = ∑ a, ∑ b, scalar n (M a b) * single a b 1 := by
  conv_lhs => rw [matrix_eq_sum_single M]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ext i j
  simp [scalar_apply, single_apply, diagonal_mul]

/-- Algebra maps out of a matrix algebra are determined by the scalar matrices and the matrix
units. -/
theorem algHom_ext {f g : Matrix n n A →ₐ[R] B} (hs : ∀ x, f (scalar n x) = g (scalar n x))
    (hE : ∀ a b, f (single a b 1) = g (single a b 1)) : f = g := by
  ext M
  rw [eq_sum_sum_scalar_mul_single M]
  simp only [map_sum, map_mul, hs, hE]

/-- The algebra map out of the matrix algebra `Mₙ(A)` determined by an algebra map `φ` on the
scalar matrices and a complete system of matrix units `E` commuting with the image of `φ`:
`M ↦ ∑_{a, b} φ (M a b) * E a b`. -/
def liftOfMatrixUnits (φ : A →ₐ[R] B) (E : n → n → B)
    (hE : ∀ a b c d, E a b * E c d = if b = c then E a d else 0) (hsum : ∑ a, E a a = 1)
    (hφ : ∀ x a b, Commute (φ x) (E a b)) : Matrix n n A →ₐ[R] B where
  toFun M := ∑ a, ∑ b, φ (M a b) * E a b
  map_one' := by
    simp only [Matrix.one_apply, apply_ite φ, map_one, map_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hsum]
  map_mul' M N := by
    have key : ∀ a b c d, φ (M a b) * E a b * (φ (N c d) * E c d) =
        if b = c then φ (M a b) * φ (N c d) * E a d else 0 := by
      intro a b c d
      rw [mul_assoc, ← mul_assoc (E a b), ← (hφ (N c d) a b).eq, mul_assoc, hE]
      split_ifs <;> simp [mul_assoc]
    simp only [Finset.sum_mul, Finset.mul_sum, key, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Matrix.mul_apply, map_sum, map_mul]
    calc ∑ a, ∑ b, ∑ c, φ (M a c) * φ (N c b) * E a b
        = ∑ a, ∑ c, ∑ b, φ (M a c) * φ (N c b) * E a b :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, φ (M a c) * φ (N c b) * E a b := Finset.sum_comm
      _ = ∑ c, ∑ b, ∑ a, φ (M a c) * φ (N c b) * E a b :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  map_zero' := by simp
  map_add' M N := by simp [add_mul, Finset.sum_add_distrib]
  commutes' r := by
    simp only [algebraMap_matrix_apply, apply_ite φ, AlgHom.commutes, map_zero, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, hsum, mul_one]

variable (φ : A →ₐ[R] B) (E : n → n → B)
  (hE : ∀ a b c d, E a b * E c d = if b = c then E a d else 0) (hsum : ∑ a, E a a = 1)
  (hφ : ∀ x a b, Commute (φ x) (E a b))

theorem liftOfMatrixUnits_apply (M : Matrix n n A) :
    liftOfMatrixUnits φ E hE hsum hφ M = ∑ a, ∑ b, φ (M a b) * E a b :=
  (rfl)

/-- The lift sends a single-entry matrix to the image of its entry times the matrix unit. -/
@[simp]
theorem liftOfMatrixUnits_single (a b : n) (x : A) :
    liftOfMatrixUnits φ E hE hsum hφ (single a b x) = φ x * E a b := by
  simp [liftOfMatrixUnits_apply, single_apply, ite_and, apply_ite φ, ite_mul]

/-- The lift sends a diagonal matrix to the sum of the images of its entries times the diagonal
matrix units. -/
@[simp]
theorem liftOfMatrixUnits_diagonal (x : n → A) :
    liftOfMatrixUnits φ E hE hsum hφ (diagonal x) = ∑ a, φ (x a) * E a a := by
  simp only [liftOfMatrixUnits_apply, diagonal_apply, apply_ite φ, map_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The lift sends a scalar matrix to the image of the scalar. -/
theorem liftOfMatrixUnits_scalar (x : A) :
    liftOfMatrixUnits φ E hE hsum hφ (scalar n x) = φ x := by
  simp only [liftOfMatrixUnits_apply, scalar_apply, diagonal_apply, apply_ite φ, map_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, hsum,
    mul_one]

/-- An algebra map out of a matrix algebra is the lift of its values on scalar matrices and on
matrix units. -/
theorem eq_liftOfMatrixUnits (f : Matrix n n A →ₐ[R] B) (hφf : ∀ x, f (scalar n x) = φ x)
    (hEf : ∀ a b, f (single a b 1) = E a b) : f = liftOfMatrixUnits φ E hE hsum hφ :=
  algHom_ext (fun x ↦ by rw [hφf, liftOfMatrixUnits_scalar])
    (fun a b ↦ by rw [hEf, liftOfMatrixUnits_single, map_one, one_mul])

end Matrix
