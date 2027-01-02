/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Block
public import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.FieldTheory.Minpoly.Field
import TauCeti.Data.Matrix.Block

/-!
# Polynomials at block triangular matrices

A polynomial evaluated at a block upper triangular matrix `fromBlocks A B 0 D` is again block
upper triangular, with its values at `A` and `D` as diagonal blocks
(`Matrix.exists_aeval_fromBlocks_zero₂₁`). At a block diagonal matrix, with two blocks or with
any finite family of blocks, it is block diagonal with its values at the blocks on the diagonal
(`Matrix.aeval_fromBlocks_zero₁₂_zero₂₁`, `Matrix.aeval_blockDiagonal'`). Hence the minimal
polynomial of a diagonal block divides that of the whole matrix
(`Matrix.minpoly_dvd_minpoly_fromBlocks_zero₂₁_left`,
`Matrix.minpoly_dvd_minpoly_fromBlocks_zero₂₁_right`, `Matrix.minpoly_dvd_minpoly_blockDiagonal'`).
For a block upper triangular matrix with two diagonal blocks, the minimal polynomial
divides the product of those of the diagonal blocks (`Matrix.minpoly_fromBlocks_zero₂₁_dvd_mul`).
This lets functions of a matrix that are defined through polynomials, such as the primary matrix
function, be computed block by block.
-/

public section

open Polynomial

namespace Matrix

variable {R α : Type*} [CommSemiring R] [Semiring α] [Algebra R α]

/-- A polynomial at a block upper triangular matrix is block upper triangular, with the values of
the polynomial at the diagonal blocks on its diagonal. -/
theorem exists_aeval_fromBlocks_zero₂₁ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m m α) (B : Matrix m n α) (D : Matrix n n α) (p : R[X]) :
    ∃ Y, aeval (fromBlocks A B 0 D) p = fromBlocks (aeval A p) Y 0 (aeval D p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨Y, hY⟩ := hp
    obtain ⟨Y', hY'⟩ := hq
    exact ⟨Y + Y', by rw [map_add, map_add, map_add, hY, hY', fromBlocks_add, add_zero]⟩
  | monomial k c =>
    refine ⟨c • ∑ i ∈ Finset.range k, A ^ i * B * D ^ (k - 1 - i), ?_⟩
    simp only [aeval_monomial, ← Algebra.smul_def, fromBlocks_zero₂₁_pow, fromBlocks_smul,
      smul_zero]

/-- A polynomial at a block diagonal matrix with two blocks is block diagonal, with the values of
the polynomial at the blocks on its diagonal. -/
@[simp]
theorem aeval_fromBlocks_zero₁₂_zero₂₁ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m m α) (D : Matrix n n α) (p : R[X]) :
    aeval (fromBlocks A 0 0 D) p = fromBlocks (aeval A p) 0 0 (aeval D p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, fromBlocks_add, add_zero, add_zero]
  | monomial k c =>
    simp only [aeval_monomial, ← Algebra.smul_def, fromBlocks_diagonal_pow, fromBlocks_smul,
      smul_zero]

/-- A polynomial at a block diagonal matrix is block diagonal, with the values of the polynomial
at the blocks on its diagonal. -/
@[simp]
theorem aeval_blockDiagonal' {o : Type*} {m : o → Type*} [Fintype o] [DecidableEq o]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (M : ∀ i, Matrix (m i) (m i) α) (p : R[X]) :
    aeval (blockDiagonal' M) p = blockDiagonal' fun i ↦ aeval (M i) p := by
  simpa only [blockDiagonal'AlgHom_apply, aeval_pi_apply] using
    aeval_algHom_apply (blockDiagonal'AlgHom m R α) M p

section minpoly

variable {K β : Type*} [Field K] [Ring β] [Algebra K β]

/-- The minimal polynomial of the upper left diagonal block of a block upper triangular matrix
divides that of the whole matrix. -/
theorem minpoly_dvd_minpoly_fromBlocks_zero₂₁_left {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m β) (B : Matrix m n β) (D : Matrix n n β) :
    minpoly K A ∣ minpoly K (fromBlocks A B 0 D) := by
  obtain ⟨Y, hY⟩ := exists_aeval_fromBlocks_zero₂₁ A B D (minpoly K (fromBlocks A B 0 D))
  rw [minpoly.aeval, ← fromBlocks_zero, fromBlocks_inj] at hY
  obtain ⟨hA, -, -, -⟩ := hY
  exact minpoly.dvd K _ hA.symm

/-- The minimal polynomial of the lower right diagonal block of a block upper triangular matrix
divides that of the whole matrix. -/
theorem minpoly_dvd_minpoly_fromBlocks_zero₂₁_right {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m β) (B : Matrix m n β) (D : Matrix n n β) :
    minpoly K D ∣ minpoly K (fromBlocks A B 0 D) := by
  obtain ⟨Y, hY⟩ := exists_aeval_fromBlocks_zero₂₁ A B D (minpoly K (fromBlocks A B 0 D))
  rw [minpoly.aeval, ← fromBlocks_zero, fromBlocks_inj] at hY
  obtain ⟨-, -, -, hD⟩ := hY
  exact minpoly.dvd K _ hD.symm

/-- The product of the minimal polynomials of the two diagonal blocks annihilates a
block upper triangular matrix, regardless of the upper right block. -/
theorem minpoly_fromBlocks_zero₂₁_dvd_mul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m β) (B : Matrix m n β) (D : Matrix n n β) :
    minpoly K (fromBlocks A B 0 D) ∣ minpoly K A * minpoly K D := by
  obtain ⟨Y, hY⟩ := exists_aeval_fromBlocks_zero₂₁ A B D (minpoly K A)
  obtain ⟨Z, hZ⟩ := exists_aeval_fromBlocks_zero₂₁ A B D (minpoly K D)
  apply minpoly.dvd
  rw [map_mul, hY, hZ]
  simp only [minpoly.aeval, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    fromBlocks_zero]

/-- The minimal polynomial of each block of a block diagonal matrix divides that of the whole
matrix. -/
theorem minpoly_dvd_minpoly_blockDiagonal' {o : Type*} {m : o → Type*} [Fintype o]
    [DecidableEq o] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (M : ∀ i, Matrix (m i) (m i) β)
    (i : o) : minpoly K (M i) ∣ minpoly K (blockDiagonal' M) := by
  have h := aeval_blockDiagonal' M (minpoly K (blockDiagonal' M))
  rw [minpoly.aeval, ← blockDiagonal'_zero] at h
  exact minpoly.dvd K _ (congrFun (blockDiagonal'_injective h) i).symm

end minpoly

end Matrix
