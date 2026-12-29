/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Hermitian.Gram
public import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Analysis.Matrix.Eigenvalues.Order
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Ordered eigenvalues of Gram matrices

The decreasing eigenvalues of the row and column Gram matrices of a rectangular matrix are
the squares of its singular values, up to the dimension of the corresponding Gram matrix, and
the products of the `k` largest are related in the same way.
This includes zero eigenvalues when the two Gram matrices have different sizes or the
rectangular matrix is rank deficient. So the decreasing eigenvalues of the larger Gram matrix are
those of the smaller one followed by zeros. Equivalently, the characteristic polynomials of the
Gram matrices are the products of the factors `X - σᵢ²`.
-/

public section

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The eigenvalues of the row Gram matrix are the squared singular values, in decreasing
order, for all indices below the row dimension. -/
theorem eigenvalues₀_mul_conjTranspose_self_eq_sq_singularValues
    (A : Matrix m n 𝕜) (i : Fin (Fintype.card m)) :
    (isHermitian_mul_conjTranspose_self A).eigenvalues₀ i =
      (toEuclideanLin A).singularValues i ^ 2 := by
  rw [LinearMap.sq_singularValues_eq_eigenvalues_self_comp_adjoint _
    finrank_euclideanSpace i.isLt, IsHermitian.eigenvalues₀]
  have h : toEuclideanLin (A * Aᴴ) = toEuclideanLin A ∘ₗ (toEuclideanLin A).adjoint := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]
    exact toLpLin_mul_same 2 A Aᴴ
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr h _ _ _) i

omit [DecidableEq m] in
/-- The eigenvalues of the column Gram matrix are the squared singular values, in decreasing
order, for all indices below the column dimension. -/
theorem eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues
    (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    (isHermitian_conjTranspose_mul_self A).eigenvalues₀ i =
      (toEuclideanLin A).singularValues i ^ 2 := by
  classical
  simpa only [conjTranspose_conjTranspose, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.singularValues_adjoint] using
    eigenvalues₀_mul_conjTranspose_self_eq_sq_singularValues Aᴴ i

/-- The product of the `k` largest eigenvalues of the row Gram matrix `A Aᴴ` is the square of the
product of the `k` largest singular values of `A`. -/
theorem prod_eigenvalues₀_mul_conjTranspose_self_eq_sq_prod_singularValues (A : Matrix m n 𝕜)
    {k : ℕ} (hk : k ≤ Fintype.card m) :
    ∏ i : Fin (Fintype.card m) with i.val < k,
        (isHermitian_mul_conjTranspose_self A).eigenvalues₀ i =
      (∏ i ∈ Finset.range k, (toEuclideanLin A).singularValues i) ^ 2 := by
  simp only [eigenvalues₀_mul_conjTranspose_self_eq_sq_singularValues]
  rw [TauCeti.prod_filter_val_lt_eq_prod_range k fun i ↦ (toEuclideanLin A).singularValues i ^ 2,
    min_eq_left hk, Finset.prod_pow]

omit [DecidableEq m] in
/-- The product of the `k` largest eigenvalues of the column Gram matrix `Aᴴ A` is the square of
the product of the `k` largest singular values of `A`. -/
theorem prod_eigenvalues₀_conjTranspose_mul_self_eq_sq_prod_singularValues (A : Matrix m n 𝕜)
    {k : ℕ} (hk : k ≤ Fintype.card n) :
    ∏ i : Fin (Fintype.card n) with i.val < k,
        (isHermitian_conjTranspose_mul_self A).eigenvalues₀ i =
      (∏ i ∈ Finset.range k, (toEuclideanLin A).singularValues i) ^ 2 := by
  classical
  simpa only [conjTranspose_conjTranspose, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.singularValues_adjoint] using
    prod_eigenvalues₀_mul_conjTranspose_self_eq_sq_prod_singularValues Aᴴ hk

open Polynomial in
/-- The characteristic polynomial of the row Gram matrix `A Aᴴ` is `∏ (X - σᵢ²)` over the
singular values `σᵢ` of `A` with `i < card m`. -/
theorem charpoly_mul_conjTranspose_self (A : Matrix m n 𝕜) :
    (A * Aᴴ).charpoly =
      ∏ i : Fin (Fintype.card m), (X - C (((toEuclideanLin A).singularValues i : 𝕜) ^ 2)) := by
  rw [(isHermitian_mul_conjTranspose_self A).charpoly_eq_prod_eigenvalues₀]
  simp [eigenvalues₀_mul_conjTranspose_self_eq_sq_singularValues]

open Polynomial in
omit [DecidableEq m] in
/-- The characteristic polynomial of the column Gram matrix `Aᴴ A` is `∏ (X - σᵢ²)` over the
singular values `σᵢ` of `A` with `i < card n`. -/
theorem charpoly_conjTranspose_mul_self (A : Matrix m n 𝕜) :
    (Aᴴ * A).charpoly =
      ∏ i : Fin (Fintype.card n), (X - C (((toEuclideanLin A).singularValues i : 𝕜) ^ 2)) := by
  rw [(isHermitian_conjTranspose_mul_self A).charpoly_eq_prod_eigenvalues₀]
  simp [eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues]

/-- **Gram eigenvalues.** The squared singular values of `A` are the decreasing eigenvalues of
`Aᴴ A` (all `card n` of them) and of `A Aᴴ` (all `card m` of them); the eigenvalues past the
number of nonzero singular values are `0`. -/
theorem sq_singularValues_eq_eigenvalues₀ (A : Matrix m n 𝕜) :
    (∀ i : Fin (Fintype.card n), (toEuclideanLin A).singularValues i ^ 2 =
      (isHermitian_conjTranspose_mul_self A).eigenvalues₀ i) ∧
    ∀ i : Fin (Fintype.card m), (toEuclideanLin A).singularValues i ^ 2 =
      (isHermitian_mul_conjTranspose_self A).eigenvalues₀ i :=
  ⟨fun i ↦ (eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues A i).symm,
    fun i ↦ (eigenvalues₀_mul_conjTranspose_self_eq_sq_singularValues A i).symm⟩

/-- **Row and column Gram eigenvalues.** The `i`-th decreasing eigenvalue of the row Gram matrix
`A Aᴴ` is the `i`-th decreasing eigenvalue of the column Gram matrix `Aᴴ A` for `i < card n`, and
zero otherwise: below `card n` both are the squared singular values of `A`, and the singular values
of index at least `card n` vanish. So for `card n ≤ card m` the eigenvalues of `A Aᴴ` are those of
`Aᴴ A` followed by `card m - card n` zeros, and for `card m ≤ card n` they are the first `card m`
eigenvalues of `Aᴴ A`. -/
theorem eigenvalues₀_mul_conjTranspose_self_eq_dite (A : Matrix m n 𝕜)
    (i : Fin (Fintype.card m)) :
    (isHermitian_mul_conjTranspose_self A).eigenvalues₀ i =
      if hi : (i : ℕ) < Fintype.card n then
        (isHermitian_conjTranspose_mul_self A).eigenvalues₀ ⟨i, hi⟩
      else 0 := by
  rw [eigenvalues₀_mul_conjTranspose_self_eq_sq_singularValues]
  split_ifs with hi
  · rw [eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues]
  · rw [LinearMap.singularValues_of_finrank_le _ (by simpa using hi), sq, zero_mul]

/-- **Row and column Gram eigenvalues**, for the ordered eigenvalues of self-adjoint matrices. The
`k`-th decreasing eigenvalue of `A Aᴴ` for an `m × n` matrix `A` is the `k`-th decreasing eigenvalue
of `Aᴴ A` for `k < n`, and zero otherwise. -/
theorem orderedEigenvalues_rowGram_eq_dite {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) (k : Fin m) :
    selfAdjoint.orderedEigenvalues (rowGram A) k =
      if hk : (k : ℕ) < n then selfAdjoint.orderedEigenvalues (hermitianGram A) ⟨k, hk⟩ else 0 := by
  have hG := (selfAdjoint.isHermitian_coe (rowGram A)).eigenvalues₀_congr (coe_rowGram A)
    (isHermitian_mul_conjTranspose_self A)
  have hH := (selfAdjoint.isHermitian_coe (hermitianGram A)).eigenvalues₀_congr
    (coe_hermitianGram A) (isHermitian_conjTranspose_mul_self A)
  rw [selfAdjoint.orderedEigenvalues, Function.comp_apply, hG,
    eigenvalues₀_mul_conjTranspose_self_eq_dite]
  simp only [Fin.val_cast, Fintype.card_fin, selfAdjoint.orderedEigenvalues, Function.comp_apply,
    hH, Fin.cast_mk]

omit [DecidableEq m] in
/-- A lower bound for the scaled squared length of `Xv`, relative to that of `v`,
is a lower bound for every eigenvalue of the scaled Gram matrix. -/
theorem le_eigenvalues₀_smul_transpose_mul_self (X : Matrix m n ℝ) {a c : ℝ}
    (hmin : ∀ v : n → ℝ, c * ∑ j, v j ^ 2 ≤ a * ∑ i, (X *ᵥ v) i ^ 2)
    (k : Fin (Fintype.card n)) :
    c ≤ (X.isHermitian_smul_transpose_mul_self a).eigenvalues₀ k := by
  refine (X.isHermitian_smul_transpose_mul_self a).le_eigenvalues₀_of_forall_le_re (fun v ↦ ?_) k
  rw [star_trivial, dotProduct_smul_transpose_mul_self_mulVec]
  simpa only [RCLike.re_to_real, dotProduct, ← sq] using hmin v

end Matrix
