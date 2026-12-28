/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# The Cholesky equivalence

This file proves uniqueness of positive-diagonal lower-triangular Gram factors. Together with the
Cholesky construction, this packages Cholesky factorization and reconstruction as an equivalence
between positive-definite symmetric matrices and positive-diagonal lower-triangular matrices.

## Main results

* `TauCeti.eq_cholesky_of_mul_transpose_self_eq` identifies any positive-diagonal lower-triangular
  Gram factor with the Cholesky factor.
* `TauCeti.cholesky_eq_reindex_iff`: relabelling the rows and columns of a positive definite
  matrix by a permutation `σ` relabels its Cholesky factor exactly when `σ` keeps the order of
  the indices of every nonzero entry of the factor below the diagonal.
* `TauCeti.cholesky_choleskyReconstruction` is the inverse identity from factors to matrices.
* `TauCeti.choleskyEquiv` is the resulting equivalence.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, Cambridge University Press,
  2013, Section 7.2.
-/

public section

noncomputable section

open scoped Matrix

namespace TauCeti

/-- A positive-diagonal lower-triangular square root of a positive-definite matrix is its
Cholesky factor. -/
theorem eq_cholesky_of_mul_transpose_self_eq {p : ℕ} (A : PosDefMatrix p)
    (L : PosDiagLowerTriangular p)
    (hL : L.val * L.valᵀ = (A.val : Matrix (Fin p) (Fin p) ℝ)) : L = cholesky A := by
  apply Subtype.ext
  exact L.property.1.eq_of_mul_transpose_self_eq (cholesky A).property.1 L.property.2
      (cholesky A).property.2
    (hL.trans (cholesky_mul_transpose A).symm)

/-- **Relabelling a Cholesky factorization.** Let `B` be the positive definite real matrix `A`
with its rows and columns relabelled by a permutation `σ`, so that `B (σ i) (σ j) = A i j`. Then
the Cholesky factor of `B` is the Cholesky factor of `A` relabelled by `σ` exactly when `σ` keeps
the order of the indices of every nonzero entry below the diagonal of the Cholesky factor of
`A`. -/
theorem cholesky_eq_reindex_iff {n : ℕ} {A B : PosDefMatrix n} {σ : Equiv.Perm (Fin n)}
    (hB : (B.val : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.reindex σ σ (A.val : Matrix (Fin n) (Fin n) ℝ)) :
    (cholesky B).val = Matrix.reindex σ σ (cholesky A).val ↔
      ∀ i j, j < i → (cholesky A).val i j ≠ 0 → σ j < σ i := by
  refine ⟨fun h i j hji hij ↦ ?_, fun hσ ↦ ?_⟩
  · -- the entry `(σ i, σ j)` of the lower triangular factor of `B` is nonzero
    refine (σ.injective.ne hji.ne').lt_of_le' (not_lt.1 fun hlt ↦ hij ?_)
    simpa [h] using (cholesky B).property.1 (OrderDual.toDual_lt_toDual.mpr hlt)
  · -- the relabelled factor is lower triangular with positive diagonal, and squares to `B`
    have hlow : (Matrix.reindex σ σ (cholesky A).val).IsLowerTriangular :=
      Matrix.blockTriangular_reindex_iff.2 fun i j hab ↦ by
        simp only [Function.comp_apply, OrderDual.toDual_lt_toDual] at hab
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact (cholesky A).property.1 (OrderDual.toDual_lt_toDual.mpr hlt)
        · exact absurd hab (lt_irrefl _)
        · by_contra hne
          exact (hσ i j hgt hne).asymm hab
    let L : PosDiagLowerTriangular n :=
      ⟨Matrix.reindex σ σ (cholesky A).val, hlow, fun a ↦ (cholesky A).property.2 (σ.symm a)⟩
    refine congrArg Subtype.val (eq_cholesky_of_mul_transpose_self_eq B L ?_).symm
    simp only [L, hB, Matrix.reindex_apply]
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, cholesky_mul_transpose]

/-- Taking the Cholesky factor after reconstructing a matrix from a positive-diagonal
lower-triangular factor returns that factor. -/
@[simp]
theorem cholesky_choleskyReconstruction {p : ℕ} (L : PosDiagLowerTriangular p) :
    cholesky (choleskyReconstruction L) = L :=
  (eq_cholesky_of_mul_transpose_self_eq (choleskyReconstruction L) L
      (choleskyReconstruction_coe L).symm).symm

/-- Cholesky factorization is an equivalence between positive-definite symmetric matrices and
positive-diagonal lower-triangular matrices. -/
noncomputable def choleskyEquiv {p : ℕ} :
    PosDefMatrix p ≃ PosDiagLowerTriangular p where
  toFun := cholesky
  invFun := choleskyReconstruction
  left_inv := choleskyReconstruction_cholesky
  right_inv := cholesky_choleskyReconstruction

/-- The forward map of `choleskyEquiv` is `cholesky`. -/
@[simp]
theorem choleskyEquiv_apply {p : ℕ} (A : PosDefMatrix p) :
    choleskyEquiv A = cholesky A :=
  (rfl)

/-- The inverse map of `choleskyEquiv` is `choleskyReconstruction`. -/
@[simp]
theorem choleskyEquiv_symm_apply {p : ℕ} (L : PosDiagLowerTriangular p) :
    choleskyEquiv.symm L = choleskyReconstruction L :=
  (rfl)

end TauCeti
