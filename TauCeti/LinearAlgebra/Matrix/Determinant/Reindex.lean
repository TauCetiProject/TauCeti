/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import TauCeti.Data.Fin.Sum

/-!
# Squaring a matrix along a bijection of its index types

A matrix `A` with rows `m` and columns `n` has no determinant of its own, but a bijection
`e : n ≃ m` makes it square: `A.submatrix id e.symm` has rows and columns `m`. This is how the
determinant of a bipartite adjacency matrix, such as a Kasteleyn matrix with rows the white and
columns the black faces of a region, is taken. Changing the bijection permutes the columns, so the
determinant only changes sign, and the inverse, read back as a matrix with rows `n` and columns
`m`, does not change at all.

Reindexing a square matrix `M` along one equivalence `e` on both sides is an algebra isomorphism,
so it keeps the determinants of `1 - M`, `1 - M ^ k` and `1 + M`.

Two `2 N × N` matrices `U` and `V` give the square matrix with interleaved columns
`U₀, V₀, U₁, V₁, …`, squared along `TauCeti.finSumFinInterleaveEquiv N`; its determinant is a signed
sum over the permutations of the rows.

## Main statements

* `Matrix.det_submatrix_id_symm_eq_sum`: the Leibniz expansion of the determinant as a signed sum
  over the bijections of the row index onto the column index.
* `Matrix.det_submatrix_id_symm_eq_sign_mul_det`: the determinants for two bijections `e`, `e'`
  differ by the sign of the permutation `e ∘ e'⁻¹` of `m`.
* `Matrix.inv_submatrix_id_symm_submatrix`: the matrix `(A.submatrix id e.symm)⁻¹.submatrix e id`,
  with rows `n` and columns `m`, does not depend on `e`.
* `Matrix.det_one_sub_reindex`, `Matrix.det_one_sub_reindex_pow`, `Matrix.det_one_add_reindex`:
  reindexing keeps `det (1 - M)`, `det (1 - M ^ k)` and `det (1 + M)`.
* `Matrix.det_fromCols_submatrix_finSumFinInterleaveEquiv`: the determinant of interleaved columns.
-/

public section

namespace Matrix

variable {m n R : Type*} [Fintype m] [DecidableEq m] [CommRing R]

/-- **The Leibniz expansion along bijections.** The determinant of a matrix squared along a
bijection `e` of its column index onto its row index is the sum, over the bijections `ρ` of the
row index onto the column index, of `∏ᵢ A i (ρ i)` times the sign of the permutation `e ∘ ρ` of the
rows. -/
theorem det_submatrix_id_symm_eq_sum [Fintype n] [DecidableEq n] (A : Matrix m n R) (e : n ≃ m) :
    (A.submatrix id e.symm).det =
      ∑ ρ : m ≃ n, (Equiv.Perm.sign (ρ.trans e) : R) * ∏ i, A i (ρ i) := by
  rw [← det_transpose, det_apply']
  refine Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl m) e.symm) _ _ fun τ => ?_
  simp [Equiv.trans_assoc]

/-- The determinants of a matrix squared along two bijections `e`, `e'` of its column index onto
its row index differ by the sign of the permutation `e ∘ e'⁻¹` of the rows. -/
theorem det_submatrix_id_symm_eq_sign_mul_det (A : Matrix m n R) (e e' : n ≃ m) :
    (A.submatrix id e'.symm).det =
      Equiv.Perm.sign (e'.symm.trans e) * (A.submatrix id e.symm).det := by
  rw [← det_permute']
  congr 1
  ext i j
  simp

/-- The inverse of a matrix squared along a bijection `e` of its column index `n` onto its row
index `m`, read as a matrix with rows `n` and columns `m`, does not depend on `e`. -/
theorem inv_submatrix_id_symm_submatrix (A : Matrix m n R) (e e' : n ≃ m) :
    (A.submatrix id e'.symm)⁻¹.submatrix e' id = (A.submatrix id e.symm)⁻¹.submatrix e id := by
  have h : (A.submatrix id e'.symm)⁻¹ =
      (A.submatrix id e.symm)⁻¹.submatrix (e'.symm.trans e) id := by
    rw [← Equiv.coe_refl, ← inv_submatrix_equiv]
    congr 1
    ext i j
    simp
  rw [h]
  ext j i
  simp

/-- Reindexing a square matrix `M` along one equivalence keeps `det (1 - M)`. -/
theorem det_one_sub_reindex [Fintype n] [DecidableEq n] (e : m ≃ n) (M : Matrix m m R) :
    (1 - reindex e e M).det = (1 - M).det := by
  rw [← det_reindexAlgEquiv R R e, map_sub, map_one, coe_reindexAlgEquiv]

/-- Reindexing a square matrix `M` along one equivalence keeps `det (1 - M ^ k)`. -/
theorem det_one_sub_reindex_pow [Fintype n] [DecidableEq n] (e : m ≃ n) (M : Matrix m m R)
    (k : ℕ) : (1 - reindex e e M ^ k).det = (1 - M ^ k).det := by
  rw [← det_reindexAlgEquiv R R e, map_sub, map_one, map_pow, coe_reindexAlgEquiv]

/-- Reindexing a square matrix `M` along one equivalence keeps `det (1 + M)`. -/
theorem det_one_add_reindex [Fintype n] [DecidableEq n] (e : m ≃ n) (M : Matrix m m R) :
    (1 + reindex e e M).det = (1 + M).det := by
  rw [← det_reindexAlgEquiv R R e, map_add, map_one, coe_reindexAlgEquiv]

/-- **The determinant of interleaved columns.** For `2 N × N` matrices `U` and `V`, the determinant
of the `2 N × 2 N` matrix with columns `U₀, V₀, U₁, V₁, …, U_{N-1}, V_{N-1}` is the signed sum over
permutations of the products `∏ j, U (σ (2 j)) j * V (σ (2 j + 1)) j`. -/
theorem det_fromCols_submatrix_finSumFinInterleaveEquiv {N : ℕ}
    (U V : Matrix (Fin (2 * N)) (Fin N) R) :
    ((fromCols U V).submatrix id (TauCeti.finSumFinInterleaveEquiv N).symm).det =
      ∑ σ : Equiv.Perm (Fin (2 * N)), ((σ.sign : ℤ) : R) *
        ∏ j, U (σ (TauCeti.finSumFinInterleaveEquiv N (.inl j))) j *
          V (σ (TauCeti.finSumFinInterleaveEquiv N (.inr j))) j := by
  rw [det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← (TauCeti.finSumFinInterleaveEquiv N).prod_comp, Fintype.prod_sum_type,
    Finset.prod_mul_distrib]
  simp only [submatrix_apply, id_eq, Equiv.symm_apply_apply, fromCols_apply_inl, fromCols_apply_inr]

end Matrix
