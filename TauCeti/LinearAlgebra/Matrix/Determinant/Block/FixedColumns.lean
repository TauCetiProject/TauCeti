/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# Determinants of block matrices with fixed columns or rows

Let `Z : Matrix L N R` be a block of fixed columns and `e : L ≃ a ⊕ N` an ordering of the columns
of the square matrix `(X | Z)`, with variable columns `X : Matrix L a R`. If a square matrix `U`
reordered by `e` has a first row block annihilating `Z`, then `U * (X | Z)` is block triangular, and
`det U * det (X | Z)` is the product of the two diagonal block determinants; when `U * V = 1`,
`det (X | Z)` is `det V` times that product. Over a field, choosing
`U` as the inverse of one nonsingular completion `(X₀ | Z)` shows that `X ↦ det (X | Z)` is a
constant multiple of a single determinant `det (Y * X)`. Transposing gives the same for a matrix `X`
stacked over fixed rows.

## Main results

* `Matrix.det_mul_det_fromCols_submatrix`: if the first row block of `U.submatrix e.symm id`
  annihilates `Z`, then `det U * det (X | Z)` is the product of the diagonal block determinants.
* `Matrix.det_fromCols_submatrix_eq_of_mul_eq_one`: the same with `U * V = 1`, solved for
  `det (X | Z)`.
* `Matrix.exists_det_fromCols_submatrix_eq_mul_det`: over a field there are `γ` and `Y` with
  `det (X | Z) = γ * det (Y * X)` for every `X`.
* `Matrix.exists_det_fromRows_submatrix_eq_mul_det`: the version for a matrix stacked over fixed
  rows, with columns selected by any map.

## References

Adapted from `New.det_mul_det_fromCols` and `New.exists_det_fromCols_eq_mul_det` in
`src/New/OneLift/ComparisonOperator/DeterminantProducts.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from <https://github.com/lsernau/grh-lean>. There the field version clears the
columns of `Z` with a unimodular matrix; here it inverts one nonsingular completion of `Z`, and
the factorisation is stated without the transpose.

`Matrix.exists_det_fromRows_submatrix_eq_mul_det` is adapted from
`New.Rows.exists_eval_stackedDet_eq` in `src/New/Determinant/Exchange/ExplicitMatching.lean` of the
same repository at the same commit. There the rows are the values of a matrix of variables and the
columns are ordered by a bijection.
-/

public section

namespace Matrix

variable {L a N : Type*} [Fintype L] [DecidableEq L] [Fintype a] [DecidableEq a]

/-- If the first row block of `U`, with rows reordered by `e`, annihilates `Z`, then `U * (X | Z)`
is block lower triangular after reordering, so `det U * det (X | Z)` is the product of the
determinants of its two diagonal blocks. -/
theorem det_mul_det_fromCols_submatrix {R : Type*} [CommRing R] [Fintype N] [DecidableEq N]
    (e : L ≃ a ⊕ N) (U : Matrix L L R) (X : Matrix L a R) (Z : Matrix L N R)
    (h : (U.submatrix e.symm id).toRows₁ * Z = 0) :
    U.det * ((fromCols X Z).submatrix id e).det =
      ((U.submatrix e.symm id).toRows₁ * X).det * ((U.submatrix e.symm id).toRows₂ * Z).det := by
  let Q := U.submatrix e.symm id
  have h_blocks : U * (fromCols X Z).submatrix id e =
      (fromBlocks (Q.toRows₁ * X) 0 (Q.toRows₂ * X) (Q.toRows₂ * Z)).submatrix e e := by
    rw [← h, ← fromRows_mul_fromCols, fromRows_toRows, ← submatrix_mul_equiv Q _ e (.refl L) e]
    simp [Q]
  rw [← det_mul, h_blocks, det_submatrix_equiv_self, det_fromBlocks_zero₁₂]

/-- If `U * V = 1` and the first row block of `U`, with rows reordered by `e`, annihilates `Z`, then
`det (X | Z)` is `det V` times the product of the determinants of the two diagonal blocks of
`U * (X | Z)`. -/
theorem det_fromCols_submatrix_eq_of_mul_eq_one {R : Type*} [CommRing R] [Fintype N]
    [DecidableEq N] (e : L ≃ a ⊕ N) {U V : Matrix L L R} (hUV : U * V = 1) (X : Matrix L a R)
    (Z : Matrix L N R) (h : (U.submatrix e.symm id).toRows₁ * Z = 0) :
    ((fromCols X Z).submatrix id e).det =
      V.det * ((U.submatrix e.symm id).toRows₁ * X).det *
        ((U.submatrix e.symm id).toRows₂ * Z).det := by
  have h_unit : V.det * U.det = 1 := by rw [← det_mul, mul_eq_one_comm.mp hUV, det_one]
  linear_combination V.det * det_mul_det_fromCols_submatrix e U X Z h -
    ((fromCols X Z).submatrix id e).det * h_unit

/-- Over a field, the determinant of `(X | Z)` with fixed columns `Z`, columns ordered by `e`, is
`γ * det (Y * X)` for one scalar `γ` and one matrix `Y` independent of `X`. -/
theorem exists_det_fromCols_submatrix_eq_mul_det {K : Type*} [Field K] (e : L ≃ a ⊕ N)
    (Z : Matrix L N K) :
    ∃ (γ : K) (Y : Matrix a L K), ∀ X : Matrix L a K,
      ((fromCols X Z).submatrix id e).det = γ * (Y * X).det := by
  classical
  have : Fintype N :=
    .ofInjective (e.symm ∘ Sum.inr) (e.symm.injective.comp Sum.inr_injective)
  by_cases h_zero : ∀ X : Matrix L a K, ((fromCols X Z).submatrix id e).det = 0
  · exact ⟨0, 0, fun X ↦ by rw [h_zero X, zero_mul]⟩
  obtain ⟨X₀, hX₀⟩ := not_forall.mp h_zero
  let M₀ := (fromCols X₀ Z).submatrix id e
  -- The rows of `M₀⁻¹`, reordered by `e`, are dual to the columns of `(X₀ | Z)`.
  let Q := M₀⁻¹.submatrix e.symm id
  have hQ : Q * fromCols X₀ Z = 1 := calc
    Q * fromCols X₀ Z = (M₀⁻¹ * M₀).submatrix e.symm e.symm := by
      rw [← submatrix_mul_equiv _ _ _ (.refl L)]
      simp [Q, M₀]
    _ = 1 := by rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX₀), submatrix_one_equiv]
  have hQ₁ : Q.toRows₁ * Z = 0 := by
    rw [← toRows₁_fromRows (Q.toRows₁ * Z) (Q.toRows₂ * Z), ← fromRows_mul, fromRows_toRows]
    ext i j
    simpa using congrFun (congrFun hQ (.inl i)) (.inr j)
  refine ⟨M₀.det * (Q.toRows₂ * Z).det, Q.toRows₁, fun X ↦ ?_⟩
  rw [det_fromCols_submatrix_eq_of_mul_eq_one e
    (nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX₀)) X Z hQ₁]
  ring

omit [DecidableEq L] in
/-- Over a field, the determinant of `X` stacked over fixed rows `Z`, columns selected by `e`, is
`γ * det (X * Y)` for one scalar `γ` and one matrix `Y` independent of `X`. -/
theorem exists_det_fromRows_submatrix_eq_mul_det {K : Type*} [Field K] [Fintype N]
    [DecidableEq N] (e : a ⊕ N → L) (Z : Matrix N L K) :
    ∃ (γ : K) (Y : Matrix L a K), ∀ X : Matrix a L K,
      ((fromRows X Z).submatrix id e).det = γ * (X * Y).det := by
  classical
  obtain ⟨γ, Y, hY⟩ := exists_det_fromCols_submatrix_eq_mul_det (.refl _) (Z.submatrix id e)ᵀ
  refine ⟨γ, (1 : Matrix L L K).submatrix id e * Yᵀ, fun X ↦ ?_⟩
  have h_cols : X * (1 : Matrix L L K).submatrix id e = X.submatrix id e :=
    Matrix.mul_submatrix_one (.refl L) e X
  have h_stack : ((fromRows X Z).submatrix id e)ᵀ =
      (fromCols (X.submatrix id e)ᵀ (Z.submatrix id e)ᵀ).submatrix id (Equiv.refl _) := by
    ext i (k | k) <;> simp
  rw [← det_transpose, h_stack, hY, ← det_transpose, transpose_mul, transpose_transpose,
    ← Matrix.mul_assoc, h_cols]

end Matrix
