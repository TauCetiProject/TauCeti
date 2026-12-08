/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.BlockTriangular
import TauCeti.LinearAlgebra.Matrix.Determinant.Block.FixedColumns

/-!
# Determinants with fixed columns over `ℝ` or `ℂ`: factorisation with norm bounds

Over `𝕜 = ℝ` or `ℂ`, the determinant of the square matrix `(X | Z)` with fixed columns
`Z : Matrix L c 𝕜`, columns ordered by `e : L ≃ a ⊕ c`, is `d * det (A * X)` for a matrix `A`
with orthonormal rows and a scalar `d` with `‖d‖ ^ 2` at most the product of the squared column
norms of `Z` (Hadamard's inequality). When the variable columns are supported on a block `N` of the
rows, `(0; X)`, the restricted matrix `A` has Gram determinant of real part at most `1`.

## Main results

* `Matrix.re_det_conjTranspose_mul_self_le_prod`: Hadamard's inequality for `Zᴴ * Z`.
* `Matrix.exists_det_fromCols_submatrix_eq_mul_det_and_norm_sq_le`: the factorisation
  `det (X | Z) = d * det (A * X)` with `A * Aᴴ = 1` and `‖d‖ ^ 2 ≤ ∏ j, ∑ i, ‖Z i j‖ ^ 2`.
* `Matrix.exists_det_fromCols_fromRows_zero_submatrix_eq_mul_det_and_norm_sq_le`: the same for
  variable columns `(0; X)`, with `re (det (A * Aᴴ)) ≤ 1`.

## References

Adapted from `exists_det_mul_fromRows` and its private helpers in
`src/New/OneLift/ComparisonOperator/LineCoordinates.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from <https://github.com/lsernau/grh-lean>. Here the statement is generalised from
`ℂ` to `[RCLike 𝕜]`, the factorisation for general variable columns `X` (with `A * Aᴴ = 1`) is
separated from the restriction to `(0; X)`, and Hadamard's inequality is taken from
`Matrix.PosSemidef.re_det_le_prod_re_diag`.
-/

public section

open Finset
open scoped ComplexOrder

namespace Matrix

variable {𝕜 L a c : Type*} [RCLike 𝕜] [Fintype L] [DecidableEq L] [Fintype a] [DecidableEq a]
  [Fintype c]

omit [DecidableEq L] [Fintype a] [DecidableEq a] in
/-- **Hadamard's inequality** for `Zᴴ * Z`: the real part of its determinant is at most the
product over the columns of `Z` of their squared norms. -/
theorem re_det_conjTranspose_mul_self_le_prod [DecidableEq c] (Z : Matrix L c 𝕜) :
    RCLike.re (Zᴴ * Z).det ≤ ∏ j, ∑ i, ‖Z i j‖ ^ 2 := by
  refine (posSemidef_conjTranspose_mul_self Z).re_det_le_prod_re_diag.trans_eq ?_
  simp [Matrix.mul_apply, RCLike.conj_mul]

/-- Over `ℝ` or `ℂ`, the determinant of `(X | Z)` with fixed columns `Z`, columns ordered by `e`, is
`d * det (A * X)` for all `X`, where `A` has orthonormal rows and `‖d‖ ^ 2` is at most the product
of the squared column norms of `Z`. -/
theorem exists_det_fromCols_submatrix_eq_mul_det_and_norm_sq_le (e : L ≃ a ⊕ c)
    (Z : Matrix L c 𝕜) :
    ∃ (d : 𝕜) (A : Matrix a L 𝕜), A * Aᴴ = 1 ∧
      (∀ X : Matrix L a 𝕜, ((fromCols X Z).submatrix id e).det = d * (A * X).det) ∧
      ‖d‖ ^ 2 ≤ ∏ j, ∑ i, ‖Z i j‖ ^ 2 := by
  classical
  have h_bound_nonneg : 0 ≤ ∏ j, ∑ i, ‖Z i j‖ ^ 2 := by positivity
  by_cases h_zero : ∀ X : Matrix L a 𝕜, ((fromCols X Z).submatrix id e).det = 0
  · -- The rows of the identity at the positions `e.symm (.inl _)` are orthonormal.
    refine ⟨0, (1 : Matrix L L 𝕜).submatrix (e.symm ∘ Sum.inl) id, ?_, fun X ↦ ?_, ?_⟩
    · rw [conjTranspose_submatrix, conjTranspose_one,
        ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul,
        submatrix_one _ (e.symm.injective.comp Sum.inl_injective)]
    · rw [h_zero X, zero_mul]
    · simpa using h_bound_nonneg
  obtain ⟨X₀, hX₀⟩ := not_forall.mp h_zero
  let M₀ := (fromCols X₀ Z).submatrix id e
  -- Gram–Schmidt on the columns of `M₀`, treating the fixed columns `Z` first, gives a unitary
  -- `U` whose columns at `e.symm (.inl _)` are orthogonal to the columns of `Z`.
  let wt : L → ℕ := fun l ↦ Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) (e l)
  obtain ⟨B, hB, hU⟩ := exists_blockTriangular_conjTranspose_mul_self_eq_one_of_injective wt
    (X := M₀) (mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det M₀).mpr (isUnit_iff_ne_zero.mpr hX₀)))
  let U := M₀ * B.val
  have hUM : Uᴴ * M₀ = B⁻¹.val := by
    simpa only [U, Matrix.mul_assoc, Units.mul_inv, one_mul, mul_one] using
      congrArg (· * B⁻¹.val) hU
  have hB_inv : B⁻¹.val.BlockTriangular wt := by
    simpa [coe_units_inv] using blockTriangular_inv_of_blockTriangular hB
  let Q := Uᴴ.submatrix e.symm id
  have hQ₁ : Q.toRows₁ * Z = 0 := by
    ext i j
    have h_entry := hB_inv (i := e.symm (.inl i)) (j := e.symm (.inr j)) (by simp [wt])
    rw [← hUM] at h_entry
    simpa [Q, M₀, Matrix.mul_apply] using h_entry
  -- `hU` is the same statement with `U` unfolded.
  have hUU : Uᴴ * U = 1 := hU
  have hQQ : Q * Qᴴ = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_conjTranspose,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, hUU, submatrix_one_equiv]
  have hQ_unit : Qᴴ * Q = 1 := (mul_eq_one_comm_of_equiv e.symm).mp hQQ
  have h_normU : ‖U.det‖ ^ 2 = 1 := by
    have h := congrArg det (mul_eq_one_comm.mp hU)
    rw [det_mul, det_conjTranspose, det_one, RCLike.star_def, RCLike.mul_conj] at h
    exact_mod_cast h
  refine ⟨U.det * (Q.toRows₂ * Z).det, Q.toRows₁, ?_, fun X ↦ ?_, ?_⟩
  · ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hQQ (.inl i)) (.inl j)
  · have h_det : Uᴴ.det * ((fromCols X Z).submatrix id e).det =
        (Q.toRows₁ * X).det * (Q.toRows₂ * Z).det :=
      det_mul_det_fromCols_submatrix e Uᴴ X Z hQ₁
    have h_unit : U.det * Uᴴ.det = 1 := by
      rw [← det_mul, mul_eq_one_comm.mp hU, det_one]
    linear_combination U.det * h_det - ((fromCols X Z).submatrix id e).det * h_unit
  · -- `Q * Z = (0; Q₂ * Z)` and `Q` is unitary, so `(Q₂ * Z)ᴴ * (Q₂ * Z) = Zᴴ * Z`.
    have h_gram : (Q.toRows₂ * Z)ᴴ * (Q.toRows₂ * Z) = Zᴴ * Z := calc
      _ = (Q * Z)ᴴ * (Q * Z) := by
        rw [← fromRows_toRows Q, fromRows_mul, hQ₁,
          conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
        simp
      _ = Zᴴ * Z := by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, hQ_unit, Matrix.one_mul]
    have h_sq (M : Matrix c c 𝕜) : RCLike.re (Mᴴ * M).det = ‖M.det‖ ^ 2 := by
      rw [det_mul, det_conjTranspose, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
        RCLike.ofReal_re]
    calc ‖U.det * (Q.toRows₂ * Z).det‖ ^ 2 = ‖(Q.toRows₂ * Z).det‖ ^ 2 := by
          rw [norm_mul, mul_pow, h_normU, one_mul]
      _ = RCLike.re (Zᴴ * Z).det := by rw [← h_gram, h_sq]
      _ ≤ _ := re_det_conjTranspose_mul_self_le_prod Z

/-- Over `ℝ` or `ℂ`, the determinant of `((0; X) | Z)`, with variable columns `X` supported on the
rows `N`, fixed columns `Z` and columns ordered by `e`, is `d * det (A * X)` for all `X`, where the
real part of `det (A * Aᴴ)` is at most `1` and `‖d‖ ^ 2` is at most the product of the squared
column norms of `Z`. -/
theorem exists_det_fromCols_fromRows_zero_submatrix_eq_mul_det_and_norm_sq_le
    {b N : Type*} [Fintype b] [DecidableEq b] [Fintype N] [DecidableEq N]
    (e : b ⊕ N ≃ a ⊕ c) (Z : Matrix (b ⊕ N) c 𝕜) :
    ∃ (d : 𝕜) (A : Matrix a N 𝕜), RCLike.re (A * Aᴴ).det ≤ 1 ∧
      (∀ X : Matrix N a 𝕜, ((fromCols (fromRows 0 X) Z).submatrix id e).det = d * (A * X).det) ∧
      ‖d‖ ^ 2 ≤ ∏ j, ∑ i, ‖Z i j‖ ^ 2 := by
  classical
  obtain ⟨d, A, hA, h_det, h_d⟩ := exists_det_fromCols_submatrix_eq_mul_det_and_norm_sq_le e Z
  refine ⟨d, A.toCols₂, ?_, fun X ↦ ?_, h_d⟩
  · -- Hadamard: each row of `A.toCols₂` is part of a unit row of `A`.
    have h_had := re_det_conjTranspose_mul_self_le_prod A.toCols₂ᴴ
    rw [conjTranspose_conjTranspose] at h_had
    refine h_had.trans (prod_le_one₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_)
    have h_row : ∑ x : b ⊕ N, ‖A i x‖ ^ 2 = 1 := by
      have h := congrFun (congrFun hA i) i
      simp only [Matrix.mul_apply, conjTranspose_apply, RCLike.star_def, RCLike.mul_conj,
        Matrix.one_apply_eq] at h
      exact_mod_cast h
    rw [Fintype.sum_sum_type] at h_row
    simpa using (le_add_of_nonneg_left (by positivity)).trans_eq h_row
  · rw [h_det]
    conv_lhs => rw [← fromCols_toCols A, fromCols_mul_fromRows, Matrix.mul_zero, zero_add]

end Matrix
