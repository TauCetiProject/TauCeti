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
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.BlockTriangular
import TauCeti.Analysis.Matrix.Determinant.Hadamard
import TauCeti.LinearAlgebra.Matrix.Determinant.Block.FixedColumns
import TauCeti.LinearAlgebra.Matrix.Gram.RCLike
import TauCeti.LinearAlgebra.Matrix.RowOrthogonal

/-!
# Determinants with fixed columns over `ℝ` or `ℂ`: factorisation with norm bounds

Over `𝕜 = ℝ` or `ℂ`, the determinant of the square matrix `(X | Z)` with fixed columns
`Z : Matrix L c 𝕜`, columns ordered by `e : L ≃ a ⊕ c`, is `d * det (A * X)` for a matrix `A`
with orthonormal rows and a scalar `d` with `‖d‖ ^ 2` at most the product of the squared column
norms of `Z` (Hadamard's inequality). When the variable columns are supported on a block `N` of the
rows, `(0; X)`, the restricted matrix `A` has Gram determinant of real part at most `1`.

## Main results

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
`Matrix.re_det_conjTranspose_mul_self_le_prod`.
-/

public section

open Finset

namespace Matrix

variable {𝕜 L a c : Type*} [RCLike 𝕜] [Fintype L] [DecidableEq L] [Fintype a] [DecidableEq a]
  [Fintype c]

omit [Fintype a] [DecidableEq a] [Fintype c] in
/-- The unitary step of `exists_det_fromCols_submatrix_eq_mul_det_and_norm_sq_le`: if some
completion `(X₀ | Z)` of the fixed columns `Z`, columns ordered by `e`, is nonsingular, then
Gram–Schmidt with the columns of `Z` first gives `U` with `U * Uᴴ = 1` whose first row block, with
rows reordered by `e`, annihilates `Z`. -/
private theorem exists_mul_conjTranspose_eq_one_and_toRows₁_mul_eq_zero (e : L ≃ a ⊕ c)
    {X₀ : Matrix L a 𝕜} {Z : Matrix L c 𝕜} (hX₀ : ((fromCols X₀ Z).submatrix id e).det ≠ 0) :
    ∃ U : Matrix L L 𝕜, U * Uᴴ = 1 ∧ (U.submatrix e.symm id).toRows₁ * Z = 0 := by
  let M₀ := (fromCols X₀ Z).submatrix id e
  -- Gram–Schmidt on the columns of `M₀`, treating the fixed columns `Z` first, gives `W` with
  -- `Wᴴ * W = 1` whose columns at `e.symm (.inl _)` are orthogonal to the columns of `Z`.
  let wt : L → ℕ := fun l ↦ Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) (e l)
  obtain ⟨B, hB, hW⟩ := exists_blockTriangular_conjTranspose_mul_self_eq_one_of_injective wt
    (X := M₀) (mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det M₀).mpr (isUnit_iff_ne_zero.mpr hX₀)))
  let W := M₀ * B.val
  have hWM : Wᴴ * M₀ = B⁻¹.val := by
    simpa only [W, Matrix.mul_assoc, Units.mul_inv, one_mul, mul_one] using
      congrArg (· * B⁻¹.val) hW
  have hB_inv : B⁻¹.val.BlockTriangular wt := by
    simpa [coe_units_inv] using blockTriangular_inv_of_blockTriangular hB
  refine ⟨Wᴴ, by rw [conjTranspose_conjTranspose]; exact hW, ?_⟩
  -- Reordering both indices of `Wᴴ * M₀` by `e` gives `Wᴴ.submatrix e.symm id * (X₀ | Z)`, whose
  -- `(.inl i, .inr j)` entry is the `(i, j)` entry of the first row block times `Z`.
  have h_reorder : Wᴴ.submatrix e.symm id * fromCols X₀ Z =
      (Wᴴ * M₀).submatrix e.symm e.symm := by
    rw [← submatrix_mul_equiv _ _ _ (.refl L)]
    simp [M₀]
  ext i j
  have h_entry := congrFun (congrFun h_reorder (.inl i)) (.inr j)
  rw [submatrix_apply, hWM, hB_inv (by simp [wt]), mul_fromCols, fromCols_apply_inr] at h_entry
  exact h_entry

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
  obtain ⟨U, hUU, hQ₁⟩ := exists_mul_conjTranspose_eq_one_and_toRows₁_mul_eq_zero e hX₀
  let Q := U.submatrix e.symm id
  have hQQ : Q * Qᴴ = 1 := by
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hUU,
      submatrix_one_equiv]
  have hQ_unit : Qᴴ * Q = 1 := (mul_eq_one_comm_of_equiv e.symm).mp hQQ
  refine ⟨Uᴴ.det * (Q.toRows₂ * Z).det, Q.toRows₁, ?_, fun X ↦ ?_, ?_⟩
  · ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hQQ (.inl i)) (.inl j)
  · rw [det_fromCols_submatrix_eq_of_mul_eq_one e hUU X Z hQ₁]
    ring
  · -- `Q * Z = (0; Q₂ * Z)` and `Q` is unitary, so `(Q₂ * Z)ᴴ * (Q₂ * Z) = Zᴴ * Z`.
    have h_gram : (Q.toRows₂ * Z)ᴴ * (Q.toRows₂ * Z) = Zᴴ * Z := calc
      _ = (Q * Z)ᴴ * (Q * Z) := by
        rw [← fromRows_toRows Q, fromRows_mul, hQ₁,
          conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
        simp
      _ = Zᴴ * Z := by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, hQ_unit, Matrix.one_mul]
    have h_normU : ‖Uᴴ.det‖ ^ 2 = 1 := by
      have h := det_conjTranspose_mul_self Uᴴ
      rw [conjTranspose_conjTranspose, hUU, det_one] at h
      exact_mod_cast h.symm
    calc ‖Uᴴ.det * (Q.toRows₂ * Z).det‖ ^ 2 = ‖(Q.toRows₂ * Z).det‖ ^ 2 := by
          rw [norm_mul, mul_pow, h_normU, one_mul]
      _ = RCLike.re (Zᴴ * Z).det := by rw [← h_gram, det_conjTranspose_mul_self, RCLike.ofReal_re]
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
      have hA' : A * Aᴴ = (1 : 𝕜) • 1 := by simpa only [one_smul] using hA
      exact_mod_cast ofReal_sum_norm_sq_eq_of_mul_conjTranspose_eq_smul_one hA' i
    rw [Fintype.sum_sum_type] at h_row
    simpa using (le_add_of_nonneg_left (by positivity)).trans_eq h_row
  · rw [h_det]
    conv_lhs => rw [← fromCols_toCols A, fromCols_mul_fromRows, Matrix.mul_zero, zero_add]

end Matrix
