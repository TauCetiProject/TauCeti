/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL

/-!
# Lipschitz constants of small affine layers

The least Lipschitz constant of an affine layer `x ↦ W x + b` is the operator norm of `W`: the
`ℓ²` operator norm between Euclidean spaces (`Matrix.l2_opNNNorm_le_iff_lipschitzWith_mulVec_add`)
and the `L∞` operator norm, the largest absolute row sum, for the maximum norm
(`Matrix.linfty_opNNNorm_le_iff_lipschitzWith_mulVec_add`). For `λ ≥ 0`, the bound
`‖W‖₂ ^ 2 ≤ λ` is the positive semidefiniteness of `λ • 1 - Wᵀ W`
(`Matrix.l2_opNorm_sq_le_iff_posSemidef`).

We compute these constants for two explicit weight matrices. For `W = diag(3, 1)`, the `ℓ²`
operator norm is `3`, so `9 • 1 - Wᵀ W = diag(0, 8)` is positive semidefinite and
`8 • 1 - Wᵀ W` is not. For the row `W = [[1, 1]]`, the `ℓ²` operator norm is `√2`, by
Cauchy–Schwarz with equality at `(1, 1)`, while the `L∞` operator norm is `2`.

For a rational matrix `W` and a rational `λ ≥ 0`, the bound `‖W‖₂ ^ 2 ≤ λ` is equivalent to the
positive semidefiniteness of the rational matrix `λ • 1 - Wᵀ W`
(`Matrix.l2_opNorm_map_ratCast_sq_le_iff`), which a rational `LDLᵀ` factorization certifies
exactly (`Matrix.posSemidef_iff_exists_LDL`). We certify `‖diag(3, 1)‖₂ ≤ 3` and
`‖[[1, 1]]‖₂ ≤ √2` in this way.
-/

public section

namespace TauCeti.AffineLayerLipschitzExample

open Matrix

section L2Operator

open scoped Matrix.Norms.L2Operator

/-- `W = diag(3, 1)` has `ℓ²` operator norm `3`. So `9 • 1 - Wᵀ W` is positive semidefinite,
and `8 • 1 - Wᵀ W` is not. -/
example : ‖diagonal ![(3 : ℝ), 1]‖ = 3 ∧
    ((9 : ℝ) • 1 - (diagonal ![(3 : ℝ), 1])ᵀ * diagonal ![3, 1]).PosSemidef ∧
    ¬ ((8 : ℝ) • 1 - (diagonal ![(3 : ℝ), 1])ᵀ * diagonal ![3, 1]).PosSemidef := by
  have h : ‖diagonal ![(3 : ℝ), 1]‖ = 3 := by
    rw [l2_opNorm_diagonal]
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ by fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm ![(3 : ℝ), 1] 0
  simp only [← conjTranspose_eq_transpose_of_trivial,
    ← l2_opNorm_sq_le_iff_posSemidef (by norm_num : (0 : ℝ) ≤ 9),
    ← l2_opNorm_sq_le_iff_posSemidef (by norm_num : (0 : ℝ) ≤ 8), h]
  norm_num

/-- For `W = diag(3, 1)`, the certificate matrix `9 • 1 - Wᵀ W` is `diag(0, 8)`. -/
example : (9 : ℝ) • 1 - (diagonal ![(3 : ℝ), 1])ᵀ * diagonal ![3, 1] = diagonal ![0, 8] := by
  rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one, ← diagonal_smul, diagonal_sub]
  congr 1
  ext i
  fin_cases i <;> norm_num

/-- `W = [[1, 1]]` has `ℓ²` operator norm `√2`: the bound `‖W x‖² ≤ 2 ‖x‖²` is Cauchy–Schwarz,
with equality at `x = (1, 1)`. -/
example : ‖!![(1 : ℝ), 1]‖ = √2 := by
  have h2 : ‖!![(1 : ℝ), 1]‖ ^ 2 = 2 := by
    apply le_antisymm
    · refine (l2_opNorm_sq_le_iff zero_le_two).2 fun a ↦ ?_
      simpa [Fin.sum_univ_two, mulVec, dotProduct, Real.norm_eq_abs, sq_abs, one_add_one_eq_two]
        using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 2 ↦ (1 : ℝ)) a
    · have h := sum_norm_sq_mulVec_le !![(1 : ℝ), 1] ![1, 1]
      have hl : ∑ i, ‖(!![(1 : ℝ), 1] *ᵥ ![1, 1]) i‖ ^ 2 = 4 := by
        norm_num [Fin.sum_univ_two, mulVec, dotProduct]
      have hr : ∑ j, ‖(![1, 1] : Fin 2 → ℝ) j‖ ^ 2 = 2 := by
        norm_num [Fin.sum_univ_two]
      rw [hl, hr] at h
      linarith
  rw [← h2, Real.sqrt_sq (norm_nonneg _)]

/-- A rational `LDLᵀ` certificate for `‖diag(3, 1)‖₂ ≤ 3`: the rational matrix
`9 • 1 - Wᵀ W = diag(0, 8)` is `L diag(0, 8) Lᵀ` with `L = 1`. -/
example : ‖(diagonal ![(3 : ℚ), 1]).map ((↑) : ℚ → ℝ)‖ ≤ 3 := by
  have h : ‖(diagonal ![(3 : ℚ), 1]).map ((↑) : ℚ → ℝ)‖ ^ 2 ≤ ((9 : ℚ) : ℝ) := by
    refine (l2_opNorm_map_ratCast_sq_le_iff (by norm_num)).2 <| posSemidef_iff_exists_LDL.2
      ⟨1, ![0, 8], blockTriangular_one, fun _ ↦ one_apply_eq _,
        by simp [Pi.le_def, Fin.forall_fin_two], ?_⟩
    rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, diagonal_transpose,
      diagonal_mul_diagonal, ← diagonal_one, ← diagonal_smul, diagonal_sub]
    congr 1
    ext i
    fin_cases i <;> norm_num
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_three).1 (h.trans_eq (by norm_num))

/-- A rational `LDLᵀ` certificate for `‖[[1, 1]]‖₂ ≤ √2`: the rational matrix
`2 • 1 - Wᵀ W = [[1, -1], [-1, 1]]` is `L diag(1, 0) Lᵀ` with `L = [[1, 0], [-1, 1]]`. -/
example : ‖(!![(1 : ℚ), 1]).map ((↑) : ℚ → ℝ)‖ ≤ √2 := by
  have h : ‖(!![(1 : ℚ), 1]).map ((↑) : ℚ → ℝ)‖ ^ 2 ≤ ((2 : ℚ) : ℝ) := by
    refine (l2_opNorm_map_ratCast_sq_le_iff zero_le_two).2 <| posSemidef_iff_exists_LDL.2
      ⟨!![1, 0; -1, 1], ![1, 0], fun i j hij ↦ ?_, fun i ↦ ?_,
        by simp [Pi.le_def, Fin.forall_fin_two], ?_⟩
    · rw [OrderDual.toDual_lt_toDual] at hij
      fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i <;> simp
    · rw [conjTranspose_eq_transpose_of_trivial]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, vecMul_diagonal, one_apply]
  exact (Real.le_sqrt (norm_nonneg _) zero_le_two).2 (h.trans_eq (by norm_num))

end L2Operator

section LinftyOperator

open scoped Matrix.Norms.Operator

/-- `W = [[1, 1]]` has `L∞` operator norm `2`, the sum of the absolute values of its row. -/
example : ‖!![(1 : ℝ), 1]‖ = 2 := by
  norm_num [linfty_opNorm_def, Fin.sum_univ_two, one_add_one_eq_two]

end LinftyOperator

end TauCeti.AffineLayerLipschitzExample
