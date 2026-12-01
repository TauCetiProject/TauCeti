/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Sqrt.IteratedFDeriv
import Mathlib.Tactic.FinCases

/-!
# The square root of a symmetric `2 × 2` matrix

The symmetric matrix `T = !![2, 1; 1, 2]` has eigenvalues `3` and `1`, and its positive square
root is `½ !![√3 + 1, √3 - 1; √3 - 1, √3 + 1]`. This explicit value illustrates the matrix square
root `CFC.sqrt` whose derivatives are bounded in `TauCeti.exists_bound_iteratedFDeriv_sqrt_comp`.
-/

public section

open scoped Matrix MatrixOrder

namespace TauCeti.MatrixSqrtExample

/-- `!![2, 1; 1, 2] = 1 + u uᵀ` with `u = (1, 1)`, hence it is positive semidefinite. -/
theorem two_one_eq :
    !![(2 : ℝ), 1; 1, 2] = 1 + Matrix.vecMulVec ![1, 1] ![1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.vecMulVec_apply]

/-- `½ !![√3 + 1, √3 - 1; √3 - 1, √3 + 1] = (√3 / 2) u uᵀ + (1 / 2) w wᵀ` with `u = (1, 1)` and
`w = (1, -1)`, hence it is positive semidefinite. -/
theorem sqrt_matrix_eq :
    (1 / 2 : ℝ) • !![√3 + 1, √3 - 1; √3 - 1, √3 + 1] =
      (√3 / 2) • Matrix.vecMulVec ![1, 1] ![1, 1] +
        (1 / 2 : ℝ) • Matrix.vecMulVec ![1, -1] ![1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.vecMulVec_apply] <;> ring

/-- The positive square root of `!![2, 1; 1, 2]`. -/
theorem sqrt_two_one :
    CFC.sqrt !![(2 : ℝ), 1; 1, 2] = (1 / 2 : ℝ) • !![√3 + 1, √3 - 1; √3 - 1, √3 + 1] := by
  have hT : (0 : Matrix (Fin 2) (Fin 2) ℝ) ≤ !![(2 : ℝ), 1; 1, 2] := by
    rw [Matrix.nonneg_iff_posSemidef, two_one_eq]
    simpa using Matrix.PosSemidef.one.add (Matrix.posSemidef_vecMulVec_self_star ![(1 : ℝ), 1])
  have hS : (0 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      (1 / 2 : ℝ) • !![√3 + 1, √3 - 1; √3 - 1, √3 + 1] := by
    rw [Matrix.nonneg_iff_posSemidef, sqrt_matrix_eq]
    refine Matrix.PosSemidef.add ?_ ?_
    · simpa using (Matrix.posSemidef_vecMulVec_self_star ![(1 : ℝ), 1]).smul
        (by positivity : (0 : ℝ) ≤ √3 / 2)
    · simpa using (Matrix.posSemidef_vecMulVec_self_star ![(1 : ℝ), -1]).smul
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [CFC.sqrt_eq_iff _ _ hT hS]
  -- Each entry of the square is a polynomial in `√3`, equal to the claimed entry modulo
  -- `√3 * √3 = 3`.
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linear_combination (1 / 2 : ℝ) * h3

end TauCeti.MatrixSqrtExample
