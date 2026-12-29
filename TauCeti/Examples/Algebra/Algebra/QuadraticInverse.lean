/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Algebra.QuadraticInverse

/-!
# Examples of the inverses of a root of a quadratic

The upper triangular matrix `Φ = [[2, 1], [0, 3]]` over `ℚ` is a root of
`X ^ 2 - 5 X + 6`. Its inverse is `[[1/2, -1/6], [0, 1/3]]`, the inverse of `1 - Φ` is
`[[-1, 1/2], [0, -1/2]]`, and the transposed candidate is not an inverse.

The nonvanishing conditions cannot be dropped: `0` is a root of `X ^ 2`, and the candidate
inverse is `0`; `1` is a root of `X ^ 2 - 3 X + 2`, where `1 + a + b = 0`, and the candidate
inverse of `1 - 1` is `0`. The Euler-operator formula needs `p ≠ 0`.
-/

namespace TauCeti

open Matrix

example : quadraticRootInverse (-5 : ℚ) 6 !![(2 : ℚ), 1; 0, 3] =
    !![1 / 2, -1 / 6; 0, 1 / 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quadraticRootInverse_def, algebraMap_eq_diagonal] <;>
    norm_num

/-- The transpose of the inverse is not an inverse. -/
example : !![(1 / 2 : ℚ), -1 / 6; 0, 1 / 3]ᵀ = !![1 / 2, 0; -1 / 6, 1 / 3] ∧
    !![(2 : ℚ), 1; 0, 3] * !![(1 / 2 : ℚ), 0; -1 / 6, 1 / 3] ≠ 1 := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun h ↦ ?_⟩
  have := congrFun (congrFun h 0) 0
  norm_num at this

example : quadraticRootOneSubInverse (-5 : ℚ) 6 !![(2 : ℚ), 1; 0, 3] =
    !![-1, 1 / 2; 0, -1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quadraticRootOneSubInverse_def, algebraMap_eq_diagonal] <;>
    norm_num

/-- The matrix `[[2, 1], [0, 3]]` is a root of `X ^ 2 - 5 X + 6`, so the inverses of it and of
`1 - [[2, 1], [0, 3]]` are the two candidates. -/
example : (!![(2 : ℚ), 1; 0, 3])⁻¹ = quadraticRootInverse (-5 : ℚ) 6 !![(2 : ℚ), 1; 0, 3] ∧
    (1 - !![(2 : ℚ), 1; 0, 3])⁻¹ = quadraticRootOneSubInverse (-5 : ℚ) 6 !![(2 : ℚ), 1; 0, 3] := by
  have h : !![(2 : ℚ), 1; 0, 3] ^ 2 + (-5 : ℚ) • !![(2 : ℚ), 1; 0, 3] +
      algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) 6 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, algebraMap_eq_diagonal] <;> norm_num
  rw [nonsing_inv_eq_ringInverse, nonsing_inv_eq_ringInverse]
  exact ⟨ringInverse_eq_quadraticRootInverse h (by norm_num),
    ringInverse_one_sub_eq_quadraticRootOneSubInverse h (by norm_num)⟩

/-- In rank one with `x = 2`, `a = -5`, `b = 6` and `p = 5`, both sides of the Euler-operator
formula equal `-9/10`. -/
example : quadraticRootOneSubInverse (-5 : ℚ) 6 (2 : ℚ) *
      (1 - (5 : ℚ)⁻¹ • quadraticRootInverse (-5 : ℚ) 6 (2 : ℚ)) = -9 / 10 ∧
    (5 * 6 * (1 + -5 + 6) : ℚ)⁻¹ • ((1 + -5 + 5 * 6 : ℚ) • (2 : ℚ) +
      algebraMap ℚ ℚ (-5 * (1 + -5 + 5 * 6) + 6 * (5 - 1))) = -9 / 10 := by
  simp [quadraticRootOneSubInverse_def, quadraticRootInverse_def]
  norm_num

/-- Without `b ≠ 0` the candidate is not an inverse: `0` is a root of `X ^ 2`. -/
example : (0 : ℚ) * quadraticRootInverse (0 : ℚ) 0 (0 : ℚ) ≠ 1 := by simp

/-- Without `1 + a + b ≠ 0` the candidate is not an inverse: `1` is a root of
`X ^ 2 - 3 X + 2`. -/
example : (1 - 1 : ℚ) * quadraticRootOneSubInverse (-3 : ℚ) 2 (1 : ℚ) ≠ 1 := by simp

/-- Without `p ≠ 0` the Euler-operator formula fails: at `p = 0` its right side is `0`. -/
example : quadraticRootOneSubInverse (-5 : ℚ) 6 (2 : ℚ) *
    (1 - (0 : ℚ)⁻¹ • quadraticRootInverse (-5 : ℚ) 6 (2 : ℚ)) ≠
      (0 * 6 * (1 + -5 + 6) : ℚ)⁻¹ • ((1 + -5 + 0 * 6 : ℚ) • (2 : ℚ) +
        algebraMap ℚ ℚ (-5 * (1 + -5 + 0 * 6) + 6 * (0 - 1))) := by
  simp [quadraticRootOneSubInverse_def]
  norm_num

end TauCeti
