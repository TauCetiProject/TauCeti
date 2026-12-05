/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Rational semidefiniteness certificates

`Matrix.PosSemidef.rank_one_two_by_two_certificate` checks a rational `LDLᵀ` factorization
and certifies positive semidefiniteness via `Matrix.PosSemidef.diagonal` and
`Matrix.PosSemidef.mul_mul_transpose_same`.
-/

public section

namespace Matrix.PosSemidef

/-- The rational all-ones matrix of size two is positive semidefinite, with factorization
`L diag(1, 0) Lᵀ` for `L = !![1, 0; 1, 1]`. -/
theorem rank_one_two_by_two_certificate :
    (!![1, 0; 1, 1] * diagonal ![1, 0] * (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ)ᵀ =
      !![1, 1; 1, 1]) ∧
    (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ).PosSemidef := by
  have hFactor :
      !![1, 0; 1, 1] * diagonal ![1, 0] * (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ)ᵀ =
        !![1, 1; 1, 1] := by
    have hTranspose : (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ)ᵀ = !![1, 1; 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
    simp only [hTranspose, diagonal_vec2, mul_fin_two, mul_one, mul_zero, add_zero]
  have hNonneg : (0 : Fin 2 → ℚ) ≤ ![1, 0] := by
    intro i
    fin_cases i <;> decide
  have hDiagonal : (diagonal (![1, 0] : Fin 2 → ℚ)).PosSemidef :=
    PosSemidef.diagonal hNonneg
  refine ⟨hFactor, ?_⟩
  rw [← hFactor]
  exact hDiagonal.mul_mul_transpose_same !![1, 0; 1, 1]

end Matrix.PosSemidef
