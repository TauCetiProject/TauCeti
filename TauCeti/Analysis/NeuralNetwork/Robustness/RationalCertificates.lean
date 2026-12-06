/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Rational semidefiniteness certificates

`LDLᵀ` factorizations with nonnegative diagonal entries give exact certificates for
semidefinite constraints in neural-network robustness verification. The worked example
checks the factorization of the rational `2 × 2` all-ones matrix with `D = diag(1, 0)`.
-/

namespace TauCeti

open Matrix

/-- The rational all-ones matrix of size two factors as
`L diag(1, 0) Lᵀ` for `L = !![1, 0; 1, 1]`. -/
example :
    !![1, 0; 1, 1] * diagonal ![1, 0] * (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ)ᵀ =
      !![1, 1; 1, 1] := by
  have hTranspose : (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ)ᵀ = !![1, 1; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [hTranspose, diagonal_vec2, mul_fin_two, mul_one, mul_zero, add_zero]

end TauCeti
