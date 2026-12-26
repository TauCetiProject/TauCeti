/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.MvPolynomial.FormalGaussian.Basic

/-!
# Examples of formal Gaussian moments

For the covariance `1` in one variable the values on `1, X, X², X⁴` are `1, 0, 1, 3`. For the
covariance `(2 1; 1 2)` the value on `X₀² X₁²` is `2 · 2 + 2 · 1² = 6`: the two pairings that match
`X₀` with `X₁` contribute, and dropping them would give `4`. The last example has an indefinite
covariance, for which the functional is defined although no Gaussian measure exists.
-/

open MvPolynomial

namespace TauCeti.Examples

example : (1 : Matrix (Fin 1) (Fin 1) ℚ).formalGaussian 1 = 1 := by simp

example : (1 : Matrix (Fin 1) (Fin 1) ℚ).formalGaussian (X 0) = 0 := by simp

example : (1 : Matrix (Fin 1) (Fin 1) ℚ).formalGaussian (X 0 ^ 2) = 1 := by
  simpa using Matrix.formalGaussian_X_pow_two_mul (1 : Matrix (Fin 1) (Fin 1) ℚ) 0 1

example : (1 : Matrix (Fin 1) (Fin 1) ℚ).formalGaussian (X 0 ^ 4) = 3 := by
  simpa [Nat.doubleFactorial] using
    Matrix.formalGaussian_X_pow_two_mul (1 : Matrix (Fin 1) (Fin 1) ℚ) 0 2

example :
    (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℚ).formalGaussian (X 0 ^ 2 * X 1 ^ 2) = 6 := by
  have hC : (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℚ).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [show (X 0 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) = X 0 * (X 0 * (X 1 * (X 1 * 1))) by ring]
  simp [hC.formalGaussian_X_mul, pderiv_X, Pi.single_apply, Fin.sum_univ_two]
  norm_num

example : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ).formalGaussian (X 0 * X 1) = 1 := by
  have hC : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp [hC.formalGaussian_X_mul_X]

end TauCeti.Examples
