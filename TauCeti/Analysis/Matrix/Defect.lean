/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Order

/-!
# The defect operators of a rectangular matrix

For a rectangular matrix `T : Matrix m n 𝕜` over `ℝ` or `ℂ`, the positive square roots
`D_T = (1 - Tᴴ * T) ^ (1/2)` and `D_{Tᴴ} = (1 - T * Tᴴ) ^ (1/2)` are its two defect operators.
They exist together, since `Tᴴ * T ≤ 1` exactly when `T * Tᴴ ≤ 1`
(`Matrix.conjTranspose_mul_self_le_one_iff`), and `T` intertwines them:

`T * D_T = D_{Tᴴ} * T`.

The two defect operators complete a contraction to the unitary block matrix
`[[T, D_{Tᴴ}], [D_T, -Tᴴ]]` on the direct sum, Halmos's unitary dilation, and the intertwining
identity is what makes this block matrix unitary. It follows from the identity
`T * (1 - Tᴴ * T) = (1 - T * Tᴴ) * T`, since a matrix intertwining two Hermitian matrices also
intertwines every function of them (`Matrix.IsHermitian.cfc_mul_eq_mul_cfc`).

## Main results

* `Matrix.mul_sqrt_one_sub_conjTranspose_mul_self`: `T * D_T = D_{Tᴴ} * T`. The identity needs no
  norm bound on `T`: when `T` is not a contraction, both square roots are zero.

## References

* B. Sz.-Nagy, C. Foias, H. Bercovici and L. Kérchy, *Harmonic Analysis of Operators on Hilbert
  Space*, 2nd ed., Universitext, Springer, 2010, §I.3 (defect operators and Halmos's unitary
  dilation).
-/

public section

open scoped MatrixOrder ComplexOrder

namespace Matrix

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **A matrix intertwines its two defect operators**:
`T * (1 - Tᴴ * T) ^ (1/2) = (1 - T * Tᴴ) ^ (1/2) * T`. No norm bound on `T` is needed, since both
square roots vanish when `T` is not a contraction. -/
theorem mul_sqrt_one_sub_conjTranspose_mul_self (T : Matrix m n 𝕜) :
    T * CFC.sqrt (1 - Tᴴ * T) = CFC.sqrt (1 - T * Tᴴ) * T := by
  by_cases hT : Tᴴ * T ≤ 1
  · have hT' : T * Tᴴ ≤ 1 := conjTranspose_mul_self_le_one_iff.1 hT
    have h : (1 - T * Tᴴ) * T = T * (1 - Tᴴ * T) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [CFC.sqrt_eq_real_sqrt _ (sub_nonneg.2 hT), CFC.sqrt_eq_real_sqrt _ (sub_nonneg.2 hT'),
      cfcₙ_eq_cfc, cfcₙ_eq_cfc]
    exact ((isHermitian_one.sub (isHermitian_mul_conjTranspose_self T)).cfc_mul_eq_mul_cfc
      (isHermitian_one.sub (isHermitian_conjTranspose_mul_self T)) h Real.sqrt).symm
  · have hT' : ¬T * Tᴴ ≤ 1 := conjTranspose_mul_self_le_one_iff.not.1 hT
    rw [CFC.sqrt_of_not_nonneg (by rwa [sub_nonneg]),
      CFC.sqrt_of_not_nonneg (by rwa [sub_nonneg]), Matrix.mul_zero, Matrix.zero_mul]

end Matrix
