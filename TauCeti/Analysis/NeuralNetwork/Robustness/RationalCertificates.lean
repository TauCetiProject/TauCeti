/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL

/-!
# Rational semidefiniteness certificates

`LDLᵀ` factorizations with nonnegative diagonal entries give exact certificates for
semidefinite constraints in neural-network robustness verification. A rational matrix `M` is
certified positive semidefinite by a rational lower unitriangular `L` and a rational `d ≥ 0` with
`M = L * diagonal d * Lᵀ`, an identity that can be checked exactly; the certificate then
transfers to the real cast of `M`. Every positive-semidefinite rational matrix has such a
certificate (`Matrix.PosSemidef.exists_LDL` over `ℚ`, where `Lᴴ = Lᵀ`), and the transfer is
`Matrix.PosSemidef.map_ratCast`.

The examples below check the factorization of the rational `2 × 2` all-ones matrix with
`D = diag(1, 0)` and of `[[2, 1], [1, 1]]` with `D = diag(2, 1/2)`, the failure of `diag(1, -1)`,
and the passage of a rational factorization to the reals.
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

/-- The rational all-ones matrix of size two is positive semidefinite, certified by the lower
unitriangular `L = !![1, 0; 1, 1]` and `d = (1, 0)`. -/
example : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ).PosSemidef := by
  refine posSemidef_iff_exists_LDL.2 ⟨!![1, 0; 1, 1], ![1, 0], fun i j hij ↦ ?_, fun i ↦ ?_,
    by simp [Pi.le_def, Fin.forall_fin_two], ?_⟩
  · rw [OrderDual.toDual_lt_toDual] at hij
    fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> simp
  · rw [conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, vecMul_diagonal]

/-- The rational matrix `[[2, 1], [1, 1]]` factors as `L diag(2, 1/2) Lᵀ` for
`L = !![1, 0; 1/2, 1]`. -/
example :
    (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ) =
      !![1, 0; 1 / 2, 1] * diagonal ![2, 1 / 2] *
        (!![1, 0; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℚ)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, vecMul_diagonal]

/-- The rational factorization `[[2, 1], [1, 1]] = L diag(2, 1/2) Lᵀ` certifies that the real
cast of `[[2, 1], [1, 1]]` is positive semidefinite. -/
example : ((!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ).map ((↑) : ℚ → ℝ)).PosSemidef := by
  refine PosSemidef.map_ratCast ?_
  rw [show (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ) =
      !![1, 0; 1 / 2, 1] * diagonal ![2, 1 / 2] *
        (!![1, 0; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℚ)ᴴ by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, vecMul_diagonal]]
  exact (PosSemidef.diagonal (by simp [Pi.le_def, Fin.forall_fin_two])).mul_mul_conjTranspose_same _

/-- The rational matrix `diag(1, -1)` is not positive semidefinite. -/
example : ¬ (diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℚ).PosSemidef := by
  simp [Fin.forall_fin_two]

/-- The only factorization of `diag(1, -1)` with `L = 1` has `d = (1, -1)`, which is not
nonnegative. -/
example (d : Fin 2 → ℚ)
    (h : (diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℚ) = 1 * diagonal d * 1ᵀ) :
    d = ![1, -1] := by
  rw [Matrix.one_mul, transpose_one, Matrix.mul_one] at h
  exact (diagonal_injective h).symm

/-- A positive-semidefinite rational matrix has a rational `LDLᵀ` factorization, whose cast is a
factorization of the real cast of the matrix. -/
example {n : ℕ} {M : Matrix (Fin n) (Fin n) ℚ} (hM : M.PosSemidef) :
    ∃ (L : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ), L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧
      0 ≤ d ∧ M.map ((↑) : ℚ → ℝ) =
        L.map (↑) * diagonal (fun i ↦ (d i : ℝ)) * (L.map ((↑) : ℚ → ℝ))ᵀ := by
  obtain ⟨L, d, hL, hL1, hd, hLd⟩ := hM.exists_LDL
  refine ⟨L, d, hL, hL1, hd, ?_⟩
  -- Casting along `Rat.castHom ℝ` commutes with products, diagonals and transposes.
  rw [hLd, ← Rat.coe_castHom]
  simp only [Matrix.map_mul, diagonal_map (map_zero _), conjTranspose_eq_transpose_of_trivial,
    transpose_map]

end TauCeti
