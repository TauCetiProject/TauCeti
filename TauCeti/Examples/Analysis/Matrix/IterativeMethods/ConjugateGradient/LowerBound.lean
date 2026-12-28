/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.ConjugateGradient.LowerBound
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Matrix.SpectralMeasure.Vector.Diagonal

/-!
# Checks for the lower bound for Krylov methods

The factor `V` of the lower bound for Krylov methods is the reciprocal of the Lebesgue function of
the points at `0`. For the Chebyshev extremal points `1, 3` and `1, 2, 3` of the interval `[1, 3]`
these values are `2 = T_1(2)` and `7 = T_2(2)`.

For `A = diag(1, 3)`, `b = (1, 1)` and `x₀ = 0`, the initial error `(-1, -1/3)` has the spectral
measure `δ₁ + δ₃/9`, whose masses are those of the lower bound at the points `1, 3`. So every
multiple of `b` has an error of energy norm at least half of the initial one, and the first
conjugate gradient iterate has exactly half.
-/

public section

open Matrix MeasureTheory
open scoped ComplexOrder

namespace TauCeti.Examples.ConjugateGradient

/-- At `0`, the Lebesgue function of the points `1, 3` is `3/2 + 1/2 = 2`. -/
theorem lebesgueFunction_one_three : lebesgueFunction Finset.univ ![(1 : ℝ), 3] 0 = 2 := by
  have h₀ : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h₁ : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [lebesgueFunction_zero, Fin.sum_univ_two, h₀, h₁]
  norm_num

/-- At `0`, the Lebesgue function of the points `1, 2, 3` is `3 + 3 + 1 = 7`. -/
theorem lebesgueFunction_one_two_three : lebesgueFunction Finset.univ ![(1 : ℝ), 2, 3] 0 = 7 := by
  have h₀ : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have h₁ : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have h₂ : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [lebesgueFunction_zero, Fin.sum_univ_three, h₀, h₁, h₂]
  simp only [Finset.prod_pair (show (1 : Fin 3) ≠ 2 by decide),
    Finset.prod_pair (show (0 : Fin 3) ≠ 2 by decide),
    Finset.prod_pair (show (0 : Fin 3) ≠ 1 by decide)]
  norm_num

/-- `diag(1, 3)` is positive definite. -/
theorem posDef_diagonal_one_three : (diagonal ![(1 : ℝ), 3]).PosDef :=
  posDef_diagonal_iff.2 fun i ↦ by fin_cases i <;> norm_num

/-- The solution of `diag(1, 3) x = (1, 1)` is `(1, 1/3)`. -/
theorem inv_diagonal_one_three_mulVec :
    (diagonal ![(1 : ℝ), 3])⁻¹ *ᵥ ![1, 1] = ![1, 1 / 3] := by
  have h : diagonal ![(1 : ℝ), 3] *ᵥ ![1, 1 / 3] = ![1, 1] := by
    ext i
    fin_cases i <;> norm_num [mulVec_diagonal]
  rw [← h, mulVec_mulVec, nonsing_inv_mul _
    ((isUnit_iff_isUnit_det _).1 posDef_diagonal_one_three.isUnit), one_mulVec]

/-- The spectral measure of `diag(1, 3)` at the initial error `(-1, -1/3)` is `δ₁ + δ₃/9`: it has
the masses `2 |c_l| / t_l²` of the lower bound at the points `1, 3`, where `|c_l| = 1/2`. -/
theorem vectorSpectralMeasure_diagonal_one_three :
    posDef_diagonal_one_three.isHermitian.vectorSpectralMeasure
        (0 - (diagonal ![(1 : ℝ), 3])⁻¹ *ᵥ ![1, 1]) =
      ∑ l, ENNReal.ofReal
        (2 * |Lagrange.nodalWeight Finset.univ ![(1 : ℝ), 3] l| / ![(1 : ℝ), 3] l ^ 2) •
          Measure.dirac (![(1 : ℝ), 3] l) := by
  have h₀ : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h₁ : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [inv_diagonal_one_three_mulVec]
  refine (vectorSpectralMeasure_diagonal (𝕜 := ℝ) ![1, 3] _).trans
    (Finset.sum_congr rfl fun l _ ↦ ?_)
  congr 2
  fin_cases l <;> simp [Lagrange.nodalWeight, h₀, h₁] <;> norm_num [abs_of_nonpos, abs_of_nonneg]

/-- Every multiple of `b = (1, 1)`, that is every point of `K_1(A, b)`, has an error of energy norm
at least half of the initial one. -/
theorem half_mul_energyNorm_le_diagonal_one_three {y : Fin 2 → ℝ}
    (hy : y - 0 ∈ krylov (diagonal ![(1 : ℝ), 3]) (![1, 1] - diagonal ![(1 : ℝ), 3] *ᵥ 0) 1) :
    2⁻¹ * energyNorm (diagonal ![(1 : ℝ), 3]) (0 - (diagonal ![(1 : ℝ), 3])⁻¹ *ᵥ ![1, 1]) ≤
      energyNorm (diagonal ![(1 : ℝ), 3]) (y - (diagonal ![(1 : ℝ), 3])⁻¹ *ᵥ ![1, 1]) := by
  rw [← lebesgueFunction_one_three]
  exact posDef_diagonal_one_three.inv_lebesgueFunction_mul_energyNorm_le_of_sub_mem_krylov
    (fun i _ j _ ↦ by fin_cases i <;> fin_cases j <;> norm_num)
    (fun l _ ↦ by fin_cases l <;> norm_num) (by simp) vectorSpectralMeasure_diagonal_one_three hy

/-- The first conjugate gradient step for `diag(1, 3) x = (1, 1)` from `0` halves the energy norm of
the error. -/
theorem energyNorm_isCGIterate_one_diagonal_one_three {x : Fin 2 → ℝ}
    (hx : IsCGIterate (diagonal ![(1 : ℝ), 3]) ![1, 1] 0 1 x) :
    energyNorm (diagonal ![(1 : ℝ), 3]) (x - (diagonal ![(1 : ℝ), 3])⁻¹ *ᵥ ![1, 1]) =
      2⁻¹ * energyNorm (diagonal ![(1 : ℝ), 3]) (0 - (diagonal ![(1 : ℝ), 3])⁻¹ *ᵥ ![1, 1]) := by
  rw [← lebesgueFunction_one_three]
  exact hx.energyNorm_sub_eq_inv_lebesgueFunction_mul posDef_diagonal_one_three
    (fun i _ j _ ↦ by fin_cases i <;> fin_cases j <;> norm_num)
    (fun l _ ↦ by fin_cases l <;> norm_num) (by simp) vectorSpectralMeasure_diagonal_one_three

end TauCeti.Examples.ConjugateGradient
