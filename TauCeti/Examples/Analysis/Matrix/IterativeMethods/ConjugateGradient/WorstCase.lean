/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.ConjugateGradient.WorstCase
import Mathlib.Tactic.NormNum

/-!
# Check for the worst case of conjugate gradients

For `A = diag(1, 2, 4)` and one step, the least maximum of `|p|` on the eigenvalues over
`p = 1 - c x` is `3/5`, attained by `p = 1 - 2x/5`, whose values are `3/5`, `1/5` and `-3/5`.
By Greenbaum's theorem (`Matrix.PosDef.exists_isLeast_and_isGreatest_energyNorm_div`) the first
conjugate gradient step always multiplies the energy norm of the error by at most `3/5`, and by
exactly `3/5` for some system. The eigenvalues `1` and `4` alone force this value: the eigenvalue
`2`, where `|p|` is smaller, plays no role.
-/

public section

open Matrix Polynomial
open scoped ComplexOrder

namespace TauCeti.Examples.ConjugateGradient

/-- `diag(1, 2, 4)` is positive definite. -/
theorem posDef_diagonal_one_two_four : (diagonal ![(1 : ℝ), 2, 4]).PosDef :=
  posDef_diagonal_iff.2 fun i ↦ by fin_cases i <;> norm_num

/-- The least maximum of `|p|` at the eigenvalues `1, 2, 4`, over the polynomials `p` of degree at
most `1` with `p(0) = 1`, is `3/5`. -/
theorem isLeast_abs_eval_le_diagonal_one_two_four :
    IsLeast {M : ℝ | ∃ p : ℝ[X], p.natDegree ≤ 1 ∧ p.eval 0 = 1 ∧
      ∀ i, |p.eval (posDef_diagonal_one_two_four.isHermitian.eigenvalues i)| ≤ M} (3 / 5) := by
  have hrange (P : ℝ → Prop) :
      (∀ i, P (posDef_diagonal_one_two_four.isHermitian.eigenvalues i)) ↔ P 1 ∧ P 2 ∧ P 4 := by
    rw [← Set.forall_mem_range,
      ← posDef_diagonal_one_two_four.isHermitian.spectrum_real_eq_range_eigenvalues,
      spectrum_diagonal, Set.forall_mem_range]
    simp [Fin.forall_fin_succ]
  constructor
  · refine ⟨C (-(2 / 5)) * X + C 1, natDegree_linear_le, by simp, ?_⟩
    rw [hrange fun x ↦ |(C (-(2 / 5)) * X + C 1 : ℝ[X]).eval x| ≤ 3 / 5]
    norm_num [abs_le]
  · rintro M ⟨p, hp, hp0, hM⟩
    obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hp
    rw [hrange fun x ↦ |(C a * X + C b : ℝ[X]).eval x| ≤ M] at hM
    simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add, abs_le] at hp0 hM
    linarith [hM.1.1, hM.2.2.2]

/-- For `A = diag(1, 2, 4)`, the largest factor by which the energy norm of the error is multiplied
in the first conjugate gradient step is `3/5`. -/
theorem isGreatest_energyNorm_div_diagonal_one_two_four :
    IsGreatest {ρ : ℝ | ∃ b x₀ x : Fin 3 → ℝ, x₀ ≠ (diagonal ![(1 : ℝ), 2, 4])⁻¹ *ᵥ b ∧
      IsCGIterate (diagonal ![(1 : ℝ), 2, 4]) b x₀ 1 x ∧
      ρ = energyNorm (diagonal ![(1 : ℝ), 2, 4]) (x - (diagonal ![(1 : ℝ), 2, 4])⁻¹ *ᵥ b) /
        energyNorm (diagonal ![(1 : ℝ), 2, 4]) (x₀ - (diagonal ![(1 : ℝ), 2, 4])⁻¹ *ᵥ b)}
      (3 / 5) := by
  obtain ⟨E, hE, h⟩ := posDef_diagonal_one_two_four.exists_isLeast_and_isGreatest_energyNorm_div 1
  rwa [hE.unique isLeast_abs_eval_le_diagonal_one_two_four] at h

end TauCeti.Examples.ConjugateGradient
