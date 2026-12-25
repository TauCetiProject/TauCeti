/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Propagator
public import TauCeti.Analysis.Matrix.Exponential.TwoStateGenerator
import TauCeti.Analysis.Matrix.Exponential.Metzler
import TauCeti.LinearAlgebra.Matrix.BirthDeath
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases

/-!
# Two-state examples for stochasticity of propagators and the forward equation

The propagator `P(s, t)` of continuous rates `Q` is a stochastic matrix when `s ≤ t` and every
`Q r` with `r ∈ [s, t]` is a Q-matrix (`TauCeti.Probability.propagator_mem_rowStochastic`).
Constant rates on two states show that neither hypothesis can be dropped.

* *The order of the times.* The rates `[[-1, 1], [1, -1]]`, which jump at rate `1` in both
  directions, form a Q-matrix, and the off-diagonal entries of their propagator are
  `(1 - e^(-2 (t - s))) / 2`. For `s ≤ t` the propagator is stochastic. Backwards in time, from
  `1` to `0`, the off-diagonal entries are `(1 - e²) / 2 < 0`, so `P(1, 0)` is not stochastic.
* *Rows summing to zero.* The rates `[[-1, 1], [0, -1]]` are Metzler but their second row sums to
  `-1`. Their propagator is `P(s, t) = e^(-(t - s)) [[1, t - s], [0, 1]]`, whose entries are
  nonnegative for `s ≤ t`, as for every Metzler rate matrix. Its rows over the time `1` sum to
  `2 e⁻¹` and `e⁻¹`, so `P(0, 1)` is not stochastic.

For the forward equation `p' = p ᵥ* Q`, the maximum absolute row sum of `Q` need not be a Lipschitz
constant for `p ↦ p ᵥ* Q` in the sup norm. The constant matrix `[[1, 0], [1, 0]]` has operator
norm `1` and sends the row `(1, 1)` to `(2, 0)`, doubling its sup norm.
-/

public section

open Matrix NormedSpace TauCeti.Probability

namespace TauCeti.Examples.Propagator

/-! ### Backwards in time -/

/-- The off-diagonal entries of the propagator of the constant rates `[[-1, 1], [1, -1]]` are
`(1 - e^(-2 (t - s))) / 2`, for all real `s` and `t`. -/
theorem propagator_twoStateGenerator_one_one_apply_zero_one (s t : ℝ) :
    propagator (fun _ ↦ twoStateGenerator 1 1) s t 0 1 = (1 - Real.exp (-(2 * (t - s)))) / 2 := by
  rw [propagator_const, exp_smul_twoStateGenerator_apply_zero_one (by norm_num)]
  norm_num
  ring

/-- Forwards in time, the propagator of the constant rates `[[-1, 1], [1, -1]]` is stochastic:
the rates are a Q-matrix, as the birth-death generator on two states with unit rates. -/
theorem propagator_twoStateGenerator_one_one_mem_rowStochastic {s t : ℝ} (hst : s ≤ t) :
    propagator (fun _ ↦ twoStateGenerator 1 1) s t ∈ rowStochastic ℝ (Fin 2) := by
  refine propagator_mem_rowStochastic hst continuousOn_const fun _ _ ↦ ?_
  rw [twoStateGenerator_eq_birthDeathGenerator]
  exact isQMatrix_birthDeathGenerator_iff.mpr ⟨fun _ _ ↦ zero_le_one, fun _ _ _ ↦ zero_le_one⟩

/-- Backwards in time, from `1` to `0`, the propagator of the constant rates
`[[-1, 1], [1, -1]]` has the off-diagonal entry `(1 - e²) / 2`. -/
theorem propagator_twoStateGenerator_one_one_one_zero_apply_zero_one :
    propagator (fun _ ↦ twoStateGenerator 1 1) 1 0 0 1 = (1 - Real.exp 2) / 2 := by
  rw [propagator_twoStateGenerator_one_one_apply_zero_one]
  norm_num

/-- **The order of the times is needed for stochasticity.** The rates `[[-1, 1], [1, -1]]` are a
Q-matrix at every time, but their propagator from `1` back to `0` has a negative entry and is
not stochastic. -/
theorem propagator_twoStateGenerator_one_one_one_zero_notMem_rowStochastic :
    propagator (fun _ ↦ twoStateGenerator 1 1) 1 0 ∉ rowStochastic ℝ (Fin 2) := fun h ↦ by
  have h₀ := nonneg_of_mem_rowStochastic h (i := 0) (j := 1)
  rw [propagator_twoStateGenerator_one_one_one_zero_apply_zero_one] at h₀
  have : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr two_pos
  linarith

/-! ### Rows that do not sum to zero -/

/-- The rates `[[-1, 1], [0, -1]]`: the first state jumps to the second at rate `1`, and mass
leaks out of the second state at rate `1`. -/
abbrev leakyRates : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 0, -1]

/-- The rates `leakyRates` are Metzler. -/
theorem isMetzler_leakyRates : leakyRates.IsMetzler :=
  isMetzler_iff.mpr fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

/-- The rates `leakyRates` are not a Q-matrix: their second row sums to `-1`. -/
theorem not_isQMatrix_leakyRates : ¬ leakyRates.IsQMatrix := fun h ↦ by
  have := (isQMatrix_iff.mp h).2 1
  norm_num [Fin.sum_univ_two] at this

open scoped Matrix.Norms.Operator in
/-- The propagator of the constant rates `leakyRates` is
`P(s, t) = e^(-(t - s)) [[1, t - s], [0, 1]]`, for all real `s` and `t`. -/
theorem propagator_leakyRates (s t : ℝ) :
    propagator (fun _ ↦ leakyRates) s t = Real.exp (-(t - s)) • !![1, t - s; 0, 1] := by
  -- `leakyRates = -1 + N` with `N = [[0, 1], [0, 0]]`, `N² = 0` and `N` commuting with `1`.
  set N : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  have hsplit : (t - s) • leakyRates = (t - s) • N +
      (-(t - s)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N]
  have hN : ((t - s) • N) ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, sq]
  have h₁ : exp ((t - s) • N + (-(t - s)) • 1) = Real.exp (-(t - s)) • exp ((t - s) • N) :=
    exp_add_real_smul_one (A := Matrix (Fin 2) (Fin 2) ℝ) _ _
  have h₂ : exp ((t - s) • N) = 1 + (t - s) • N := exp_eq_one_add_of_sq_eq_zero ℝ hN
  rw [propagator_const, hsplit, h₁, h₂]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N]

/-- Forwards in time, the propagator of the Metzler rates `leakyRates` has nonnegative
entries. -/
theorem propagator_leakyRates_apply_nonneg {s t : ℝ} (hst : s ≤ t) (i j : Fin 2) :
    0 ≤ propagator (fun _ ↦ leakyRates) s t i j := by
  rw [propagator_const]
  exact (isMetzler_leakyRates.smul (sub_nonneg.mpr hst)).exp_apply_nonneg i j

/-- Over the time `1`, the rows of the propagator of `leakyRates` sum to `2 e⁻¹` and `e⁻¹`. -/
theorem propagator_leakyRates_zero_one_mulVec_one :
    propagator (fun _ ↦ leakyRates) 0 1 *ᵥ 1 = ![2 * Real.exp (-1), Real.exp (-1)] := by
  rw [propagator_leakyRates]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, two_mul]

/-- **Rows summing to zero are needed for stochasticity.** The rates `leakyRates` are Metzler,
but their propagator from `0` to `1` is not stochastic: its first row sums to `2 e⁻¹ ≠ 1`. -/
theorem propagator_leakyRates_zero_one_notMem_rowStochastic :
    propagator (fun _ ↦ leakyRates) 0 1 ∉ rowStochastic ℝ (Fin 2) := fun h ↦ by
  have h₀ := congrFun (one_vecMul_of_mem_rowStochastic h) 0
  rw [propagator_leakyRates_zero_one_mulVec_one] at h₀
  simp only [Matrix.cons_val_zero, Pi.one_apply] at h₀
  linarith [Real.exp_neg_one_lt_half]

/-! ### The operator norm in the forward equation -/

open scoped Matrix.Norms.Operator in
-- Comparing q with zero rules out ‖Q‖ as a Lipschitz constant for p ↦ p ᵥ* Q in the sup norm.
example :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 0]
    let q : Fin 2 → ℝ := ![1, 1]
    ‖Q‖ = 1 ∧ ‖q‖ = 1 ∧ q ᵥ* Q = ![2, 0] ∧ ‖Q‖ * ‖q‖ < ‖q ᵥ* Q‖ := by
  norm_num [linfty_opNorm_def, Pi.norm_def, Fin.univ_succ]

end TauCeti.Examples.Propagator
