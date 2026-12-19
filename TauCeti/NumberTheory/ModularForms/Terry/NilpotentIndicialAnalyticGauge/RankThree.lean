/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.NilpotentIndicialAnalyticGauge.LogarithmCover

/-! # Rank-three regression for the nilpotent analytic gauge construction -/

open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Operator
attribute [-instance] instTopologicalSpaceMatrix
namespace TauCeti
@[expose] public section
section RankThreeExample
/-- The `E₁₂` matrix used in the concrete rank-three regular-singular example. -/
def rankThreeE12 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 0 1 1
/-- The `E₂₃` matrix used in the concrete rank-three regular-singular example. -/
def rankThreeE23 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 1 2 1
/-- The `E₃₁` first-order perturbation in the concrete rank-three example. -/
def rankThreeE31 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 2 0 1
/-- The length-three Jordan nilpotent `E₁₂ + E₂₃`. -/
def rankThreeNilpotent : Matrix (Fin 3) (Fin 3) ℂ := rankThreeE12 + rankThreeE23
/-- Coefficients of `r I + N + q E₃₁` in the concrete rank-three example. -/
def rankThreeCoefficient (r : ℂ) : ℕ → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => nilpotentIndicialMatrix r rankThreeNilpotent
  | 1 => rankThreeE31
  | _ => 0
/-- The concrete coefficient function `r I + N + q E₃₁`. -/
def rankThreeCoefficientFunction (r q : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  nilpotentIndicialMatrix r rankThreeNilpotent + q • rankThreeE31
@[simp] theorem rankThreeCoefficient_zero (r : ℂ) :
    rankThreeCoefficient r 0 = nilpotentIndicialMatrix r rankThreeNilpotent := rfl
@[simp] theorem rankThreeCoefficient_one (r : ℂ) :
    rankThreeCoefficient r 1 = rankThreeE31 := rfl
@[simp] theorem rankThreeCoefficient_add_two (r : ℂ) (n : ℕ) :
    rankThreeCoefficient r (n + 2) = 0 := by
  cases n <;> rfl
/-- The power series of the concrete coefficients is exactly `r I + N + q E₃₁`. -/
theorem sum_mkPiRingSeries_rankThreeCoefficient (r q : ℂ) :
    (mkPiRingSeries ℂ (rankThreeCoefficient r)).sum q =
      rankThreeCoefficientFunction r q := by
  rw [FormalMultilinearSeries.sum,
    tsum_eq_sum (s := Finset.range 2) (fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [show 2 + m = m + 2 by omega, mkPiRingSeries_apply,
        rankThreeCoefficient_add_two]
      simp)]
  simp [Finset.sum_range_succ, rankThreeCoefficient,
    rankThreeCoefficientFunction]
/-- The concrete affine coefficient function has its two-term power series on the whole plane. -/
theorem hasFiniteFPowerSeriesOnBall_rankThreeCoefficientFunction (r : ℂ) :
    HasFiniteFPowerSeriesOnBall (rankThreeCoefficientFunction r)
      (mkPiRingSeries ℂ (rankThreeCoefficient r)) 0 2 ∞ := by
  refine HasFiniteFPowerSeriesOnBall.mk' ?_ (by simp) ?_
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 2 + m = m + 2 by omega, mkPiRingSeries_def,
      rankThreeCoefficient_add_two]
    exact ContinuousMultilinearMap.mkPiRing_zero
  · intro q _
    simp [Finset.sum_range_succ, rankThreeCoefficient,
      rankThreeCoefficientFunction]
/-- The square of the concrete nilpotent is the nonzero matrix `E₁₃`. -/
theorem rankThreeNilpotent_sq :
    rankThreeNilpotent ^ 2 = Matrix.single 0 2 (1 : ℂ) := by
  simp [rankThreeNilpotent, rankThreeE12, rankThreeE23, pow_two, mul_add, add_mul]
/-- The concrete rank-three nilpotent has nilpotence exponent three. -/
theorem rankThreeNilpotent_pow_three : rankThreeNilpotent ^ 3 = 0 := by
  rw [pow_succ, rankThreeNilpotent_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rankThreeNilpotent, rankThreeE12, rankThreeE23, Matrix.mul_apply,
      Fin.sum_univ_succ]
/-- Its degree-two logarithmic coefficient is genuinely nonzero. -/
theorem rankThreeNilpotent_sq_ne_zero : rankThreeNilpotent ^ 2 ≠ 0 := by
  rw [rankThreeNilpotent_sq]
  intro h
  have h02 := congrFun (congrFun h 0) 2
  simp at h02
/-- The associated commutator is nilpotent with the generic sharp exponent bound `2 · 3 - 1`. -/
theorem rankThreeCommutator_pow_five : matrixCommutatorEnd rankThreeNilpotent ^ 5 = 0 := by
  simpa using matrixCommutatorEnd_pow_two_mul_sub_one_eq_zero rankThreeNilpotent_pow_three
/-- The exact finite inverse used at every positive recursion index in the rank-three example. -/
theorem rankThree_finite_commutator_inverse (n : ℕ) (hn : 0 < n)
    (X : Matrix (Fin 3) (Fin 3) ℂ) :
    (n : ℂ) • finiteNilpotentInverseApply (n : ℂ)
        (matrixCommutatorEnd rankThreeNilpotent) 5 X -
        matrixCommutatorEnd rankThreeNilpotent
          (finiteNilpotentInverseApply (n : ℂ)
            (matrixCommutatorEnd rankThreeNilpotent) 5 X) = X := by
  exact matrix_finite_commutator_inverse n hn rankThreeNilpotent X 5
    rankThreeCommutator_pow_five
/-- The constructed rank-three gauge and every one of its derivatives converge on the whole
plane. -/
theorem hasFPowerSeriesOnBall_iterate_deriv_rankThreeGauge (r : ℂ) (m : ℕ) :
    HasFPowerSeriesOnBall
      ((deriv : (ℂ → Matrix (Fin 3) (Fin 3) ℂ) → ℂ → Matrix (Fin 3) (Fin 3) ℂ)^[m]
        (nilpotentAnalyticGauge (rankThreeCoefficient r) rankThreeNilpotent 5))
      (mkPiRingSeries ℂ
        (nilpotentGaugeDerivCoeff (rankThreeCoefficient r) rankThreeNilpotent 5 m)) 0 ∞ :=
  hasFPowerSeriesOnBall_iterate_deriv_nilpotentAnalyticGauge
    (hasFiniteFPowerSeriesOnBall_rankThreeCoefficientFunction r).toHasFPowerSeriesOnBall
/-- Every positive-degree coefficient of the concrete input has trace zero. -/
@[simp] theorem trace_rankThreeCoefficient_succ (r : ℂ) (n : ℕ) :
    (rankThreeCoefficient r (n + 1)).trace = 0 := by
  cases n with
  | zero => simp [rankThreeCoefficient, rankThreeE31]
  | succ n => simp [rankThreeCoefficient]
/-- The determinant formula for the concrete input is identically one. -/
@[simp] theorem nilpotentDetFormula_rankThreeCoefficient (r q : ℂ) :
    nilpotentDetFormula (rankThreeCoefficient r) q = 1 := by
  simp [nilpotentDetFormula, nilpotentDetExponent]
/-- The actually constructed rank-three gauge has determinant one everywhere. -/
theorem det_rankThreeAnalyticGauge (r q : ℂ) :
    (nilpotentAnalyticGauge (rankThreeCoefficient r) rankThreeNilpotent 5 q).det = 1 := by
  have hdet := det_nilpotentAnalyticGauge_eq_nilpotentDetFormula
    (hasFiniteFPowerSeriesOnBall_rankThreeCoefficientFunction r).toHasFPowerSeriesOnBall
    (by rfl) rankThreeCommutator_pow_five (x := q) (by simp)
  exact hdet.trans (nilpotentDetFormula_rankThreeCoefficient r q)
/-- The constructed logarithmic fundamental matrix has a nonzero degree-two matrix term. -/
theorem rankThreeLogDegreeTwo_ne_zero (r z : ℂ) :
    ((2 : ℕ).factorial : ℂ)⁻¹ •
        (nilpotentAnalyticGauge (rankThreeCoefficient r) rankThreeNilpotent 5
          (Complex.exp z) * rankThreeNilpotent ^ 2) ≠ 0 := by
  exact (nilpotentLogFundamentalMatrix_maximal_log_degree
    (hasFiniteFPowerSeriesOnBall_rankThreeCoefficientFunction r).toHasFPowerSeriesOnBall
    (by rfl) rankThreeCommutator_pow_five (by omega : 0 < 3)
    rankThreeNilpotent_pow_three (by simpa using rankThreeNilpotent_sq_ne_zero)
    (by simp)).2.2
/-- The width-two cusp fundamental matrix with the genuinely nonreal exponent `i` solves the
pulled-back rank-three system. -/
theorem hasDerivAt_rankThreeCuspFundamentalMatrix_width_two (τ : ℂ) :
    HasDerivAt
      (nilpotentCuspFundamentalMatrix (rankThreeCoefficient Complex.I) Complex.I
        rankThreeNilpotent 5 2)
      (((2 * Real.pi * Complex.I) / 2) •
        (rankThreeCoefficientFunction Complex.I (cuspParameter 2 τ) *
          nilpotentCuspFundamentalMatrix (rankThreeCoefficient Complex.I) Complex.I
            rankThreeNilpotent 5 2 τ)) τ := by
  exact hasDerivAt_nilpotentCuspFundamentalMatrix
    (hasFiniteFPowerSeriesOnBall_rankThreeCoefficientFunction Complex.I).toHasFPowerSeriesOnBall
    (by rfl) rankThreeCommutator_pow_five (by simp)
/-- At width two, the normalized derivative has exactly the factor `1 / 2`. -/
theorem inv_two_pi_I_smul_deriv_rankThreeCuspFundamentalMatrix_width_two (τ : ℂ) :
    (2 * Real.pi * Complex.I)⁻¹ •
        deriv (nilpotentCuspFundamentalMatrix (rankThreeCoefficient Complex.I) Complex.I
          rankThreeNilpotent 5 2) τ =
      (2 : ℂ)⁻¹ •
        (rankThreeCoefficientFunction Complex.I (cuspParameter 2 τ) *
          nilpotentCuspFundamentalMatrix (rankThreeCoefficient Complex.I) Complex.I
            rankThreeNilpotent 5 2 τ) := by
  exact inv_two_pi_I_smul_deriv_nilpotentCuspFundamentalMatrix
    (hasFiniteFPowerSeriesOnBall_rankThreeCoefficientFunction Complex.I).toHasFPowerSeriesOnBall
    (by rfl) rankThreeCommutator_pow_five (by simp)
/-- Taylor coefficients of the constant rank-three indicial system. -/
def rankThreeConstantCoefficient (r : ℂ) : ℕ → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => nilpotentIndicialMatrix r rankThreeNilpotent
  | _ => 0
@[simp] theorem rankThreeConstantCoefficient_zero (r : ℂ) :
    rankThreeConstantCoefficient r 0 = nilpotentIndicialMatrix r rankThreeNilpotent := rfl
@[simp] theorem rankThreeConstantCoefficient_succ (r : ℂ) (n : ℕ) :
    rankThreeConstantCoefficient r (n + 1) = 0 := by
  rfl
/-- For constant `B`, the recursive construction produces no positive-degree gauge terms. -/
@[simp] theorem nilpotentGaugeCoeff_rankThreeConstant_succ (r : ℂ) (n : ℕ) :
    nilpotentGaugeCoeff (rankThreeConstantCoefficient r) rankThreeNilpotent 5 (n + 1) = 0 := by
  rw [nilpotentGaugeCoeff_succ]
  simp [finiteNilpotentInverseApply]
end RankThreeExample
end
end TauCeti
