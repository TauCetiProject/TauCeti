/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import TauCeti.NumberTheory.ModularForms.CovariantDifferential.IndicialRecurrence

import Mathlib.Tactic

/-!
# A resonant formal modular differential equation

This file gives a second-order equation whose indicial evaluation has the consecutive roots zero
and one, but whose normalized coefficient prefix cannot be extended through the resonant index.
-/

public noncomputable section

namespace TauCeti
namespace MLDE

open PowerSeries

/-- Coefficients of a second-order equation with indicial evaluation `z * (z - 1)`. -/
def resonantOrderTwoCoefficients : Fin 2 → ℂ⟦X⟧ := ![0, C (7 / 6)]

/-- The second-order example has indicial roots zero and one. -/
theorem indicialPolynomialEval_resonantOrderTwo_zero_one :
    indicialPolynomialEval 12 2 resonantOrderTwoCoefficients 0 = 0 ∧
      indicialPolynomialEval 12 2 resonantOrderTwoCoefficients 1 = 0 := by
  rw [indicialPolynomialEval_eq, indicialPolynomialEval_eq]
  norm_num [indicialFactor_zero, indicialFactor_succ, serreWeight_eq,
    resonantOrderTwoCoefficients]

private theorem iterateResidual_one_one {c : ℕ → ℂ} (hc : c 0 = 1) :
    iterateResidual 12 0 formalE2 1 1 c = 24 := by
  rw [iterateResidual_order_succ, iterateResidual_order_zero]
  rw [lowerConvolution_one, coeff_succ_formalE2]
  norm_num [serreDiagonal_eq, serreWeight_eq, hc]

private theorem iterateResidual_two_one {c : ℕ → ℂ} (hc : c 0 = 1) :
    iterateResidual 12 0 formalE2 2 1 c = -32 := by
  rw [iterateResidual_order_succ, iterateResidual_one_one hc]
  rw [lowerConvolution_one, coeff_succ_formalE2]
  norm_num [serreDiagonal_eq, serreWeight_eq, indicialFactor_zero, indicialFactor_succ,
    iterateResidual_one_one hc, hc]

/-- A normalized constant prefix has nonzero residual at the resonant index one. -/
theorem operatorResidual_resonantOrderTwo_one {c : ℕ → ℂ} (hc : c 0 = 1) :
    operatorResidual 12 0 formalE2 2 resonantOrderTwoCoefficients 1 c = -4 := by
  rw [operatorResidual_eq, iterateResidual_two_one hc]
  norm_num [resonantOrderTwoCoefficients, lowerConvolution_one, indicialFactor_zero,
    indicialFactor_succ, iterateResidual_one_one hc, hc]

/-- No formal solution with constant coefficient one extends through the resonant index. -/
theorem no_formalSolution_resonantOrderTwo :
    ¬∃ f : ℂ⟦X⟧, coeff 0 f = 1 ∧
      operator 12 0 formalE2 2 resonantOrderTwoCoefficients f = 0 := by
  rintro ⟨f, hf0, hf⟩
  have hroot := indicialPolynomialEval_resonantOrderTwo_zero_one.2
  have hroot' : indicialPolynomialEval 12 2 resonantOrderTwoCoefficients (0 + (1 : ℕ)) = 0 := by
    norm_num
    exact hroot
  have hcoeff := congrArg (coeff 1) hf
  rw [coeff_operator 12 0 formalE2 f coeff_zero_formalE2 2 resonantOrderTwoCoefficients 1,
    hroot', zero_mul, zero_add, map_zero] at hcoeff
  rw [operatorResidual_resonantOrderTwo_one hf0] at hcoeff
  norm_num at hcoeff

end MLDE
end TauCeti
