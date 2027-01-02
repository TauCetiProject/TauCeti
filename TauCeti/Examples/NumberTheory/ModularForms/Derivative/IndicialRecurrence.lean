/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95@gmail.com
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.IndicialRecurrence

import Mathlib.Tactic

/-!
# A resonant formal Serre-type operator with constant coefficients

This file gives a formal second-order Serre-type operator with constant coefficients.
The example is not a modular differential equation: its coefficients are formal data,
with `b₁ = C (7 / 6)` rather than a weight-two modular coefficient. Its indicial evaluation
has the consecutive roots zero and one, but a normalized constant prefix cannot be extended
through the resonant index.
-/

public noncomputable section

namespace TauCeti
namespace FormalSerre

open _root_.PowerSeries

/-- Constant coefficients of a formal Serre-type operator with indicial evaluation
`z * (z - 1)` at starting weight `12`. These are formal coefficients, not modular coefficients. -/
def resonantOrderTwoCoefficients : Fin 2 → ℂ⟦X⟧ := ![0, C (7 / 6)]

/-- The second-order example has indicial roots zero and one. -/
theorem indicialPolynomialEval_resonantOrderTwo_zero_one :
    indicialPolynomialEval 12 2 resonantOrderTwoCoefficients 0 = 0 ∧
      indicialPolynomialEval 12 2 resonantOrderTwoCoefficients 1 = 0 := by
  rw [indicialPolynomialEval_def, indicialPolynomialEval_def]
  norm_num [indicialFactor_zero, indicialFactor_succ, serreStepWeight_def,
    resonantOrderTwoCoefficients]

private theorem iterateResidual_one_one {c : ℕ → ℂ} (hc : c 0 = 1) :
    iterateResidual 12 0 formalE2 1 1 c = 24 := by
  rw [iterateResidual_order_succ, iterateResidual_order_zero]
  rw [lowerConvolution_one, coeff_succ_formalE2]
  norm_num [serreDiagonal_def, serreStepWeight_def, hc]

private theorem iterateResidual_two_one {c : ℕ → ℂ} (hc : c 0 = 1) :
    iterateResidual 12 0 formalE2 2 1 c = -32 := by
  rw [iterateResidual_order_succ, iterateResidual_one_one hc]
  rw [lowerConvolution_one, coeff_succ_formalE2]
  norm_num [serreDiagonal_def, serreStepWeight_def, indicialFactor_zero, indicialFactor_succ,
    iterateResidual_one_one hc, hc]

/-- A normalized constant prefix has nonzero residual at the resonant index one. -/
theorem operatorResidual_resonantOrderTwo_one {c : ℕ → ℂ} (hc : c 0 = 1) :
    operatorResidual 12 0 formalE2 2 resonantOrderTwoCoefficients 1 c = -4 := by
  rw [operatorResidual_def, iterateResidual_two_one hc]
  norm_num [resonantOrderTwoCoefficients, lowerConvolution_one, indicialFactor_zero,
    indicialFactor_succ, serreStepWeight_def, iterateResidual_one_one hc, hc]

/-- No formal series with constant coefficient one solves this formal operator equation. -/
theorem not_exists_coeff_zero_eq_one_and_operator_resonantOrderTwo_eq_zero :
    ¬∃ f : ℂ⟦X⟧, coeff 0 f = 1 ∧
      operator 12 0 formalE2 2 resonantOrderTwoCoefficients f = 0 := by
  rintro ⟨f, hf0, hf⟩
  have hroot' : indicialPolynomialEval 12 2 resonantOrderTwoCoefficients
      (0 + (1 : ℕ)) = 0 := by
    simpa using indicialPolynomialEval_resonantOrderTwo_zero_one.2
  have hres := (coeff_operator_eq_zero_iff_of_indicialPolynomialEval_eq_zero
    12 0 formalE2 f coeff_zero_formalE2 2 resonantOrderTwoCoefficients 1 hroot').mp
      (by simpa using congrArg (coeff 1) hf)
  rw [operatorResidual_resonantOrderTwo_one hf0] at hres
  norm_num at hres

end FormalSerre
end TauCeti
