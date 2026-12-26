/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.Transcendental.Baker.LinearIndependence
public import TauCeti.NumberTheory.Transcendental.Baker.Corollaries

import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.Real.Sqrt.Algebraic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Basic

/-!
# Checks for the transcendence of products of algebraic powers

For the transcendence of `α₁ ^ β₁ ⋯ αₙ ^ βₙ`, `3 · 2 ^ √2 = exp (√2 log 2 + log 3)` is
transcendental, while `exp (log 2 + log 3) = 6` shows that some `βᵢ` must be irrational.
-/

public section

open Complex TauCeti TauCeti.Baker

namespace TauCeti.Examples.Baker

/-- `3 · 2 ^ √2 = exp (√2 log 2 + log 3)` is transcendental. -/
example : Transcendental ℚ (exp (√2 * Real.log 2 + Real.log 3)) := by
  have hsqrt : IsAlgebraic ℚ (√2 : ℂ) := by
    simpa using (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2).sqrt.algebraMap (A := ℂ)
  have hl (i : Fin 2) : ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)] i ∈ algebraicLogs := by
    fin_cases i <;> refine ofReal_log_mem_algebraicLogs_iff.2 ?_
    exacts [by simpa using isAlgebraic_natCast (R := ℚ) (A := ℝ) 2,
      by simpa using isAlgebraic_natCast (R := ℚ) (A := ℝ) 3]
  have h := transcendental_exp_sum_mul_of_linearIndependent hl
    linearIndependent_log_two_log_three (β := ![(√2 : ℂ), 1])
    (fun i ↦ by fin_cases i <;> simp [isAlgebraic_one, hsqrt])
    ⟨0, fun q h ↦ irrational_sqrt_two ⟨q, ofReal_injective (by simpa using h.symm)⟩⟩
  simpa [Fin.sum_univ_two] using h

/-- Some exponent must be irrational: `exp (log 2 + log 3) = 6` is algebraic. -/
example : IsAlgebraic ℚ (exp ((Real.log 2 : ℂ) + Real.log 3)) := by
  rw [exp_add, exp_ofReal_log two_pos, exp_ofReal_log three_pos]
  simpa [show (2 : ℂ) * 3 = (6 : ℕ) by norm_num] using isAlgebraic_natCast (R := ℚ) (A := ℂ) 6

end TauCeti.Examples.Baker
