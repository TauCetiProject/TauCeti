/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.DirichletCharacter.LFunction.ImaginaryAxis

/-!
# Zeros outside the open critical strip

The principal character modulo two has zeros on the imaginary axis from the missing Euler
factor at two. The Riemann zeta function itself has a trivial zero at `-2`.
-/

open Complex DirichletCharacter TauCeti

/-- The missing Euler factor gives the complete progression of imaginary zeros at level two. -/
example (t : ℝ) :
    LFunctionTrivChar 2 (t * I) = 0 ↔ ∃ k : ℤ, t = 2 * Real.pi * k / Real.log 2 := by
  simp [LFunctionTrivChar_ofReal_mul_I_eq_zero_iff, Nat.prime_two.primeFactors]

/-- Including the left boundary would put a nonzero root off the critical line in the strip. -/
example : ∃ s : ℂ, s ≠ 0 ∧ s.re ∈ Set.Ico 0 1 ∧ LFunctionTrivChar 2 s = 0 ∧ s.re ≠ 1 / 2 := by
  let t : ℝ := 2 * Real.pi / Real.log 2
  have ht : 0 < t := div_pos (by positivity) (Real.log_pos (by norm_num))
  refine ⟨t * I, mul_ne_zero (ofReal_ne_zero.mpr ht.ne') I_ne_zero, by simp, ?_, by norm_num⟩
  exact LFunctionTrivChar_ofReal_mul_I_eq_zero_iff.mpr
    ⟨2, by simp [Nat.prime_two.primeFactors], 1, by simp [t]⟩

/-- The first trivial zeta zero has negative real part. -/
example : riemannZeta (-2) = 0 ∧ (-2 : ℂ).re < 0 :=
  ⟨by simpa using riemannZeta_neg_two_mul_nat_add_one 0, by norm_num⟩
