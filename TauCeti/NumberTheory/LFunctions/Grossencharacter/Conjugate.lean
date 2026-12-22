/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Grossencharacter.Inverse
import TauCeti.Analysis.Meromorphic.Continuation.Conjugate

/-!
# Conjugation of presented Grössencharacter L-functions

After removing the real shift of a presentation, inversion of the character conjugates the
L-function and its argument. In particular, for unitary characters it does not change the norm
of a real L-value. The formula extends `TauCeti.LFunctions.heckeLFunctionC_inv` from ray class
characters to algebraic characters, with opposite shifts for a character and its inverse.
-/

public section

open scoped ComplexConjugate

namespace TauCeti.LFunctions.Grossencharacter

open GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-- Inversion conjugates the L-value when the arguments are conjugate in the unshifted
coordinate. This includes the canonical values assigned by meromorphic continuation. -/
theorem lFunctionC_inverse_conj_sub_idealShift (χ : Grossencharacter K 𝔪) (s : ℂ) :
    χ.inverse.lFunctionC (conj s - χ.idealShift) = conj (χ.lFunctionC (s + χ.idealShift)) := by
  rw [sub_eq_add_neg, ← Complex.ofReal_neg, ← χ.idealShift_inverse,
    χ.inverse.lFunctionC_add_idealShift, χ.lFunctionC_add_idealShift, unitaryWeight_inverse,
    UnitaryIdealWeight.LSeries_normCoeff_conj, meromorphicContinuation_conj_conj]
  simp

/-- With no real shift, inversion does not change the modulus of a real L-value. -/
theorem norm_lFunctionC_inverse_of_idealShift_eq_zero (χ : Grossencharacter K 𝔪)
    (hχ : χ.idealShift = 0) (s : ℝ) :
    ‖χ.inverse.lFunctionC (s : ℂ)‖ = ‖χ.lFunctionC (s : ℂ)‖ := by
  have h := χ.lFunctionC_inverse_conj_sub_idealShift (s : ℂ)
  simp only [hχ, Complex.ofReal_zero, Complex.conj_ofReal, sub_zero, add_zero] at h
  rw [h, Complex.norm_conj]

end TauCeti.LFunctions.Grossencharacter
