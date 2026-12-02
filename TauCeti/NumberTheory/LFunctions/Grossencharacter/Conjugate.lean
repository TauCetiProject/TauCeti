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

/-- Read the L-function in the unshifted coordinate, where the coefficients are those of the
unitary ideal weight. -/
theorem lFunctionC_add_idealShift (χ : Grossencharacter K 𝔪) (s : ℂ) :
    χ.lFunctionC (s + χ.idealShift) =
      meromorphicContinuation 1
        (LSeries (normCoeff K χ.unitaryWeight.toIdealArithmeticFunction)) s := by
  rw [χ.lFunctionC_def, meromorphicContinuation_comp_sub_ofReal]
  simp only [add_sub_cancel_right]

/-- Inversion conjugates the L-value when the arguments are conjugate in the unshifted
coordinate. This includes the canonical values assigned by meromorphic continuation. -/
theorem lFunctionC_inverse_conj_add_idealShift (χ : Grossencharacter K 𝔪) (s : ℂ) :
    χ.inverse.lFunctionC (conj s - χ.idealShift) = conj (χ.lFunctionC (s + χ.idealShift)) := by
  rw [sub_eq_add_neg, ← Complex.ofReal_neg, ← χ.idealShift_inverse,
    χ.inverse.lFunctionC_add_idealShift, χ.lFunctionC_add_idealShift]
  have hseries : LSeries (normCoeff K χ.inverse.unitaryWeight.toIdealArithmeticFunction) =
      conj ∘ LSeries (normCoeff K χ.unitaryWeight.toIdealArithmeticFunction) ∘ conj := by
    funext z
    simp only [unitaryWeight_inverse, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      UnitaryIdealWeight.val_conj, MultiplicativeIdealWeight.toIdealArithmeticFunction_conj]
    simpa [Complex.star_def] using
      LSeries_normCoeff_star K χ.unitaryWeight.val.toIdealArithmeticFunction (conj z)
  rw [hseries, meromorphicContinuation_conj_conj]
  simp

/-- With no real shift, inversion does not change the modulus of a real L-value. -/
theorem norm_lFunctionC_inverse_of_idealShift_eq_zero (χ : Grossencharacter K 𝔪)
    (hχ : χ.idealShift = 0) (s : ℝ) :
    ‖χ.inverse.lFunctionC (s : ℂ)‖ = ‖χ.lFunctionC (s : ℂ)‖ := by
  have h := χ.lFunctionC_inverse_conj_add_idealShift (s : ℂ)
  simp only [hχ, Complex.ofReal_zero, Complex.conj_ofReal, sub_zero, add_zero] at h
  rw [h, Complex.norm_conj]

end TauCeti.LFunctions.Grossencharacter
