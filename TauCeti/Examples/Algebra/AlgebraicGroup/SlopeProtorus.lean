/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Basic

/-!
# Checks for the characters of the slope protorus

* The character of slope `1 / 2` sends `T²` to `[1]`, and twice it is the character of slope `1`.
* The character of slope `0` sends every `Tⁿ` to `1`.
* The character of slope `1 / 2` differs from every character of integral slope, in particular from
  the character of slope `1`.
-/

public section

open Multiplicative
open scoped LaurentPolynomial

namespace TauCeti.Examples

open SlopeProtorus

/-- The character of slope `1 / 2` sends `T²` to `[1]`. -/
example (R : Type*) [CommSemiring R] :
    character R (1 / 2) (LaurentPolynomial.T 2) = MonoidAlgebra.single (ofAdd 1) 1 := by
  rw [character_T]
  norm_num

/-- Twice the character of slope `1 / 2` is the character of slope `1`. -/
example (R : Type*) [CommSemiring R] :
    (scale R 2).comp (character R (1 / 2)) = character R 1 := by
  rw [scale_comp_character]
  norm_num

/-- The character of slope `0` sends every `Tⁿ` to `1`. -/
example (R : Type*) [CommSemiring R] (n : ℤ) : character R 0 (LaurentPolynomial.T n) = 1 := by
  simp [MonoidAlgebra.one_def]

/-- The character of slope `1 / 2` is not a character of integral slope. -/
example (R : Type*) [CommSemiring R] [Nontrivial R] (n : ℤ) :
    character R (1 / 2) ≠ character R n := by
  rw [Ne, character_inj]
  intro h
  have h2 : (1 : ℚ) = ((2 * n : ℤ) : ℚ) := by
    push_cast
    linarith
  have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
  omega

/-- The character of slope `1 / 2` is not the character of slope `1`. -/
example (R : Type*) [CommSemiring R] [Nontrivial R] : character R (1 / 2) ≠ character R 1 := by
  rw [Ne, character_inj]
  norm_num

end TauCeti.Examples
