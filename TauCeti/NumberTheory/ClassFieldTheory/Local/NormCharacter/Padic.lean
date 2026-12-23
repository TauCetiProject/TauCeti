/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.Character
public import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.Quaternion.Examples
/-! # Gaussian norm signs over the p-adics

At primes congruent to three modulo four the prime has negative sign, while −1 has
positive sign at every odd prime. At two the signs of two and −1 are +1 and −1. -/
public section
namespace TauCeti.ClassFieldTheory
variable (p : ℕ) [Fact p.Prime]
/-- For a prime congruent to three modulo four, the prime is not a Gaussian norm in `ℚ_[p]`. -/
theorem normCharacter_neg_one_padicPrimeUnit_of_mod_four_eq_three (hp : p % 4 = 3) :
    normCharacter ℚ_[p] (QuadraticAlgebra ℚ_[p] (↑(-1 : ℚ_[p]ˣ)) 0)
      (padicPrimeUnit p) = -1 := by
  rw [normCharacter_quadraticAlgebra_apply_of_two_ne_zero two_ne_zero]
  exact _root_.Padic.hilbertSymbol_neg_one_eq_neg_one_of_mod_four_eq_three p hp
/-- Minus one is a Gaussian norm over every odd p-adic field. -/
theorem normCharacter_neg_one_neg_one_padic_of_ne_two (hp : p ≠ 2) :
    normCharacter ℚ_[p] (QuadraticAlgebra ℚ_[p] (↑(-1 : ℚ_[p]ˣ)) 0)
      (-1) = 1 := by
  rw [normCharacter_quadraticAlgebra_apply_of_two_ne_zero two_ne_zero]
  exact _root_.Padic.hilbertSymbol_neg_one_neg_one_of_ne_two p hp
/-- Minus one is not a Gaussian norm over `ℚ_[2]`. -/
theorem normCharacter_neg_one_neg_one_padicTwo :
    normCharacter ℚ_[2] (QuadraticAlgebra ℚ_[2] (↑(-1 : ℚ_[2]ˣ)) 0)
      (-1) = -1 := by
  rw [normCharacter_quadraticAlgebra_apply_of_two_ne_zero two_ne_zero,
    hilbertSymbol_neg_one_neg_one_padicTwo]
end TauCeti.ClassFieldTheory
