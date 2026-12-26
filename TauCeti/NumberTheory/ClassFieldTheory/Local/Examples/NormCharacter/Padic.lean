/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.Conductor.Basic
public import TauCeti.NumberTheory.LocalField.WorkedExamples.DyadicSqrt.NegOne.Basic
public import TauCeti.RingTheory.Norm.Character
import TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.Character
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.Quaternion.Examples
import TauCeti.NumberTheory.LocalField.WorkedExamples.DyadicSqrt.NegOne.Norm

/-!
# Norm characters of the Gaussian extensions of ℚ₃ and ℚ₂

The values at the residue prime and at `-1` distinguish the unramified extension `ℚ₃(i)`
from the ramified extension `ℚ₂(i)`. In the former, `-1` is a norm despite being a nonsquare.
The nonsquare assertion follows from `Padic.not_isSquare_neg_one_of_mod_four_ne_one`.
In the latter the conductor exponent is two.

The character values use `TauCeti.normCharacter_quadraticAlgebra_apply_of_two_ne_zero`
and the local Hilbert symbol computations. The conductor uses the depth-one obstruction and
depth-two norm bound in `TauCeti.NumberTheory.LocalField.WorkedExamples.DyadicSqrt.NegOne.Norm`.
-/

public section

namespace TauCeti.ClassFieldTheory

-- Put the radicand in the field, as in both Gaussian extensions below.
private theorem _root_.Units.normCharacter_quadraticAlgebra_neg_one_apply_padic
    {p : ℕ} [Fact p.Prime] (a : ℚ_[p]ˣ) :
    normCharacter ℚ_[p] (QuadraticAlgebra ℚ_[p] (-1) 0) a = hilbertSymbol (-1) a := by
  simpa only [Units.val_neg, Units.val_one] using
    normCharacter_quadraticAlgebra_apply_of_two_ne_zero two_ne_zero (-1 : ℚ_[p]ˣ) a

/-- The uniformizer `3` is not a norm from `ℚ₃(i)`. -/
@[simp]
theorem normCharacter_quadraticAlgebra_neg_one_three_padicThree :
    normCharacter ℚ_[3] (QuadraticAlgebra ℚ_[3] (-1) 0) (padicPrimeUnit 3) = -1 := by
  rw [Units.normCharacter_quadraticAlgebra_neg_one_apply_padic]
  exact Padic.hilbertSymbol_neg_one_eq_neg_one_of_mod_four_eq_three 3 (by decide)

/-- In `ℚ₃`, the nonsquare `-1` is a norm from `ℚ₃(i)`. -/
@[simp]
theorem normCharacter_quadraticAlgebra_neg_one_neg_one_padicThree :
    normCharacter ℚ_[3] (QuadraticAlgebra ℚ_[3] (-1) 0) (-1) = 1 := by
  rw [Units.normCharacter_quadraticAlgebra_neg_one_apply_padic]
  exact Padic.hilbertSymbol_neg_one_neg_one_of_ne_two 3 (by decide)

/-- The uniformizer `2` is a norm from `ℚ₂(i)`. -/
@[simp]
theorem normCharacter_dyadicSqrtNegOne_two :
    normCharacter ℚ_[2] DyadicSqrtNegOne (padicPrimeUnit 2) = 1 := by
  simp only [DyadicSqrtNegOne, Units.normCharacter_quadraticAlgebra_neg_one_apply_padic,
    padicPrimeUnit_eq_mk0]
  simpa only [Nat.cast_ofNat] using hilbertSymbol_neg_one_two_padicTwo

/-- The unit `-1` is not a norm from `ℚ₂(i)`. -/
@[simp]
theorem normCharacter_dyadicSqrtNegOne_neg_one :
    normCharacter ℚ_[2] DyadicSqrtNegOne (-1) = -1 := by
  simp only [DyadicSqrtNegOne, Units.normCharacter_quadraticAlgebra_neg_one_apply_padic,
    hilbertSymbol_neg_one_neg_one_padicTwo]

/-- The conductor exponent of `ℚ₂(i)/ℚ₂` is two. -/
@[simp]
theorem conductorExponent_dyadicSqrtNegOne :
    conductorExponent ℚ_[2] DyadicSqrtNegOne = 2 := by
  rw [eq_iff_le_not_lt, Nat.lt_succ_iff]
  simp only [conductorExponent_le_iff, DyadicSqrtNegOne, normGroup_quadraticAlgebra]
  obtain ⟨hu, hn⟩ := three_mem_unitFiltration_one_notMem_quadraticNormSubgroup_neg_one_padicTwo
  exact ⟨unitFiltration_two_le_quadraticNormSubgroup_neg_one_padicTwo, fun h ↦ hn (h hu)⟩

end TauCeti.ClassFieldTheory
