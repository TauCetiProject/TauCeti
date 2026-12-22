/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.NatCast

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Creation.Derivative

/-!
# Coefficientwise translation of the creation exponent

Translation shifts each creation generator to the next mode. Applied coefficientwise to the
full creation exponent, it gives the formal derivative with its constant generator removed.
The coefficientwise expression uses `PowerSeries.mk`; no derivation on series is introduced.
-/

public section

namespace TauCeti.HeisenbergFockSpace

open PowerSeries _root_.SymmetricAlgebra

variable {R H : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup H] [Module R H]

/-- Every coefficient of the translated exponent is the next creation mode, except at zero. -/
theorem translation_coeff_creationExponent (h : H) (n : ℕ) :
    translation (coeff n (creationExponent (R := R) h)) =
      if n = 0 then 0 else ι R (ℕ →₀ H) (Finsupp.single n h) := by
  cases n with
  | zero => simp [coeff_creationExponent]
  | succ n =>
    rw [coeff_creationExponent, ite_eq_right (Nat.succ_ne_zero n), Derivation.map_smul,
      translation_ι_single]
    simp only [Nat.add_sub_cancel, ite_eq_right (Nat.succ_ne_zero n)]
    have hs : algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) * ((n + 1 : ℕ) : R) = 1 := by
      rw [mul_comm]
      simpa only [one_div] using TauCeti.natCast_mul_algebraMap_inv
        (K := ℚ) (A := R) (m := n + 1) (by positivity)
    rw [smul_smul, ← Nat.cast_add_one, hs, one_smul]

/-- Coefficientwise translation of the full exponent removes the derivative's constant mode. -/
theorem translation_creationExponent (h : H) :
    mk (fun n ↦ translation (coeff n (creationExponent (R := R) h))) =
      derivative (creationExponent h) - C (ι R (ℕ →₀ H) (Finsupp.single 0 h)) := by
  ext n
  simp only [coeff_mk, map_sub, coeff_derivative_creationExponent,
    translation_coeff_creationExponent, coeff_C]
  split_ifs <;> simp_all

end TauCeti.HeisenbergFockSpace
