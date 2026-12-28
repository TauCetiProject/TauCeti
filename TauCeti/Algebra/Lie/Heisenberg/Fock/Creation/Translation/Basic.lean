/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.NatCast
public import TauCeti.RingTheory.PowerSeries.Derivation.MapCoeffs

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Creation.Derivative

/-!
# Coefficientwise translation of the creation exponent

Translation shifts each creation generator to the next mode. Applied coefficientwise to the
full creation exponent, it gives the formal derivative with its constant coefficient
`ι (single 0 h)` removed. This generator acts by multiplication as the mode `h(-1)`.
The mode `h(0)` acts by zero on this Fock space.
The coefficientwise action is packaged by `Derivation.mapCoeffsPowerSeries`.
-/

public section

namespace TauCeti.HeisenbergFockSpace

open PowerSeries _root_.SymmetricAlgebra

variable {R H : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup H] [Module R H]

/-- Every coefficient of the translated exponent is the next creation generator, except
at power-series degree zero, where the translated coefficient vanishes. -/
theorem translation_coeff_creationExponent (h : H) (n : ℕ) :
    translation (coeff n (creationExponent (R := R) h)) =
      if n = 0 then 0 else ι R (ℕ →₀ H) (Finsupp.single n h) := by
  cases n with
  | zero => simp [coeff_creationExponent]
  | succ n =>
    rw [coeff_creationExponent, ite_eq_right (Nat.succ_ne_zero n), Derivation.map_smul,
      translation_ι_single]
    simp only [Nat.add_sub_cancel, ite_eq_right (Nat.succ_ne_zero n)]
    rw [one_div, ← Nat.cast_add_one, Nat.cast_smul_eq_nsmul R]
    exact TauCeti.algebraMap_inv_natCast_smul_nsmul
      (m := n + 1) (by positivity : ((n + 1 : ℕ) : ℚ) ≠ 0) _

/-- Coefficientwise translation of the full exponent removes the derivative's constant
coefficient `ι (single 0 h)`, the creation generator for the mode `h(-1)`. -/
theorem translation_creationExponent (h : H) :
    (translation (R := R) (H := H)).mapCoeffsPowerSeries (creationExponent h) =
      derivative (creationExponent h) - C (ι R (ℕ →₀ H) (Finsupp.single 0 h)) := by
  ext n
  simp only [Derivation.coeff_mapCoeffsPowerSeries, map_sub,
    coeff_derivative_creationExponent,
    translation_coeff_creationExponent, coeff_C]
  split_ifs <;> simp_all

end TauCeti.HeisenbergFockSpace
