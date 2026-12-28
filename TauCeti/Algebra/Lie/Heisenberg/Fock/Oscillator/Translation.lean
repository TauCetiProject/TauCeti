/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Oscillator.Basic
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Creation.Translation.Exponential
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Positive.Laurent.Translation
public import TauCeti.RingTheory.HahnSeries.Derivation
public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.HasseDeriv

/-!
# Translation of the complete oscillator exponential factor

The ordered creation and annihilation factors act on every oscillator state. Their
translation comparison retains the correction given by multiplication by the creation
generator `ι (single 0 h)`, i.e. the mode `h(-1)`, in the full Laurent series.
The mode `h(0)` acts by zero on this Fock space.
-/

public section
attribute [local instance 2000] HahnSeries.instAlgebra

namespace TauCeti.HeisenbergFockSpace

open _root_.SymmetricAlgebra

variable {R H : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup H] [Module R H]

private theorem translation_creation_laurent (h : H) :
    (HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h)).map
        translation.toLinearMap =
      LaurentSeries.derivative (HeisenbergFockSpace R H)
          (HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h)) -
        HahnSeries.C (ι R (ℕ →₀ H) (Finsupp.single 0 h)) *
          HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h) := by
  rw [Derivation.ofPowerSeries_mapCoeffsPowerSeries, translation_creationExponential,
    map_sub, map_mul,
    HahnSeries.ofPowerSeries_C]
  exact congrArg (fun f ↦ f - HahnSeries.C (ι R (ℕ →₀ H) (Finsupp.single 0 h)) *
    HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h))
      (PowerSeries.coe_derivative (creationExponential h))

omit [Algebra ℚ R] in
private theorem translation_positive_laurent (B : LinearMap.BilinForm R H) (h : H)
    (p : HeisenbergFockSpace R H) :
    (positiveExponentialLaurent B h p).map translation.toLinearMap -
        positiveExponentialLaurent B h (translation p) =
      LaurentSeries.derivative (HeisenbergFockSpace R H) (positiveExponentialLaurent B h p) := by
  ext n
  simpa only [HahnSeries.coeff_sub, HahnSeries.map_coeff, Derivation.coeFn_coe,
    LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right,
    Nat.cast_one] using positiveExponentialLaurent_translation_coeff B h p n

/-- Translation of the full oscillator factor is its formal derivative minus
multiplication by the creation generator `ι (single 0 h)`, i.e. the mode `h(-1)`,
after subtracting the oscillator factor applied to the translated state. -/
theorem oscillatorExponentialField_translation (B : LinearMap.BilinForm R H) (h : H)
    (p : HeisenbergFockSpace R H) :
    (oscillatorExponentialField B h p).map translation.toLinearMap -
        oscillatorExponentialField B h (translation p) =
      LaurentSeries.derivative (HeisenbergFockSpace R H) (oscillatorExponentialField B h p) -
        HahnSeries.C (ι R (ℕ →₀ H) (Finsupp.single 0 h)) * oscillatorExponentialField B h p := by
  have ht := translation_positive_laurent B h p
  simp only [oscillatorExponentialField_apply]
  rw [Derivation.map_mul_derivation, translation_creation_laurent, LaurentSeries.derivative_mul]
  linear_combination
    (HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h)) * ht

/-- Every integer oscillator coefficient satisfies the translation identity with the
correction given by multiplication by `ι (single 0 h)`, the creation generator for
the mode `h(-1)`. -/
theorem oscillatorExponentialField_translation_coeff (B : LinearMap.BilinForm R H) (h : H)
    (p : HeisenbergFockSpace R H) (n : ℤ) :
    translation ((oscillatorExponentialField B h p).coeff n) -
        (oscillatorExponentialField B h (translation p)).coeff n =
      (n + 1) • (oscillatorExponentialField B h p).coeff (n + 1) -
        ι R (ℕ →₀ H) (Finsupp.single 0 h) * (oscillatorExponentialField B h p).coeff n := by
  have hn := congrArg (fun f : HahnSeries ℤ (HeisenbergFockSpace R H) ↦ f.coeff n)
    (oscillatorExponentialField_translation B h p)
  simpa only [HahnSeries.coeff_sub, HahnSeries.map_coeff, Derivation.coeFn_coe,
    HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right, Nat.cast_one] using hn

end TauCeti.HeisenbergFockSpace
