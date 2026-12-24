/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Creation.Annihilation
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Oscillator.Basic
public import TauCeti.RingTheory.HahnSeries.Derivation
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Positive.Laurent.Annihilation

/-!
# Strictly positive modes of the complete oscillator factor

Positive Heisenberg modes commute with the annihilation factor. They act on the
creation exponential by multiplication by a scalar monomial. The commutator on
every Fock state is therefore that monomial times the complete oscillator factor
applied to the state.
-/

public section
attribute [local instance 2000] HahnSeries.instAlgebra

namespace TauCeti.HeisenbergFockSpace

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] [Algebra ℚ R]

private theorem annihilation_creation_laurent (B : LinearMap.BilinForm R H)
    (n : ℕ) (u h : H) :
    (HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h)).map
        (annihilation B n u).toLinearMap =
      HahnSeries.single ((n + 1 : ℕ) : ℤ)
          (algebraMap R (HeisenbergFockSpace R H) (B u h)) *
        HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h) := by
  rw [Derivation.ofPowerSeries_mapCoeffsPowerSeries, annihilation_creationExponential, map_mul]
  congr 1
  rw [PowerSeries.monomial_eq_C_mul_X_pow, map_mul, HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_X_pow, HahnSeries.C_apply, HahnSeries.single_mul_single,
    zero_add, mul_one]

/-- The strictly positive mode commutator is its scalar monomial times the complete
oscillator factor applied to the state. -/
theorem oscillatorExponentialField_annihilation (B : LinearMap.BilinForm R H)
    (n : ℕ) (u h : H) (p : HeisenbergFockSpace R H) :
    (oscillatorExponentialField B h p).map (annihilation B n u).toLinearMap -
        oscillatorExponentialField B h (annihilation B n u p) =
      HahnSeries.single ((n + 1 : ℕ) : ℤ)
          (algebraMap R (HeisenbergFockSpace R H) (B u h)) *
        oscillatorExponentialField B h p := by
  simp only [oscillatorExponentialField_apply]
  rw [Derivation.map_mul_derivation, annihilation_creation_laurent,
    annihilation_positiveExponentialLaurent]
  ring

end TauCeti.HeisenbergFockSpace
