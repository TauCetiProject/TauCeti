/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Creation.Basic
public import TauCeti.Algebra.Lie.Heisenberg.Fock.PositiveLaurent

/-!
# The ordered oscillator exponential field

The creation power series multiplies the positive factor in the inverse Laurent variable.
-/

public section
attribute [local instance 2000] HahnSeries.instAlgebra

namespace TauCeti.HeisenbergFockSpace
variable {R H : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup H] [Module R H]

/-- The complete ordered oscillator factor on every polynomial Fock state. -/
@[expose] noncomputable def oscillatorExponentialField (B : LinearMap.BilinForm R H) (h : H) :
    HeisenbergFockSpace R H →ₗ[R] HahnSeries ℤ (HeisenbergFockSpace R H) :=
  (LinearMap.mulLeft R
    (HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h))).comp
    (positiveExponentialLaurent B h).toLinearMap

/-- Evaluate the ordered oscillator field as the product of its two factors. -/
@[simp]
theorem oscillatorExponentialField_apply (B : LinearMap.BilinForm R H) (h : H)
    (p : HeisenbergFockSpace R H) :
    oscillatorExponentialField B h p =
      HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h) *
        positiveExponentialLaurent B h p := by
  -- The composite linear map evaluates by multiplication on the left.
  simp only [oscillatorExponentialField, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply]

end TauCeti.HeisenbergFockSpace
