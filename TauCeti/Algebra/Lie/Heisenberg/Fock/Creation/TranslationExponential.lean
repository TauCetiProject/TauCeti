/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Creation.Translation
public import TauCeti.RingTheory.PowerSeries.Derivation.MapCoeffs

/-!
# Coefficientwise translation of the full creation exponential

A coefficient derivation satisfies the creation exponential chain rule by the canonical
uniqueness theorem for formal differential equations. Fock translation then gives the
formal derivative minus multiplication by the creation generator `ι (single 0 h)`,
i.e. the mode `h(-1)`, in every coefficient. The mode `h(0)` acts by zero on this
Fock space.
-/

public section

namespace TauCeti.HeisenbergFockSpace

open PowerSeries _root_.SymmetricAlgebra

variable {R H : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup H] [Module R H]

/-- Coefficientwise translation is the formal derivative minus multiplication by the
`h(-1)` creation generator `ι (single 0 h)`. -/
theorem translation_creationExponential (h : H) :
    (translation (R := R) (H := H)).mapCoeffsPowerSeries (creationExponential h) =
      derivative (creationExponential h) -
        C (ι R (ℕ →₀ H) (Finsupp.single 0 h)) * creationExponential h := by
  have ht : (translation (R := R) (H := H)).mapCoeffsPowerSeries (creationExponent h) =
      derivative (creationExponent h) - C (ι R (ℕ →₀ H) (Finsupp.single 0 h)) := by
    rw [← translation_creationExponent]
    ext n
    simp only [Derivation.coeff_mapCoeffsPowerSeries, coeff_mk]
  rw [creationExponential_def, Derivation.mapCoeffsPowerSeries_subst_exp translation
    (constantCoeff_creationExponent h), ht]
  rw [← creationExponential_def, derivative_creationExponential]
  ring

end TauCeti.HeisenbergFockSpace
