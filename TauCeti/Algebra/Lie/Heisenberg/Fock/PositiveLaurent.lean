/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.PositiveExponential
public import Mathlib.RingTheory.HahnSeries.PowerSeries

/-!
# The positive oscillator factor in the inverse Laurent variable

Evaluate the positive exponential polynomial at the inverse monomial, on every Fock state.
-/

public section
noncomputable section
attribute [local instance 2000] HahnSeries.instAlgebra

namespace TauCeti.HeisenbergFockSpace
variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- Interpret the full annihilation polynomial at the inverse Laurent variable. -/
def positiveExponentialLaurent (B : LinearMap.BilinForm R H) (h : H) :
    HeisenbergFockSpace R H →ₐ[R] HahnSeries ℤ (HeisenbergFockSpace R H) :=
  (Polynomial.eval₂AlgHom
    ({ toRingHom := HahnSeries.C
       commutes' := fun _ => rfl } :
      HeisenbergFockSpace R H →ₐ[R] HahnSeries ℤ (HeisenbergFockSpace R H))
    (HahnSeries.single (-1) 1) (fun _ => Commute.all _ _)).comp
    (positiveExponential B h)

/-- The full positive Laurent factor evaluates its polynomial at the inverse monomial. -/
theorem positiveExponentialLaurent_apply (B : LinearMap.BilinForm R H) (h : H)
    (p : HeisenbergFockSpace R H) :
    positiveExponentialLaurent B h p =
      (positiveExponential B h p).eval₂ HahnSeries.C (HahnSeries.single (-1) 1) := by
  rfl

/-- Zero Heisenberg parameter leaves the annihilation factor as a constant Laurent series. -/
@[simp]
theorem positiveExponentialLaurent_zero (B : LinearMap.BilinForm R H)
    (p : HeisenbergFockSpace R H) :
    positiveExponentialLaurent B 0 p = HahnSeries.C p := by
  simp [positiveExponentialLaurent]

end TauCeti.HeisenbergFockSpace
