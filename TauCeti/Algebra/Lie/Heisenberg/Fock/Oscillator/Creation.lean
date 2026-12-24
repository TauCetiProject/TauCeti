/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Oscillator.Basic

/-!
# Creation commutators of the complete oscillator factor

A finite oscillator generator vector gives its entire inverse-variable contraction.
The complete oscillator factor satisfies the positive factor’s multiplication commutator.
-/

public section
attribute [local instance 2000] HahnSeries.instAlgebra

namespace TauCeti.HeisenbergFockSpace

open Polynomial _root_.SymmetricAlgebra

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

variable [Algebra ℚ R]

/-- Every generator multiplication commutator of the whole oscillator factor is scalar Laurent. -/
theorem oscillatorExponentialField_creation (B : LinearMap.BilinForm R H)
    (h : H) (v : ℕ →₀ H) (p : HeisenbergFockSpace R H) :
    HahnSeries.C (ι R (ℕ →₀ H) v) * oscillatorExponentialField B h p -
        oscillatorExponentialField B h (ι R (ℕ →₀ H) v * p) =
      (positiveExponentialContraction B h v).eval₂ HahnSeries.C
          (HahnSeries.single (-1) 1) * oscillatorExponentialField B h p := by
  have he := positiveExponentialLaurent_creation B h v p
  simp only [oscillatorExponentialField_apply]
  linear_combination
    (HahnSeries.ofPowerSeries ℤ (HeisenbergFockSpace R H) (creationExponential h)) * he

end TauCeti.HeisenbergFockSpace
