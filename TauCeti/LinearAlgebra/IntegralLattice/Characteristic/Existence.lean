/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Characteristic.Basic
import TauCeti.Data.Int.MulPred
import TauCeti.LinearAlgebra.BilinearForm.Characteristic.Existence

/-!
# Existence of characteristic vectors for integral lattices

Every integral lattice admits a characteristic vector
(`TauCeti.IntegralLattice.exists_isCharacteristicVector`), specializing
`LinearMap.BilinForm.IsSymm.exists_isCharacteristic_of_finite` to its integral bilinear form.

## Main results

* `TauCeti.IntegralLattice.exists_isCharacteristicVector`: every integral lattice has a
  characteristic vector.

## References

* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Appendix 4.
-/

public section

namespace TauCeti

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

namespace IntegralLattice

/-- **Every integral lattice has a characteristic vector.** This specializes
`LinearMap.BilinForm.IsSymm.exists_isCharacteristic_of_finite` to the integral bilinear form
of `L`. -/
theorem exists_isCharacteristicVector (L : IntegralLattice V) :
    ∃ w : L, L.IsCharacteristicVector w := by
  obtain ⟨w, hw⟩ :=
    L.isSymm_integralForm.exists_isCharacteristic_of_finite Int.two_dvd_sq_sub_self
  exact ⟨w, (L.isCharacteristicVector_iff_isCharacteristic w).mpr hw⟩

end IntegralLattice

end TauCeti
