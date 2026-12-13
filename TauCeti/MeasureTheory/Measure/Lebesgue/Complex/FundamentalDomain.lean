/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# The unit cube of `ℂ^ι`

The real basis of `ℂ^ι` formed by the vectors `eᵢ` and `i eᵢ` is `Pi.basis fun _ ↦ basisOneI`.
Its fundamental domain is the unit cube `{z | 0 ≤ Re zᵢ < 1, 0 ≤ Im zᵢ < 1}`, of Lebesgue measure
one (`Complex.volume_fundamentalDomain_pi_basisOneI`). This is the normalization through which
the covolume of a lattice in `ℂ^ι` can be computed from the determinant of a real basis, as
Mathlib's `NumberField.mixedEmbedding.volume_fundamentalDomain_stdBasis` does for the mixed space
of a number field.
-/

public section

open MeasureTheory

namespace Complex

/-- The fundamental domain of the real basis `(eᵢ, i eᵢ)` of `ℂ^ι`, the unit cube, has Lebesgue
measure one. -/
theorem volume_fundamentalDomain_pi_basisOneI {ι : Type*} [Fintype ι] :
    volume (ZSpan.fundamentalDomain (Pi.basis fun _ : ι ↦ basisOneI)) = 1 := by
  -- `volume` on `ι → ℂ` is the Haar measure of this basis, which gives its cell measure one.
  have : (Pi.basis fun _ : ι ↦ basisOneI).addHaar = volume := by
    simp only [Module.Basis.addHaar_pi, addHaar_basisOneI, volume_pi]
  rw [← this, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ _),
    Module.Basis.addHaar_self]

end Complex
