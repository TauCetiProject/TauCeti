/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import TauCeti.NumberTheory.LocalField.Haar.Module
import TauCeti.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-!
# The Haar scaling factor of a linear automorphism over a local field

A linear automorphism `A` of a finite-dimensional vector space `V` over a nonarchimedean local field
`K` multiplies additive Haar measures by `|det A|_K`. This file states this for the scaling factor
`MeasureTheory.addEquivAddHaarChar` of `A` as a continuous automorphism of the additive group
of `V` (`MeasureTheory.addEquivAddHaarChar_eq_normalizedAbsoluteValue_det`).

## References

* A. Weil, *Basic Number Theory*, 3rd ed., Springer, 1974, Chapter I, §2, Proposition 3.
-/

public section

open MeasureTheory.Measure TauCeti

open scoped NNReal

namespace MeasureTheory

variable {K V : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [AddCommGroup V] [Module K V] [Module.Finite K V]
  [TopologicalSpace V] [IsModuleTopology K V] [IsTopologicalAddGroup V] [LocallyCompactSpace V]
  [MeasurableSpace V] [BorelSpace V]

/-- A continuous linear automorphism of a finite-dimensional vector space over a local field scales
additive Haar measures by the normalized absolute value of its determinant. -/
theorem addEquivAddHaarChar_eq_normalizedAbsoluteValue_det (A : V ≃L[K] V) :
    addEquivAddHaarChar A.toContinuousAddEquiv =
      (normalizedAbsoluteValue K (LinearMap.det (A : V →ₗ[K] V)) : ℝ≥0) := by
  obtain ⟨X, hXc, hX⟩ := exists_compact_mem_nhds (0 : V)
  have h := (measure_image_eq_addEquivAddHaarChar_mul (addHaar : Measure V)
    A.toContinuousAddEquiv X).symm.trans
      (addHaar_image_continuousLinearEquiv_of_isNonarchimedeanLocalField addHaar A X)
  exact_mod_cast (ENNReal.mul_left_inj (measure_pos_of_mem_nhds _ hX).ne'
    hXc.measure_lt_top.ne).1 h

end MeasureTheory
