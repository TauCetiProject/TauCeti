/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Semivariation
import all Mathlib.MeasureTheory.VectorMeasure.Variation.Semivariation

/-!
# The semivariation as a supremum over the dual unit ball

The semivariation of a vector measure `m` with values in a real normed space `E` is the pointwise
supremum of the variations of its real images `B ↦ ℓ (m B)`, over the continuous linear functionals
`ℓ : E → ℝ` with `‖ℓ‖ ≤ 1`. This holds at every set, measurable or not
(`MeasureTheory.VectorMeasure.semivariation_eq_iSup`).

## References

* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American
  Mathematical Society, 1977, Chapter I, §1.
-/

public section

open scoped ENNReal

namespace MeasureTheory.VectorMeasure

/-- **The semivariation as a supremum.** The semivariation of `m` at a set `A` is the supremum, over
the real functionals `ℓ` of norm at most one, of the variations at `A` of the images of `m`
under `ℓ`. -/
theorem semivariation_eq_iSup {S E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mS : MeasurableSpace S} (m : VectorMeasure S E) (A : Set S) :
    m.semivariation A = ⨆ ℓ : StrongDual ℝ E, ⨆ (_ : ‖ℓ‖ ≤ 1),
      (m.mapRange (ℓ : E →+ ℝ) ℓ.continuous).variation A := by
  simp [semivariation, eNorm_eq_nnNorm, ← NNReal.coe_le_one]

end MeasureTheory.VectorMeasure
