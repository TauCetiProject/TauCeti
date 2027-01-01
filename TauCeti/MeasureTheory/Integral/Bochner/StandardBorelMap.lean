/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.StandardBorelMap

/-!
# Integration against the image of a measure on a standard Borel space

Almost everywhere strong measurability descends along the map. Thus the change of variables
formula extends to arbitrary integrands, since both integrals vanish when measurability fails.
-/

public section

namespace MeasureTheory

variable {Ω X : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
  [MeasurableEq X] {μ : Measure Ω} {p : Ω → X} [SFinite (μ.map p)]

/-- For an almost everywhere measurable map `p` from a standard Borel space to a space with
measurable diagonal, if `μ.map p` is s-finite then change of variables holds for every integrand.
When `f` is not integrable for `μ.map p`, both sides are zero. -/
theorem integral_map_of_standardBorelSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hp : AEMeasurable p μ) (f : X → F) : ∫ x, f x ∂μ.map p = ∫ ω, f (p ω) ∂μ := by
  by_cases hf : AEStronglyMeasurable f (μ.map p)
  · exact integral_map hp hf
  · rw [integral_non_aestronglyMeasurable hf,
      integral_non_aestronglyMeasurable (f := fun ω ↦ f (p ω)) fun h ↦
        hf ((aestronglyMeasurable_map_iff_of_standardBorelSpace hp).2 h)]

end MeasureTheory
