/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

/-!
# The measure on finite products of the mixed space

For a number field `K` and a finite type `ι`, the volume of `ι → mixedSpace K` is the product of
the volumes of the factors. Instance search does not find on its own that it is an additive Haar
measure, nor that the Borel structure of `ι → mixedSpace K` is that of its sup-norm topology; this
file provides both instances, for use by the geometry of numbers and by Fourier analysis on
`(ℝ^{r₁} × ℂ^{r₂})^ι`.

## Main declarations

* `NumberField.mixedEmbedding.instIsAddHaarMeasureVolumePi`,
  `NumberField.mixedEmbedding.instBorelSpacePi`: the volume of `ι → mixedSpace K` is an additive
  Haar measure for its Borel structure.

The statements use `open scoped Classical` for the `Fintype` instances of the real and complex
places that the metric and the measure of `mixedSpace K` need, as Mathlib does.
-/

public section

open MeasureTheory NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

namespace NumberField.mixedEmbedding

open scoped Classical in
/-- The volume of `ι → mixedSpace K`, the product of the volumes of the factors, is an additive
Haar measure. Instance search does not find this through `Measure.pi.isAddHaarMeasure`, whose
hypothesis on the factors it fails to resolve for `mixedSpace K`. -/
instance instIsAddHaarMeasureVolumePi : (volume : Measure (ι → mixedSpace K)).IsAddHaarMeasure :=
  @Measure.pi.isAddHaarMeasure ι _ _ _ _ _ _ _ _ fun _ ↦ inferInstance

open scoped Classical in
/-- The Borel structure of `ι → mixedSpace K` for the topology of its sup norm. Instance search
does not identify that topology with the product topology on its own. -/
instance instBorelSpacePi :
    @BorelSpace (ι → mixedSpace K) PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ :=
  @Pi.borelSpace ι _ _ _ _ _ fun _ ↦ inferInstance

end NumberField.mixedEmbedding
