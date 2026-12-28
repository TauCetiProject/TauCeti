/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Sections of null-measurable sets in a product

Mathlib's `measurable_measure_prodMk_left` says that the measure of the sections of a measurable set
in a product is a measurable function, if the measure on the second factor is s-finite. This file
has the version for null-measurable sets, in which the function is almost everywhere measurable.

## Main results

* `MeasureTheory.NullMeasurableSet.aemeasurable_measure_prodMk_left`: the measure of the section
  `{y | (x, y) ∈ s}` for an s-finite measure on the second factor is almost everywhere measurable
  in `x`.
-/

public section

namespace MeasureTheory

/-- If `ν` is s-finite and `s` is null-measurable for the product measure `μ.prod ν`, then the
`ν`-measure of the section `{y | (x, y) ∈ s}` is a `μ`-almost everywhere measurable function of
`x`. -/
theorem NullMeasurableSet.aemeasurable_measure_prodMk_left {α β : Type*} {_ : MeasurableSpace α}
    {_ : MeasurableSpace β} {μ : Measure α} {ν : Measure β} [SFinite ν] {s : Set (α × β)}
    (hs : NullMeasurableSet s (μ.prod ν)) : AEMeasurable (fun x ↦ ν (Prod.mk x ⁻¹' s)) μ := by
  obtain ⟨t, ht, hst⟩ := hs
  exact ⟨_, measurable_measure_prodMk_left ht, (Measure.ae_ae_of_ae_prod hst).mono
    fun x h ↦ measure_congr (Filter.eventuallyEqSet_iff.2 h)⟩

end MeasureTheory
