/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Strongly measurable functions on a quotient

A quotient `Quotient s` of a measurable space carries the quotient σ-algebra, for which a function
on the quotient is measurable exactly when its composite with the quotient map is (Mathlib's
`measurable_from_quotient`). The same holds for strong measurability, with values in a
pseudo-metrizable space.

## Main results

* `stronglyMeasurable_from_quotient`: a function on a quotient is strongly measurable exactly when
  its composite with the quotient map is.
-/

public section

open MeasureTheory

/-- A function on a quotient is strongly measurable for the quotient σ-algebra exactly when its
composite with the quotient map is strongly measurable. -/
theorem stronglyMeasurable_from_quotient {α β : Type*} [MeasurableSpace α] {s : Setoid α}
    [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β] {f : Quotient s → β} :
    StronglyMeasurable f ↔ StronglyMeasurable (f ∘ Quotient.mk'') := by
  borelize β
  simp only [stronglyMeasurable_iff_measurable_separable, measurable_from_quotient,
    Quotient.mk''_surjective.range_comp]
