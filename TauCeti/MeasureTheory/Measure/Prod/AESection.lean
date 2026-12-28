/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Measurability of the set of points with almost every section in a set

For a measurable set `{p | P p.1 p.2}` in a product and an s-finite measure `ν` on the second
factor, the set of `x` such that `P x y` holds for `ν`-almost every `y` is measurable
(`TauCeti.measurableSet_setOfPred_ae`).
-/

public section

open MeasureTheory

namespace TauCeti

/-- If `P x y` is jointly measurable and `ν` is s-finite, then the set of `x` such that `P x y`
holds for `ν`-almost every `y` is measurable. -/
theorem measurableSet_setOfPred_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] {P : α → β → Prop}
    (hP : MeasurableSet {p : α × β | P p.1 p.2}) : MeasurableSet {x | ∀ᵐ y ∂ν, P x y} := by
  -- The set is the zero set of the measure of the sections of the complement.
  simp only [ae_iff]
  exact measurable_measure_prodMk_left hP.compl (measurableSet_singleton 0)

end TauCeti
