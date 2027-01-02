/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.ProductMeasure

/-!
# Almost sure properties of all coordinates of an infinite product

If, for each of countably many coordinates, a property holds almost everywhere for the factor, then
almost every point of the product measure has these properties in all coordinates at once.

## Main results

* `TauCeti.MeasureTheory.Measure.ae_forall_eval_infinitePi`.
-/

public section

open MeasureTheory Measure

namespace TauCeti.MeasureTheory.Measure

/-- If `p i` holds `μ i`-almost everywhere for each `i` in a countable index type, then for almost
every `x` under the product of the `μ i`, every coordinate `x i` satisfies `p i`. -/
theorem ae_forall_eval_infinitePi {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} {p : ∀ i, X i → Prop}
    (h : ∀ i, ∀ᵐ x ∂μ i, p i x) : ∀ᵐ x ∂infinitePi μ, ∀ i, p i (x i) := by
  -- Unless all `μ i` are probability measures, their product is `0`.
  by_cases hμ : ∀ i, IsProbabilityMeasure (μ i)
  · exact ae_all_iff.2 fun i ↦
      (measurePreserving_eval_infinitePi μ i).quasiMeasurePreserving.ae (h i)
  · simp [infinitePi_of_not_isProbabilityMeasure hμ]

end TauCeti.MeasureTheory.Measure
