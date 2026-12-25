/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure

/-!
# Coordinates of the product of a measure with an infinite product measure

On the product `μ.prod (Measure.infinitePi P)` of a probability measure `μ` with an infinite product
`P` of probability measures, each coordinate of the second factor has the law of its factor. The
first factor and one coordinate of the second have the product law, for every measure `μ`.

## Main declarations

* `TauCeti.Probability.measurePreserving_eval_snd_prod_infinitePi`: the `i`-th coordinate of the
  second factor has law `P i`.
* `TauCeti.Probability.measurePreserving_prodMk_eval_infinitePi`: the first factor and the `i`-th
  coordinate of the second factor have joint law `μ.prod (P i)`.
-/

public section

open MeasureTheory

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Under the product of a probability measure with an infinite product measure `P`, the `i`-th
coordinate of the second factor has law `P i`. -/
theorem measurePreserving_eval_snd_prod_infinitePi {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [IsProbabilityMeasure μ] (P : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (P i)] (i : ι) :
    MeasurePreserving (fun p : Ω × (∀ i, X i) => p.2 i) (μ.prod (Measure.infinitePi P)) (P i) :=
  (measurePreserving_eval_infinitePi P i).comp measurePreserving_snd

/-- Under the product of a measure `μ` with an infinite product of probability measures `P i`, the
first factor and the `i`-th coordinate of the second factor have joint law `μ.prod (P i)`. -/
theorem measurePreserving_prodMk_eval_infinitePi {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    (i : ι) :
    MeasurePreserving (fun p : Ω × (∀ i, X i) => (p.1, p.2 i)) (μ.prod (Measure.infinitePi P))
      (μ.prod (P i)) := by
  refine ⟨by fun_prop, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply (hs.preimage (by fun_prop)),
    Measure.prod_apply hs]
  refine lintegral_congr fun x ↦ ?_
  exact (measurePreserving_eval_infinitePi P i).measure_preimage
    (measurable_prodMk_left hs).nullMeasurableSet

end TauCeti.Probability
