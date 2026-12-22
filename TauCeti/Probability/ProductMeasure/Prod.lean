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
`P` of probability measures, each coordinate of the second factor has the law of its factor.

## Main declarations

* `TauCeti.Probability.measurePreserving_eval_snd_prod_infinitePi`: the `i`-th coordinate of the
  second factor has law `P i`.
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

end TauCeti.Probability
