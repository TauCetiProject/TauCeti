/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure

/-!
# Invariant measures of skew products by translations

The skew product of a map `T : X → X` by a function `f : X → G` is the map
`(x, z) ↦ (T x, f x + z)` of `X × G`: it acts on the fibres by translations. When `G` is a circle it
is called a *circle extension* of `T`.

## Main results

* `TauCeti.measurePreserving_skewProduct`: if `T` preserves `μ` and `ν` is invariant under left
  translations, the skew product preserves `μ.prod ν`.
-/

public section

open MeasureTheory

namespace TauCeti

variable {X G : Type*} [MeasurableSpace X] [MeasurableSpace G] [Add G] [MeasurableAdd₂ G]

/-- If `T` preserves the s-finite measure `μ`, the skew product `(x, z) ↦ (T x, f x + z)` preserves
the product of `μ` with any s-finite measure on the fibre that is invariant under left
translations. -/
theorem measurePreserving_skewProduct {μ : Measure X} [SFinite μ] {ν : Measure G} [SFinite ν]
    [ν.IsAddLeftInvariant] {T : X → X} {f : X → G} (hT : MeasurePreserving T μ μ)
    (hf : Measurable f) :
    MeasurePreserving (fun q : X × G ↦ (T q.1, f q.1 + q.2)) (μ.prod ν) (μ.prod ν) :=
  hT.skew_product (g := fun x z ↦ f x + z) (by fun_prop)
    (.of_forall fun x ↦ (measurePreserving_add_left ν (f x)).map_eq)

end TauCeti
