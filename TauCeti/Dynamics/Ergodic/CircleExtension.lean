/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Circle extensions

A *circle extension* of a map `T : X → X` is a map `(x, z) ↦ (T x, f x + z)` of `X × AddCircle p`,
for a function `f : X → AddCircle p`: it acts on the fibres by rotations.

## Main results

* `TauCeti.measurePreserving_circleExtension`: a circle extension of a map preserving `μ` preserves
  the product of `μ` with the Haar probability of the circle.
-/

public section

open MeasureTheory

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {p : ℝ} [Fact (0 < p)] {T : X → X} {f : X → AddCircle p}

/-- A circle extension of a map preserving an s-finite measure `μ` preserves the product of `μ` with
the Haar probability of the circle. -/
theorem measurePreserving_circleExtension {μ : Measure X} [SFinite μ]
    (hT : MeasurePreserving T μ μ) (hf : Measurable f) :
    MeasurePreserving (fun q : X × AddCircle p ↦ (T q.1, f q.1 + q.2))
      (μ.prod AddCircle.haarAddCircle) (μ.prod AddCircle.haarAddCircle) :=
  hT.skew_product (g := fun x z ↦ f x + z) (by fun_prop)
    (.of_forall fun x ↦ (measurePreserving_add_left _ (f x)).map_eq)

end TauCeti
