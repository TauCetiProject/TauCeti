/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Cutting off a locally integrable function to a compact interval

A function `f` locally integrable on `[a, ∞)` is integrable on every `[a, b]`, so its cut-off
`(Icc a b).indicator f` is locally integrable on every set. The cut-off vanishes on `(b, ∞)`.

## Main results

* `MeasureTheory.LocallyIntegrableOn.indicator_Icc`: the cut-off to `[a, b]` of a function locally
  integrable on `[a, ∞)` is locally integrable on any set.
* `MeasureTheory.ae_indicator_Icc_eq_zero`: the cut-off to `[a, b]` vanishes almost everywhere on
  `(b, ∞)`.
-/

public section

open Set

namespace MeasureTheory

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A function locally integrable on `[a, ∞)`, cut off to `[a, b]`, is locally integrable on any
set. -/
theorem LocallyIntegrableOn.indicator_Icc [TopologicalSpace X] [Preorder X] [CompactIccSpace X]
    [OrderClosedTopology X] [OpensMeasurableSpace X] [TopologicalSpace F]
    [TopologicalSpace.PseudoMetrizableSpace F] [ESeminormedAddMonoid F] {f : X → F} {a : X}
    (hf : LocallyIntegrableOn f (Ici a) μ) (b : X) {t : Set X} :
    LocallyIntegrableOn ((Icc a b).indicator f) t μ :=
  (hf.integrableOn_Icc_of_Ici b).locallyIntegrableOn_indicator measurableSet_Icc.nullMeasurableSet

/-- A function cut off to `[a, b]` vanishes almost everywhere on `(b, ∞)`. -/
theorem ae_indicator_Icc_eq_zero [Preorder X] [Zero F] (f : X → F) (a b : X) :
    ∀ᵐ x ∂μ, x ∈ Ioi b → (Icc a b).indicator f x = 0 :=
  .of_forall fun _ hx ↦ indicator_of_notMem (s := Icc a b) (fun h ↦ h.2.not_gt hx) f

end MeasureTheory
