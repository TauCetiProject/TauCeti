/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Exchanging the middle coordinates of a product measure

The four-factor shuffle regroups pairs of inputs and outputs without changing their product law.
-/

public section

namespace MeasureTheory

/-- The permutation taking `((a, b), (c, d))` to `((a, c), (b, d))` preserves product
measures. -/
theorem measurePreserving_prodProdProdComm {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure α) (ν : Measure β) (ξ : Measure γ) (η : Measure δ)
    [SFinite ν] [SFinite ξ] [SFinite η] :
    MeasurePreserving (Equiv.prodProdProdComm α β γ δ)
      ((μ.prod ν).prod (ξ.prod η)) ((μ.prod ξ).prod (ν.prod η)) := by
  have hmid := (measurePreserving_prodAssoc ξ ν η).comp
    ((Measure.measurePreserving_swap (μ := ν) (ν := ξ)).prodMap_of_sfinite_imp
      (MeasurePreserving.id η) id)
  exact (measurePreserving_prodAssoc μ ξ (ν.prod η)).symm.comp
    (((MeasurePreserving.id μ).prodMap_of_sfinite_imp
      (hmid.comp (measurePreserving_prodAssoc ν ξ η).symm) (fun _ ↦ inferInstance)).comp
      (measurePreserving_prodAssoc μ ν (ξ.prod η)))

end MeasureTheory
