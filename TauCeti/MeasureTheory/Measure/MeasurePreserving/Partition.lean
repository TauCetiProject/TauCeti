/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import TauCeti.MeasureTheory.Measure.Restrict.Partition

/-!
# Gluing measure-preserving maps

A map defined piecewise between the corresponding fibres of two countable-valued
measurable maps is measure preserving whenever every piece is measure preserving.
-/

public section

open Set

namespace MeasureTheory.MeasurePreserving

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
  {μ : Measure α} {ν : Measure β} {iα : α → ι} {iβ : β → ι}

/-- Gluing measure-preserving maps between corresponding fibres gives a measure-preserving map. -/
theorem of_countable_fibres (hi : Measurable iα) (hj : Measurable iβ)
    {f : ι → α → β}
    (hf : ∀ i, MeasurePreserving (f i) (μ.restrict (iα ⁻¹' {i})) (ν.restrict (iβ ⁻¹' {i}))) :
    MeasurePreserving (fun x ↦ f (iα x) x) μ ν := by
  have hm : Measurable (fun x ↦ f (iα x) x) :=
    (measurable_from_prod_countable_left (f := fun p : α × ι ↦ f p.2 p.1)
      (fun i ↦ (hf i).measurable)).comp (measurable_id.prodMk hi)
  refine ⟨hm, ?_⟩
  rw [← μ.sum_restrict_preimage_singleton hi, Measure.map_sum hm.aemeasurable,
    ← ν.sum_restrict_preimage_singleton hj]
  congr 1
  funext i
  exact ((hf i).congr hm ((ae_restrict_mem (hi (measurableSet_singleton i))).mono fun x hx ↦ by
    have hxi : iα x = i := mem_singleton_iff.mp hx
    simp only [hxi])).map_eq

end MeasureTheory.MeasurePreserving
