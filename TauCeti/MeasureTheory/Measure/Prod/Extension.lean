/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# A product measure as an extension of its first factor

The product `μ.prod ν` extends `μ` by a new coordinate distributed by `ν`, and the old coordinate
is read through `Prod.fst`. A cylinder `Prod.fst ⁻¹' s` over any set `s` of the old space has
mass `μ s * ν univ` (`MeasureTheory.Measure.prod_preimage_fst`), so an extension by a probability
measure keeps the mass of every old event. Extending by the Dirac measure at `y` is the image of
`μ` under `x ↦ (x, y)` (`MeasureTheory.Measure.prod_dirac_eq_map`). Unlike Mathlib's
`MeasureTheory.Measure.prod_dirac`, this needs no s-finiteness of `μ`.
-/

public section

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **An extension keeps the old events.** The product measure `μ.prod ν` gives the cylinder
`Prod.fst ⁻¹' s` over any set `s` the mass `μ s * ν univ`. No measurability of `s` is needed. -/
theorem prod_preimage_fst (μ : Measure α) (ν : Measure β) [SFinite ν] (s : Set α) :
    μ.prod ν (Prod.fst ⁻¹' s) = μ s * ν Set.univ := by
  rw [← Set.prod_univ, prod_prod]

/-- **Extending by a point is the graph embedding.** The product of a measure `μ` with the Dirac
measure at `y` is the image of `μ` under `x ↦ (x, y)`. This is Mathlib's
`MeasureTheory.Measure.prod_dirac` without its s-finiteness assumption on `μ`, since
`MeasureTheory.Measure.prod_apply` needs only the second factor to be s-finite. -/
theorem prod_dirac_eq_map (μ : Measure α) (y : β) :
    μ.prod (dirac y) = μ.map (fun x ↦ (x, y)) := by
  ext s hs
  rw [prod_apply hs, map_apply measurable_prodMk_right hs,
    ← lintegral_indicator_one (measurable_prodMk_right hs)]
  refine lintegral_congr fun x ↦ ?_
  rw [dirac_apply' _ (measurable_prodMk_left hs)]
  by_cases h : (x, y) ∈ s <;> simp [h]

end MeasureTheory.Measure
