/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Kernel.Randomization

/-!
# Almost everywhere measurable functions of the first coordinate

A function `f` of the first coordinate that is almost everywhere strongly measurable for a finite
measure `ρ` on `α × Ω` is almost everywhere strongly measurable for the first marginal of `ρ`, if
`Ω` is a standard Borel space. For a product measure this is Mathlib's
`MeasureTheory.AEStronglyMeasurable.comp_fst_iff`. Conditional randomization writes the law as
a measurable image of a product with an independent uniform variable, preserving the first
coordinate. Pulling back to that product gives the general case.

## Main results

* `MeasureTheory.aestronglyMeasurable_comp_fst_iff`: `(a, b) ↦ f a` is almost everywhere
  strongly measurable for `ρ` exactly when `f` is for `ρ.fst`.
-/

public section

open unitInterval

namespace MeasureTheory

/-- For a finite measure `ρ` on `α × Ω` with `Ω` standard Borel, the function `(a, b) ↦ f a` is
almost everywhere strongly measurable for `ρ` exactly when `f` is for the first marginal of `ρ`. -/
theorem aestronglyMeasurable_comp_fst_iff {α Ω E : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [TopologicalSpace E]
    {ρ : Measure (α × Ω)} [IsFiniteMeasure ρ] {f : α → E} :
    AEStronglyMeasurable (fun p ↦ f p.1) ρ ↔ AEStronglyMeasurable f ρ.fst := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.comp_measurable measurable_fst⟩
  cases isEmpty_or_nonempty Ω
  · simp [ρ.eq_zero_of_isEmpty]
  obtain ⟨g, hg, hmap⟩ := TauCeti.Probability.exists_measurable_map_prod_volume_eq ρ
  rw [← hmap] at hf
  exact AEStronglyMeasurable.of_comp_fst (ν := (volume : Measure I))
    (hf.comp_measurable (measurable_fst.prodMk hg)) (NeZero.ne _)

end MeasureTheory
