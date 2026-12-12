/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Strong measurability into finite products

A function into a finite product of topological spaces is (a.e.) strongly measurable as soon as
each of its coordinates is: the coordinatewise approximating simple functions assemble into simple
functions with values in the product. This is the strong-measurability analogue of
`Measurable.of_eval`, and needs no second countability of the factors.

## Main results

* `MeasureTheory.StronglyMeasurable.of_eval`: coordinatewise strong measurability implies strong
  measurability.
* `MeasureTheory.AEStronglyMeasurable.of_eval`: the same for a.e. strong measurability.
-/

public section

namespace MeasureTheory

variable {α ι : Type*} [Finite ι] {E : ι → Type*} [∀ i, TopologicalSpace (E i)]

/-- A function into a finite product of topological spaces is strongly measurable when each of its
coordinates is. -/
theorem StronglyMeasurable.of_eval {m : MeasurableSpace α} {f : α → ∀ i, E i}
    (hf : ∀ i, StronglyMeasurable fun a ↦ f a i) : StronglyMeasurable f := by
  refine ⟨fun n ↦ ⟨fun a i ↦ (hf i).approx n a, fun x ↦ ?_, ?_⟩,
    fun a ↦ tendsto_pi_nhds.2 fun i ↦ (hf i).tendsto_approx a⟩
  · have hx : (fun a i ↦ (hf i).approx n a) ⁻¹' {x} = ⋂ i, (hf i).approx n ⁻¹' {x i} := by
      ext a
      simp [funext_iff]
    rw [hx]
    exact .iInter fun i ↦ SimpleFunc.measurableSet_fiber _ _
  · refine (Set.Finite.pi fun i ↦ ((hf i).approx n).finite_range).subset ?_
    rintro _ ⟨a, rfl⟩
    simp

/-- A function into a finite product of topological spaces is a.e. strongly measurable when each
of its coordinates is. -/
theorem AEStronglyMeasurable.of_eval {_ : MeasurableSpace α} {μ : Measure α}
    {f : α → ∀ i, E i} (hf : ∀ i, AEStronglyMeasurable (fun a ↦ f a i) μ) :
    AEStronglyMeasurable f μ :=
  ⟨fun a i ↦ (hf i).mk _ a, .of_eval fun i ↦ (hf i).stronglyMeasurable_mk,
    (ae_all_iff.2 fun i ↦ (hf i).ae_eq_mk).mono fun _ ha ↦ funext ha⟩

end MeasureTheory
