/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Strong measurability into finite products

A function into a finite product of topological additive monoids is (a.e.) strongly measurable as
soon as each of its coordinates is. This is the strong-measurability analogue of
`measurable_pi_lambda`, and needs no second countability of the factors.

## Main results

* `MeasureTheory.stronglyMeasurable_pi_lambda`: coordinatewise strong measurability implies strong
  measurability.
* `MeasureTheory.aestronglyMeasurable_pi_lambda`: the same for a.e. strong measurability.
-/

public section

namespace MeasureTheory

variable {α ι : Type*} [Finite ι] {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
  [∀ i, AddCommMonoid (E i)] [∀ i, ContinuousAdd (E i)]

/-- A function into a finite product of topological additive monoids is strongly measurable when
each of its coordinates is. -/
theorem stronglyMeasurable_pi_lambda {m : MeasurableSpace α} (f : α → ∀ i, E i)
    (hf : ∀ i, StronglyMeasurable fun a ↦ f a i) : StronglyMeasurable f := by
  have := Fintype.ofFinite ι
  classical
  simpa only [Finset.univ_sum_single] using Finset.stronglyMeasurable_fun_sum
    (f := fun i a ↦ Pi.single i (f a i)) Finset.univ fun i _ ↦
      (continuous_single i).comp_stronglyMeasurable (hf i)

/-- A function into a finite product of topological additive monoids is a.e. strongly measurable
when each of its coordinates is. -/
theorem aestronglyMeasurable_pi_lambda {m : MeasurableSpace α} {μ : Measure α}
    (f : α → ∀ i, E i) (hf : ∀ i, AEStronglyMeasurable (fun a ↦ f a i) μ) :
    AEStronglyMeasurable f μ := by
  have := Fintype.ofFinite ι
  classical
  simpa only [Finset.univ_sum_single] using Finset.aestronglyMeasurable_fun_sum
    (f := fun i a ↦ Pi.single i (f a i)) Finset.univ fun i _ ↦
      (continuous_single i).comp_aestronglyMeasurable (hf i)

end MeasureTheory
