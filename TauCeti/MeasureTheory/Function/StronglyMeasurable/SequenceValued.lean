/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Strong measurability of `ℓᵖ`-valued functions for finite `p`

For a countable index type and a finite exponent `1 ≤ p < ∞`, a function with values in `ℓᵖ` is
almost everywhere strongly measurable exactly when each of its coordinates is
(`MeasureTheory.aestronglyMeasurable_lp_iff`). Every element of `ℓᵖ` is the sum of its
coordinates placed at their indices, so the function is the pointwise limit of its finite
truncations, each of which is a finite sum of almost everywhere strongly measurable functions.

The finiteness of `p` matters: `ℓ^∞` is not separable, and a function with values in it whose
coordinates are all strongly measurable need not be strongly measurable
(see `TauCeti.stronglyMeasurable_lp_infty_of_forall_dist_lt` for a sufficient condition).
-/

public section

open Filter
open scoped ENNReal

namespace MeasureTheory

variable {α ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {m : MeasurableSpace α}
  {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For a countable index type and a finite exponent `1 ≤ p < ∞`, a function with values in `ℓᵖ`
is almost everywhere strongly measurable if and only if each of its coordinates is. -/
theorem aestronglyMeasurable_lp_iff [Countable ι] (hp : p ≠ ∞) {v : α → lp E p} :
    AEStronglyMeasurable v μ ↔ ∀ i, AEStronglyMeasurable (fun x ↦ v x i) μ := by
  classical
  refine ⟨fun hv i ↦ (lp.lipschitzWith_one_eval p i).continuous.comp_aestronglyMeasurable hv,
    fun hv ↦ aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun s x ↦ ∑ i ∈ s, lp.single p i (v x i)) (fun s ↦ ?_)
      (.of_forall fun x ↦ lp.hasSum_single hp (v x))⟩
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    (lp.singleContinuousAddMonoidHom E p i).continuous.comp_aestronglyMeasurable (hv i)

end MeasureTheory
