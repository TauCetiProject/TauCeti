/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Order.PartialSups
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Strong measurability of suprema

The running supremum `partialSups f n = f₀ ⊔ ⋯ ⊔ fₙ` of (a.e.) strongly measurable functions with
values in a topological semilattice with continuous supremum is (a.e.) strongly measurable. This is
the strong-measurability analogue of `Finset.measurable_range_sup'`.

The supremum of countably many functions with values in `[0, ∞]` that are finitely strongly
measurable, that is, strongly measurable with σ-finite support, is finitely strongly measurable.

## Main results

* `TauCeti.stronglyMeasurable_partialSups`: running suprema of strongly measurable functions.
* `TauCeti.aestronglyMeasurable_partialSups`: running suprema of a.e. strongly measurable
  functions.
* `MeasureTheory.FinStronglyMeasurable.iSup`: suprema of countably many finitely strongly measurable
  functions with values in `[0, ∞]`.
-/

public section

open MeasureTheory
open scoped ENNReal

/-- The pointwise supremum of countably many finitely strongly measurable functions with values in
`[0, ∞]` is finitely strongly measurable. -/
theorem MeasureTheory.FinStronglyMeasurable.iSup {α ι : Type*} [Countable ι]
    {_ : MeasurableSpace α} {μ : Measure α} {f : ι → α → ℝ≥0∞}
    (hf : ∀ i, FinStronglyMeasurable (f i) μ) : FinStronglyMeasurable (fun x ↦ ⨆ i, f i x) μ := by
  choose t ht hft hσ using fun i ↦ (hf i).exists_set_sigmaFinite
  refine (Measurable.iSup fun i ↦ (hf i).measurable).stronglyMeasurable
    |>.finStronglyMeasurable_of_set_sigmaFinite (.iUnion ht) (fun x hx ↦ ?_) inferInstance
  exact ENNReal.iSup_eq_zero.2 fun i ↦ hft i x fun h ↦ hx (Set.mem_iUnion_of_mem i h)

namespace TauCeti

variable {α β ι : Type*} [TopologicalSpace β] [SemilatticeSup β] [ContinuousSup β] [Preorder ι]
  [LocallyFiniteOrderBot ι] {f : ι → α → β} {n : ι}

/-- The running supremum of strongly measurable functions is strongly measurable. -/
theorem stronglyMeasurable_partialSups {_ : MeasurableSpace α}
    (hf : ∀ j ≤ n, StronglyMeasurable (f j)) : StronglyMeasurable (partialSups f n) := by
  rw [partialSups_apply]
  exact Finset.sup'_induction _ _ (fun _ h₁ _ h₂ ↦ h₁.sup h₂) fun j hj ↦
    hf j (Finset.mem_Iic.1 hj)

/-- The running supremum of a.e. strongly measurable functions is a.e. strongly measurable. -/
theorem aestronglyMeasurable_partialSups {_ : MeasurableSpace α} {μ : Measure α}
    (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ) : AEStronglyMeasurable (partialSups f n) μ := by
  rw [partialSups_apply]
  exact Finset.sup'_induction _ _ (p := fun g ↦ AEStronglyMeasurable g μ)
    (fun _ h₁ _ h₂ ↦ h₁.sup h₂) fun j hj ↦ hf j (Finset.mem_Iic.1 hj)

end TauCeti
