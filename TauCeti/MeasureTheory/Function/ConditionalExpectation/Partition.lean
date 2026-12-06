/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.Algebra.BigOperators.Finset.Fiber.Average
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.MeasurableSpace.Discrete

/-!
# The conditional expectation for a finite partition

On a finite discrete space with counting measure, the σ-algebra pulled back along a map
`q : α → β` is the σ-algebra of the partition of `α` into the fibres of `q`. The conditional
expectation with respect to it averages over each fibre.

## Main declarations

* `TauCeti.measurable_fiberAverage`: the fibre average `Function.fiberAverage q g` is
  measurable for the σ-algebra of the fibres of `q`.
* `TauCeti.condExp_comap_count`: on a finite discrete space with counting measure, the
  conditional expectation `μ[g | comap q ⊤]` of any function `g` is `fiberAverage q g`.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

section Partition

variable {α β E : Type*} [Fintype α] [DecidableEq β] [AddCommGroup E] [Module ℝ E]
  (q : α → β)

open Function

/-- The fibre average of `g` is measurable for the σ-algebra of the fibres of `q`. -/
theorem measurable_fiberAverage [MeasurableSpace E] (g : α → E) :
    Measurable[MeasurableSpace.comap q ⊤] (fiberAverage q g) := by
  rw [fiberAverage_eq_comp]
  exact measurable_from_top.comp (comap_measurable q)

variable [MeasurableSpace α] [DiscreteMeasurableSpace α]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The conditional expectation for the partition into the fibres of `q`.** On a finite
discrete space with counting measure, the conditional expectation with respect to the σ-algebra
pulled back along `q` averages over each fibre. -/
@[simp]
theorem condExp_comap_count (g : α → F) :
    (Measure.count : Measure α)[g | MeasurableSpace.comap q ⊤] = fiberAverage q g := by
  have hm : StronglyMeasurable[MeasurableSpace.comap q ⊤] (fiberAverage q g) := by
    borelize F
    exact stronglyMeasurable_iff_measurable_separable.2
      ⟨measurable_fiberAverage q g, (Set.finite_range _).isSeparable⟩
  refine funext (Measure.ae_count_iff.1 (ae_eq_condExp_of_forall_setIntegral_eq
    (MeasurableSpace.le_of_discrete _) Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
    hm.aestronglyMeasurable).symm)
  obtain ⟨S, -, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  simp only [setIntegral_count_eq_sum, Finset.sum_indicator_preimage, sum_filter_fiberAverage]

end Partition

end TauCeti
