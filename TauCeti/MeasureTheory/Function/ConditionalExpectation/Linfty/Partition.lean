/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Linfty.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.MeasureTheory.MeasurableSpace.Discrete
public import TauCeti.Algebra.BigOperators.Finset.FiberAverage
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The conditional expectation on `L∞` for a finite partition

On a finite discrete space with counting measure, the σ-algebra pulled back along a map
`q : α → β` is the σ-algebra of the partition of `α` into the fibres of `q`. The conditional
expectation on `L∞` with respect to it averages over each fibre.

## Main declarations

* `TauCeti.measurable_fiberAverage`: the fibre average `Function.fiberAverage q g` is
  measurable for the σ-algebra of the fibres of `q`.
* `TauCeti.condExpLinftyCLM_comap_count_ae_eq_fiberAverage`: on a finite discrete space with
  counting measure, `E[g | q] = fiberAverage q g`.
* `TauCeti.condExpLinftyCLM_comap_count_toLp`: the formula above for the `L∞` class
  `MemLp.of_discrete.toLp f` of a function `f`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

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

variable [MeasurableSpace α] [DiscreteMeasurableSpace α] (𝕜 : Type*) [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedSpace 𝕜 F]

/-- **The conditional expectation for the partition into the fibres of `q`.** On a finite
discrete space with counting measure, the conditional expectation on `L∞` with respect to the
σ-algebra pulled back along `q` averages over each fibre. -/
theorem condExpLinftyCLM_comap_count_ae_eq_fiberAverage
    (g : Lp F ∞ (Measure.count : Measure α)) :
    (condExpLinftyCLM 𝕜 F (MeasurableSpace.le_of_discrete (MeasurableSpace.comap q ⊤))
        Measure.count g : α → F) =ᵐ[Measure.count] fiberAverage q g := by
  have hm : StronglyMeasurable[MeasurableSpace.comap q ⊤] (fiberAverage q g) := by
    borelize F
    exact stronglyMeasurable_iff_measurable_separable.2
      ⟨measurable_fiberAverage q g, (Set.finite_range _).isSeparable⟩
  refine (ae_eq_condExpLinftyCLM_of_forall_setIntegral_eq 𝕜 g
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
    hm.aestronglyMeasurable).symm
  obtain ⟨S, -, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  simp only [setIntegral_count_eq_sum, Finset.sum_indicator_preimage, sum_filter_fiberAverage]

/-- On a finite discrete space with counting measure, the conditional expectation on `L∞` for
the fibres of `q` of the class of `f` is the class of the fibre average of `f`. -/
@[simp]
theorem condExpLinftyCLM_comap_count_toLp (f : α → F) :
    condExpLinftyCLM 𝕜 F (MeasurableSpace.le_of_discrete (MeasurableSpace.comap q ⊤))
        Measure.count (MemLp.of_discrete.toLp f) = MemLp.of_discrete.toLp (fiberAverage q f) := by
  have hf : ⇑(MemLp.of_discrete.toLp f : Lp F ∞ (Measure.count : Measure α)) = f :=
    funext MemLp.of_discrete.toLp_count_apply
  refine Lp.ext ((condExpLinftyCLM_comap_count_ae_eq_fiberAverage q 𝕜 _).trans
    (Measure.ae_count_iff.2 fun x ↦ ?_))
  rw [hf, MemLp.toLp_count_apply]

end Partition

end TauCeti
