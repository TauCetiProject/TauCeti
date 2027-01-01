/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import TauCeti.Analysis.Convex.SupportFunction

/-!
# Integrability of real support functions

For a bounded set, the support function grows at most linearly in the norm of its argument.
It is therefore integrable on integrable random vectors, which lets us compare expectations
in Gaussian width estimates.
-/

public section

open MeasureTheory

/-- The support function of a bounded set evaluated at an integrable vector is integrable. -/
theorem MeasureTheory.Integrable.realSupportFunction {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Ω → E} {K : Set E} (hX : Integrable X μ) (hK : Bornology.IsBounded K) :
    Integrable (K.realSupportFunction ∘ X) μ := by
  obtain ⟨R, hR0, hR⟩ := hK.subset_closedBall_lt 0 0
  have hnorm : Integrable (fun ω ↦ ‖X ω‖) μ :=
    hX.mono_eNorm hX.aestronglyMeasurable.norm (ae_of_all _ fun ω ↦ by simp)
  refine (hnorm.const_mul R).mono'
    ((Set.continuous_realSupportFunction hK).comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  simpa using Set.abs_realSupportFunction_sub_le_of_subset_closedBall hR hR0.le (X ω) 0
