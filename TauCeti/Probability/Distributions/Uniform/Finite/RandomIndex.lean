/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.UniformOn
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Averaging over an independent uniform index

Let `h i` be a finite family of integrable functions on a measure space `(Ω, μ)`, and choose the
index `I` uniformly at random, independently of the point `ω`. On the product of `μ` with the
uniform law on the index type, the function `(ω, I) ↦ h I ω` is integrable, and its integral is the
average of the integrals of the `h i`.

## Main results

* `TauCeti.Probability.integrable_eval_prod_uniformOn_univ`: the function `(ω, I) ↦ h I ω` is
  integrable.
* `TauCeti.Probability.integral_eval_prod_uniformOn_univ`: its integral is `n⁻¹ ∑ᵢ ∫ h i`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [NormedAddCommGroup E] {h : ι → Ω → E}

/-- A member of a finite family of integrable functions, chosen by an independent uniform index, is
integrable. -/
theorem integrable_eval_prod_uniformOn_univ [Finite ι] (hint : ∀ i, Integrable (h i) μ) :
    Integrable (fun z : Ω × ι ↦ h z.2 z.1) (μ.prod (uniformOn (Set.univ : Set ι))) :=
  memLp_one_iff_integrable.1 (memLp_eval_of_finite (h := fun i z ↦ h i z.1)
    measurable_snd.aemeasurable fun i ↦ memLp_one_iff_integrable.2 ((hint i).comp_fst _))

/-- The integral of `h I` for an independent uniform index `I` is the average of the integrals of
the `h i`. -/
theorem integral_eval_prod_uniformOn_univ [SFinite μ] [Fintype ι] [NormedSpace ℝ E]
    (hint : ∀ i, Integrable (h i) μ) :
    ∫ z, h z.2 z.1 ∂μ.prod (uniformOn (Set.univ : Set ι)) =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i, ∫ ω, h i ω ∂μ := by
  by_cases hE : CompleteSpace E
  · rw [integral_prod_symm _ (integrable_eval_prod_uniformOn_univ hint), integral_uniformOn_univ]
  · simp [integral_of_not_completeSpace hE]

end TauCeti.Probability
