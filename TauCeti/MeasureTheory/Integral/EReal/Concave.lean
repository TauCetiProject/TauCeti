/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import TauCeti.Data.EReal.Module
public import TauCeti.MeasureTheory.Integral.EReal.Basic
import TauCeti.MeasureTheory.Integral.EReal.Linear

/-!
# Concavity of integrals of concave extended-real functions

Let `U` be a measurable concave function with values in `[-∞, ∞]`. The integral of `U ∘ X`, in the
extended sense of `MeasureTheory.erealIntegral`, is a concave function of the almost everywhere
measurable function `X`. No integrability is assumed: the integral is `⊥` when the integral of the
negative part of `U ∘ X` is infinite. In particular the functions `X` for which this integral is at
least a given bound form a convex set, by `ConcaveOn.convex_ge`. For a utility `U`, these are the
`X` with a prescribed level of expected utility.

## Main results

* `ConcaveOn.erealIntegral_comp`: the integral of `U ∘ X` is a concave function of `X`.
-/

public section

open MeasureTheory Set
open scoped NNReal

/-- For a measurable concave function `U` with values in `[-∞, ∞]`, the extended integral of `U ∘ X`
is a concave function of the almost everywhere measurable function `X`. -/
theorem ConcaveOn.erealIntegral_comp {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    [AddCommMonoid E] [SMul ℝ≥0 E] [MeasurableAdd₂ E] [MeasurableConstSMul ℝ≥0 E]
    {U : E → EReal} (hU : ConcaveOn ℝ≥0 univ U) (hU_meas : Measurable U) (μ : Measure α) :
    ConcaveOn ℝ≥0 {X : α → E | AEMeasurable X μ} fun X ↦ erealIntegral μ fun x ↦ U (X x) := by
  refine ⟨fun X hX Y hY a b _ _ _ ↦ (hX.const_smul a).add (hY.const_smul b),
    fun X hX Y hY a b _ _ hab ↦ ?_⟩
  have key : erealIntegral μ (fun x ↦ a • U (X x) + b • U (Y x)) ≤
      erealIntegral μ fun x ↦ U ((a • X + b • Y) x) :=
    erealIntegral_mono fun x ↦ hU.2 (mem_univ _) (mem_univ _) zero_le zero_le hab
  have hsmul (c : ℝ≥0) (Z : α → E) :
      erealIntegral μ (fun x ↦ c • U (Z x)) = c • erealIntegral μ fun x ↦ U (Z x) := by
    simpa only [EReal.nnreal_smul_def] using erealIntegral_coe_mul_of_nonneg c.coe_nonneg _
  have hmeas {Z : α → E} (hZ : AEMeasurable Z μ) (c : ℝ≥0) :
      AEMeasurable (fun x ↦ c • U (Z x)) μ := by
    simp only [EReal.nnreal_smul_def]
    exact (hU_meas.comp_aemeasurable hZ).const_mul _
  by_cases hX_bot : a • erealIntegral μ (fun x ↦ U (X x)) = ⊥
  · simp [hX_bot]
  by_cases hY_bot : b • erealIntegral μ (fun x ↦ U (Y x)) = ⊥
  · simp [hY_bot]
  rw [← hsmul] at hX_bot hY_bot
  rwa [erealIntegral_add_of_ne_bot (hmeas hX a) (hmeas hY b) hX_bot hY_bot, hsmul, hsmul] at key
