/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Almost everywhere measurable functions of the first coordinate

A function `f` of the first coordinate that is almost everywhere strongly measurable for a finite
measure `ρ` on `α × Ω` is almost everywhere strongly measurable for the first marginal of `ρ`, if
`Ω` is a standard Borel space. For a product measure this is Mathlib's
`MeasureTheory.AEStronglyMeasurable.comp_fst_iff`. In general, let `g` be a strongly measurable
version of `(a, b) ↦ f a`. By disintegration, for almost every `a` the function `g (a, ·)` is almost
everywhere equal to the constant `f a`, so `f a` is its integral, which is measurable in `a`.

## Main results

* `MeasureTheory.aestronglyMeasurable_comp_fst_iff`: `(a, b) ↦ f a` is almost everywhere
  strongly measurable for `ρ` exactly when `f` is for `ρ.fst`.
-/

public section

open ProbabilityTheory

namespace MeasureTheory

/-- For a finite measure `ρ` on `α × Ω` with `Ω` standard Borel, the function `(a, b) ↦ f a` is
almost everywhere strongly measurable for `ρ` exactly when `f` is for the first marginal of `ρ`. -/
theorem aestronglyMeasurable_comp_fst_iff {α Ω E : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ρ : Measure (α × Ω)} [IsFiniteMeasure ρ] {f : α → E} :
    AEStronglyMeasurable (fun p ↦ f p.1) ρ ↔ AEStronglyMeasurable f ρ.fst := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.comp_measurable measurable_fst⟩
  cases isEmpty_or_nonempty Ω
  · simp [ρ.eq_zero_of_isEmpty]
  refine ⟨fun a ↦ ∫ b, hf.mk _ (a, b) ∂ρ.condKernel a,
    hf.stronglyMeasurable_mk.integral_kernel_prod_right', ?_⟩
  have h : ∀ᵐ p ∂(ρ.fst ⊗ₘ ρ.condKernel), f p.1 = hf.mk _ p := by
    rw [ρ.disintegrate ρ.condKernel]
    exact hf.ae_eq_mk
  filter_upwards [Measure.ae_ae_of_ae_compProd h] with a ha
  rw [← integral_congr_ae ha]
  simp

end MeasureTheory
