/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Finite measures on a product are determined by products of test functions

Mathlib's `MeasureTheory.Measure.ext_prod` says that a finite measure on `α × β` is determined by
its values on rectangles. This file records the form with integrals of products `f x * g y` of
bounded measurable functions. For topological spaces, Mathlib's
`Measure.ext_of_integral_mul_boundedContinuousFunction` needs only bounded continuous functions; the
spaces here are arbitrary measurable spaces.

## Main results

* `MeasureTheory.Measure.ext_of_integral_mul`: two finite measures on `α × β` are equal if they give
  the same integral to `f x * g y` for all bounded measurable `f` and `g`.
-/

public section

namespace MeasureTheory.Measure

/-- A finite measure on `α × β` is determined by the integrals of `f x * g y`, for `f` and `g`
bounded measurable real functions. -/
theorem ext_of_integral_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure (α × β)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (f : α → ℝ) (g : β → ℝ), Measurable f → (∃ C, ∀ x, |f x| ≤ C) → Measurable g →
      (∃ C, ∀ y, |g y| ≤ C) → ∫ p, f p.1 * g p.2 ∂μ = ∫ p, f p.1 * g p.2 ∂ν) :
    μ = ν := by
  refine ext_prod fun {s t} hs ht ↦ ?_
  have hreal (m : Measure (α × β)) :
      ∫ p, s.indicator (1 : α → ℝ) p.1 * t.indicator (1 : β → ℝ) p.2 ∂m = m.real (s ×ˢ t) := by
    rw [← integral_indicator_one (hs.prod ht)]
    exact integral_congr_ae (ae_of_all _ fun p ↦ (Set.indicator_prod_one ..).symm)
  rw [← measureReal_eq_measureReal_iff, ← hreal μ, ← hreal ν]
  exact h _ _ (measurable_one.indicator hs) ⟨1, fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]⟩
    (measurable_one.indicator ht) ⟨1, fun y ↦ by by_cases hy : y ∈ t <;> simp [hy]⟩

end MeasureTheory.Measure
