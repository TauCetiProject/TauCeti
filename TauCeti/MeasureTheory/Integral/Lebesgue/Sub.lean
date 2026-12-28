/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# The Lebesgue integral of a truncated difference

For functions `f g : α → ℝ≥0∞`, the truncated difference `f - g` vanishes where `f ≤ g`. So its
integral is the difference of the integrals of `f` and `g` over the set `{g < f}`. The statement is
written as a sum, and then needs no finiteness. Mathlib's `MeasureTheory.lintegral_sub` is the case
`g ≤ f`.

## Main results

* `MeasureTheory.lintegral_tsub_add_setLIntegral_setOf_lt`:
  `∫⁻ (f - g) dμ + ∫⁻_{g < f} g dμ = ∫⁻_{g < f} f dμ`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞}

/-- The integral of the truncated difference `f - g`, plus the integral of `g` over `{g < f}`, is
the integral of `f` over `{g < f}`. -/
theorem lintegral_tsub_add_setLIntegral_setOf_lt (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, f x - g x ∂μ + ∫⁻ x in {x | g x < f x}, g x ∂μ = ∫⁻ x in {x | g x < f x}, f x ∂μ := by
  have hsupp : (fun x ↦ f x - g x).support ⊆ {x | g x < f x} := fun x hx ↦
    lt_of_not_ge fun h ↦ hx (tsub_eq_zero_of_le h)
  rw [← setLIntegral_eq_of_support_subset hsupp, ← lintegral_add_right _ hg]
  exact setLIntegral_congr_fun (measurableSet_lt hg hf) fun x (hx : g x < f x) ↦
    tsub_add_cancel_of_le hx.le

end MeasureTheory
