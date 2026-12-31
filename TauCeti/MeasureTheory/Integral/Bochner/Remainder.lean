/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The integral off a set which carries almost all of it

If a nonnegative function `f` is integrable on `s`, and its integral over a part `t` of `s` is
within `δ` of its integral over `s`, then its integral over every measurable part of `s` disjoint
from `t` is less than `δ`. The conclusion is stated for the Lebesgue integral of
`ENNReal.ofReal ∘ f`. For an energy density this says that no more than `δ` of the energy lies
outside a region which carries all of it up to `δ`.

## Main results

* `MeasureTheory.IntegrableOn.setLIntegral_ofReal_lt_of_setIntegral_lt_add`: the bound above.
-/

public section

open Set

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} {s t t' : Set α} {δ : ℝ}

/-- Let `f` be integrable and almost everywhere nonnegative on `s`, and let `t` and `t'` be disjoint
parts of `s`, with `t'` measurable. If the integral of `f` over `s` exceeds that over `t` by less
than `δ`, then the Lebesgue integral of `f` over `t'` is less than `δ`. -/
theorem IntegrableOn.setLIntegral_ofReal_lt_of_setIntegral_lt_add (hf : IntegrableOn f s μ)
    (hf₀ : 0 ≤ᵐ[μ.restrict s] f) (ht : t ⊆ s) (ht' : t' ⊆ s) (htm : MeasurableSet t')
    (hd : Disjoint t t') (h : ∫ x in s, f x ∂μ < ∫ x in t, f x ∂μ + δ) :
    ∫⁻ x in t', ENNReal.ofReal (f x) ∂μ < ENNReal.ofReal δ := by
  have hf₀' : 0 ≤ᵐ[μ.restrict t'] f := ae_restrict_of_ae_restrict_of_subset ht' hf₀
  have hle := setIntegral_mono_set hf hf₀ (union_subset ht ht').eventuallySubset
  rw [setIntegral_union hd htm (hf.mono_set ht) (hf.mono_set ht')] at hle
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.mono_set ht') hf₀',
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (integral_nonneg_of_ae hf₀')]
  linarith

end MeasureTheory
