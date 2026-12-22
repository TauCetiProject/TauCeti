/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.NullMeasurable

/-!
# Almost-everywhere inclusion of sets through measures

A set `a` is almost contained in `b` when `a \ b` is null (`MeasureTheory.ae_subset`). When `a` has
finite measure and `b` is null measurable, this is a statement about measures alone: `a` is almost
contained in `b` exactly when `a ∩ b` has the measure of `a`.

## Main declarations

* `TauCeti.ae_subset_iff_measure_inter_eq`: for `a` of finite measure and null measurable `b`,
  `a ≤ᵐ[μ] b ↔ μ (a ∩ b) = μ a`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- A set `a` of finite measure is almost contained in a null measurable set `b` exactly when
`a ∩ b` has the measure of `a`. -/
theorem ae_subset_iff_measure_inter_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : Set α} (hb : NullMeasurableSet b μ) (ha : μ a ≠ ∞) :
    a ≤ᵐ[μ] b ↔ μ (a ∩ b) = μ a := by
  have h := measure_inter_add_sdiff₀ a hb
  rw [ae_subset]
  refine ⟨fun h0 ↦ by rw [h0, add_zero] at h; exact h, fun h' ↦ ?_⟩
  rw [h'] at h
  exact (ENNReal.add_right_inj ha).1 (h.trans (add_zero _).symm)

end TauCeti
