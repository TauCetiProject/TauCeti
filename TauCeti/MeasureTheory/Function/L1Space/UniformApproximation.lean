/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrability from uniform approximation

For a finite measure, a function that can be approximated almost everywhere to within every
`ε > 0` by integrable functions is integrable.

## Main results

* `MeasureTheory.integrable_of_forall_exists_norm_sub_le`: if for every `ε > 0` there is an
  integrable `g` with `‖f t - g t‖ ≤ ε` for almost every `t`, then `f` is integrable.
-/

public section

open Filter Topology

namespace MeasureTheory

/-- For a finite measure, a function that is approximated almost everywhere to within every
`ε > 0` by integrable functions is integrable. -/
theorem integrable_of_forall_exists_norm_sub_le {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} [IsFiniteMeasure μ] {f : X → E}
    (h : ∀ ε > 0, ∃ g : X → E, Integrable g μ ∧ ∀ᵐ t ∂μ, ‖f t - g t‖ ≤ ε) : Integrable f μ := by
  choose g hg hfg using fun k : ℕ ↦ h (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun k ↦ g k t) atTop (𝓝 (f t)) := by
    filter_upwards [ae_all_iff.2 hfg] with t ht
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_sub_rev]
    exact ht k
  refine ((hg 0).norm.add (integrable_const (1 : ℝ))).mono'
    (aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hg k).aestronglyMeasurable) hlim) ?_
  filter_upwards [hfg 0] with t ht
  have := norm_le_norm_add_norm_sub' (f t) (g 0 t)
  simp only [Nat.cast_zero, zero_add, div_one] at ht
  simpa only [Pi.add_apply] using this.trans (add_le_add_right ht _)

end MeasureTheory
