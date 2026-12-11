/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# `Lᵖ` seminorms of essentially bounded functions

A function bounded almost everywhere by a constant `c` has its `Lᵠ` seminorm controlled by its
`L¹` seminorm for every `1 ≤ q < ∞`: since `‖f‖ ^ q ≤ c ^ (q - 1) ‖f‖` pointwise,

`‖f‖_q ^ q ≤ c ^ (q - 1) ‖f‖₁`.

This is the elementary interpolation between `L¹` and `L^∞` used to pass from the bounded part of
a Calderón–Zygmund or Gundy decomposition, which is controlled in `L¹` and in `L^∞`, to an `Lᵠ`
estimate.

## Main declarations

* `TauCeti.eLpNorm_ofReal_rpow_le_mul_eLpNorm_one_of_ae_eNorm_le`: for `‖f‖ₑ ≤ c` almost
  everywhere and `1 ≤ q`, `‖f‖_q ^ q ≤ c ^ (q - 1) ‖f‖₁`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε] [ENorm ε]
  {μ : Measure α} {f : α → ε}

/-- **`L¹`–`L^∞` interpolation.** If `‖f‖ₑ ≤ c` almost everywhere, then for every real `q ≥ 1`
the `q`-th power of the `Lᵠ` seminorm of `f` is at most `c ^ (q - 1)` times its `L¹` seminorm. -/
theorem eLpNorm_ofReal_rpow_le_mul_eLpNorm_one_of_ae_eNorm_le (hf : AEStronglyMeasurable f μ)
    {c : ℝ≥0} (hfc : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ c) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm f (ENNReal.ofReal q) μ ^ q ≤ (c : ℝ≥0∞) ^ (q - 1) * eLpNorm f 1 μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hq1 : 0 ≤ q - 1 := sub_nonneg.2 hq
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hq0.le, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hq0,
    eLpNorm_one_eq_lintegral_eNorm hf,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq1 ENNReal.coe_ne_top)]
  refine lintegral_mono_ae ?_
  filter_upwards [hfc] with x hx
  calc ‖f x‖ₑ ^ q = ‖f x‖ₑ ^ (q - 1) * ‖f x‖ₑ := by
        conv_lhs => rw [show q = (q - 1) + 1 by ring]
        rw [ENNReal.rpow_add_of_nonneg _ _ hq1 zero_le_one, ENNReal.rpow_one]
    _ ≤ (c : ℝ≥0∞) ^ (q - 1) * ‖f x‖ₑ := by gcongr

end TauCeti
