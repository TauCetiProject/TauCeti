/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# The sign of an integral and the integrals of the positive and negative parts

The integral of an integrable real function `g` is at most zero exactly when the lower integral of
its positive part is at most that of its negative part
(`MeasureTheory.Integrable.integral_nonpos_iff_lintegral_ofReal_le`).
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- An integrable real function has integral at most zero if and only if the integral of its
positive part is at most the integral of its negative part. -/
theorem Integrable.integral_nonpos_iff_lintegral_ofReal_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} (hg : Integrable g μ) :
    ∫ x, g x ∂μ ≤ 0 ↔ ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (-g x) ∂μ := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg, sub_nonpos]
  exact ENNReal.toReal_le_toReal (Integrable.lintegral_lt_top hg).ne
    (Integrable.lintegral_lt_top hg.neg).ne

end MeasureTheory
