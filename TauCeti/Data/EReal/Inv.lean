/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Basic.ENNReal.Inv

/-!
# Inverses of nonnegative numbers in the extended real numbers

The inverses in `[0, ∞]` of positive real numbers, and their differences, are real numbers. This
file computes a difference of two such inverses as an extended real number
(`EReal.coe_ennreal_inv_ofReal_sub_inv_ofReal`).
-/

public section

open scoped ENNReal

namespace EReal

/-- For real numbers `0 < a ≤ b`, the difference `a⁻¹ - b⁻¹` computed in `[0, ∞]` is the real number
`a⁻¹ - b⁻¹`. For `b < a` the difference in `[0, ∞]` is `0`. -/
theorem coe_ennreal_inv_ofReal_sub_inv_ofReal {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (((ENNReal.ofReal a)⁻¹ - (ENNReal.ofReal b)⁻¹ : ℝ≥0∞) : EReal) = ((a⁻¹ - b⁻¹ : ℝ) : EReal) := by
  have hb : 0 < b := ha.trans_le hab
  rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_inv_of_pos hb,
    ← ENNReal.ofReal_sub _ (inv_pos.2 hb).le, coe_ennreal_ofReal,
    max_eq_left (sub_nonneg.2 (inv_anti₀ ha hab))]

end EReal
