/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.NNReal.Basic

/-!
# Coercion and order lemmas for `Real.toNNReal`

Basic lemmas relating `Real.toNNReal` to addition and order on `ℝ≥0` and `ℝ`:

* `Real.toNNReal_coe_add`: `((a : ℝ) + v).toNNReal = a + v.toNNReal` for `0 ≤ v`.
* `Real.add_toNNReal_lt_iff`: `a + v.toNNReal < b ↔ (a : ℝ) + v < b` for `0 ≤ v`.
* `Real.le_add_toNNReal_iff`: `b ≤ a + v.toNNReal ↔ (b : ℝ) ≤ a + v` for `0 ≤ v`.
-/

public section

open scoped NNReal

namespace Real

/-- For `a : ℝ≥0` and `0 ≤ v`, `((a : ℝ) + v).toNNReal = a + v.toNNReal`. -/
theorem toNNReal_coe_add (a : ℝ≥0) {v : ℝ} (hv : 0 ≤ v) :
    ((a : ℝ) + v).toNNReal = a + v.toNNReal := by
  rw [Real.toNNReal_add a.coe_nonneg hv, Real.toNNReal_coe]

/-- For `a b : ℝ≥0` and `0 ≤ v`, `a + v.toNNReal < b ↔ (a : ℝ) + v < b`. -/
theorem add_toNNReal_lt_iff {a b : ℝ≥0} {v : ℝ} (hv : 0 ≤ v) :
    a + v.toNNReal < b ↔ (a : ℝ) + v < b := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_add, Real.coe_toNNReal v hv]

/-- For `a b : ℝ≥0` and `0 ≤ v`, `b ≤ a + v.toNNReal ↔ (b : ℝ) ≤ a + v`. -/
theorem le_add_toNNReal_iff {a b : ℝ≥0} {v : ℝ} (hv : 0 ≤ v) :
    b ≤ a + v.toNNReal ↔ (b : ℝ) ≤ a + v := by
  rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal v hv]

end Real
