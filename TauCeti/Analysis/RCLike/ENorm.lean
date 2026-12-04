/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic

/-!
# Extended norms of real scalars in `RCLike` fields

* `RCLike.eNorm_ofReal_inv_toReal`: for a nonzero `a : ℝ≥0∞`, the scalar `a.toReal⁻¹` of an
  `RCLike` field has extended norm `a⁻¹`. This is the factor that rescales an element of finite
  nonzero extended norm `a` to extended norm `1`.
-/

public section

open scoped ENNReal

namespace RCLike

variable {K : Type*} [RCLike K]

/-- For a nonzero `a : ℝ≥0∞`, the scalar `a.toReal⁻¹` has extended norm `a⁻¹`; at `a = ∞` both
sides vanish. -/
theorem eNorm_ofReal_inv_toReal {a : ℝ≥0∞} (h₀ : a ≠ 0) : ‖((a.toReal⁻¹ : ℝ) : K)‖ₑ = a⁻¹ := by
  rw [← ENNReal.toReal_inv, ← ofReal_norm, norm_ofReal, ← Real.norm_eq_abs, ofReal_norm,
    Real.eNorm_toReal (ENNReal.inv_ne_top.2 h₀)]

end RCLike
