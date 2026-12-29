/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic

/-!
# Division by a conjugate

`RCLike.div_conj_eq_mul_div_norm_sq` expresses division by a conjugate using a real denominator.
This gives a norm-based form of rational expressions over an `RCLike` field.
-/

public section

namespace RCLike

open ComplexConjugate

variable {K : Type*} [RCLike K]

/-- Dividing by `conj w` is multiplying by `w / ‖w‖ ^ 2`, including at `w = 0`. -/
theorem div_conj_eq_mul_div_norm_sq (c w : K) : c / conj w = c * w / (‖w‖ : K) ^ 2 := by
  by_cases hw : w = 0
  · simp [hw]
  · rw [← RCLike.mul_conj]
    field_simp

end RCLike
