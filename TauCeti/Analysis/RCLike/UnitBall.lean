/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic

/-!
# The open unit ball of `ℝ` or `ℂ`

For a scalar `γ` of norm less than one in `ℝ` or `ℂ`, the factor `1 - conj γ * γ = 1 - ‖γ‖²`,
which appears in Möbius maps of the unit disc and in the Schur algorithm, is nonzero. The
complex counterpart for two points, `1 - conj w * z ≠ 0`, is
`TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one`.

## Main results

* `RCLike.one_sub_conj_mul_self_ne_zero_of_norm_lt_one`: `1 - conj γ * γ ≠ 0` for `‖γ‖ < 1`.
-/

public section

namespace RCLike

variable {K : Type*} [RCLike K]

/-- For `‖γ‖ < 1`, the factor `1 - conj γ * γ = 1 - ‖γ‖²` is nonzero. -/
theorem one_sub_conj_mul_self_ne_zero_of_norm_lt_one {γ : K} (hγ : ‖γ‖ < 1) :
    1 - starRingEnd K γ * γ ≠ 0 := by
  rw [RCLike.conj_mul]
  exact_mod_cast (sub_pos.mpr (pow_lt_one₀ (norm_nonneg γ) hγ two_ne_zero)).ne'

end RCLike
