/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Dividing and multiplying back by the same element in a normed division ring

In a division ring `x / p * p` is `x` when `p ≠ 0` and `0` when `p = 0`, since `x / 0 = 0`. Hence
neither multiplying back nor clearing `x` with it enlarges the norm, whatever `p` is:

* `TauCeti.norm_div_mul_norm_le`: `‖x / p‖ * ‖p‖ ≤ ‖x‖`;
* `TauCeti.norm_sub_div_mul_self_le`: `‖x - x / p * p‖ ≤ ‖x‖`.
-/

public section

namespace TauCeti

variable {K : Type*} [NormedDivisionRing K]

/-- Multiplying a quotient back by its divisor does not enlarge the norm: `‖x / p‖ * ‖p‖ ≤ ‖x‖`,
with equality for `p ≠ 0` and left side `0` for `p = 0`. -/
theorem norm_div_mul_norm_le (x p : K) : ‖x / p‖ * ‖p‖ ≤ ‖x‖ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [← norm_mul, div_mul_cancel₀ _ hp]

/-- Clearing `x` with the quotient by any `p` does not enlarge it: `‖x - x / p * p‖ ≤ ‖x‖`, the
left side being `0` for `p ≠ 0` and `‖x‖` for `p = 0`. -/
theorem norm_sub_div_mul_self_le (x p : K) : ‖x - x / p * p‖ ≤ ‖x‖ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · simp [div_mul_cancel₀ _ hp]

end TauCeti
