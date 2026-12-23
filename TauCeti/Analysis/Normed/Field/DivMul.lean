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

A nonzero factor moves across a norm bound: `‖x * r‖ * a ≤ ‖y‖ ↔ ‖x‖ * a ≤ ‖y / r‖` for `r ≠ 0`
(`TauCeti.norm_mul_mul_le_iff_mul_le_norm_div`).

## Attribution

`TauCeti.norm_mul_mul_le_iff_mul_le_norm_div` is adapted from `New.norm_map_mul_le_iff_le_div` in
`src/New/OneLift/HeckeValues/TwistedValueHeights.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There the elements are images under a ring homomorphism
`ι`; here they are elements of the normed division ring itself, and the source's statement is the
case `x = ι V`, `r = ι ρ`.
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

/-- A nonzero factor `r` moves across a norm bound: `‖x * r‖ * a ≤ ‖y‖` exactly when
`‖x‖ * a ≤ ‖y / r‖`. -/
theorem norm_mul_mul_le_iff_mul_le_norm_div {x y r : K} {a : ℝ} (hr : r ≠ 0) :
    ‖x * r‖ * a ≤ ‖y‖ ↔ ‖x‖ * a ≤ ‖y / r‖ := by
  rw [norm_mul, norm_div, le_div_iff₀ (norm_pos_iff.2 hr), mul_right_comm]

end TauCeti
