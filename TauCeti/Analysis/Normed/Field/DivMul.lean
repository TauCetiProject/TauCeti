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
(`TauCeti.norm_mul_mul_le_iff_mul_le_norm_div`). If both `q u` and `q / u` lie in the open unit
ball, then so does `q` (`TauCeti.norm_lt_one_of_norm_mul_lt_one_of_norm_div_lt_one`).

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

/-- If `u ≠ 0` and both `q u` and `q / u` have norm less than one, then so does `q`: the annulus
`‖q‖ < ‖u‖ < ‖q‖⁻¹` is empty unless `‖q‖ < 1`. -/
theorem norm_lt_one_of_norm_mul_lt_one_of_norm_div_lt_one {q u : K} (hu : u ≠ 0)
    (h : ‖q * u‖ < 1) (h' : ‖q / u‖ < 1) : ‖q‖ < 1 := by
  have e : ‖q‖ ^ 2 = ‖q * u‖ * ‖q / u‖ := by
    rw [norm_mul, norm_div]
    field_simp [norm_ne_zero_iff.mpr hu]
  exact (sq_lt_one_iff₀ (norm_nonneg q)).mp
    (e ▸ (mul_le_of_le_one_right (norm_nonneg _) h'.le).trans_lt h)

end TauCeti
