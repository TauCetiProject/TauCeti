/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moving polynomial decay from one distance to another

If `r`, `a` and `d` are the distances between three points, up to a factor `C` in the triangle
inequality `d ≤ C * (r + a)`, then decay `(1 + r) ^ (-N)` in the distance `r` gives decay
`(1 + d) ^ (-N)` in the distance `d`, with a factor that grows like `(1 + a) ^ N`
(`TauCeti.inv_one_add_pow_le_pow_mul_inv_one_add_pow_mul`).
-/

public section

namespace TauCeti

/-- Decay in `r` gives decay in `d ≤ C * (r + a)`, with a factor growing in `a`: for nonnegative
`a`, `r`, `d` and `1 ≤ C`, `(1 + r) ^ (-N) ≤ C ^ N * (1 + d) ^ (-N) * (1 + a) ^ N`. -/
theorem inv_one_add_pow_le_pow_mul_inv_one_add_pow_mul {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {C a r d : α} (N : ℕ) (hC : 1 ≤ C) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hd : 0 ≤ d) (h : d ≤ C * (r + a)) :
    ((1 + r) ^ N)⁻¹ ≤ C ^ N * ((1 + d) ^ N)⁻¹ * (1 + a) ^ N := by
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hle : 1 + d ≤ C * ((1 + r) * (1 + a)) := by
    linarith [mul_nonneg hC₀.le (mul_nonneg hr ha),
      (by ring : C * ((1 + r) * (1 + a)) = C + C * (r + a) + C * (r * a))]
  have hpow := pow_le_pow_left₀ (by positivity) hle N
  rw [mul_pow, mul_pow] at hpow
  have hD : 0 < (1 + d) ^ N := by positivity
  rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
  calc 1 = (1 + d) ^ N * ((1 + d) ^ N)⁻¹ := (mul_inv_cancel₀ hD.ne').symm
    _ ≤ C ^ N * ((1 + r) ^ N * (1 + a) ^ N) * ((1 + d) ^ N)⁻¹ :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by ring

end TauCeti
