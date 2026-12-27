/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.LinearCombination

/-!
# Logarithmic decay at exponentially large arguments

Decay faster than every inverse power of the logarithm becomes power decay at all arguments
whose logarithms are bounded below by a positive power of the reference scale, even with a
fixed additive loss in that lower bound.
-/

public section

open Filter Real

namespace TauCeti

/-- A lower bound on `log y` with a unit rounding error costs a factor `2 ^ B`.
This preserves the full power `-δ * B` of the initial scale. -/
theorem eventually_abs_le_two_pow_mul_rpow_of_log_rpow_decay {f : ℝ → ℝ} {B : ℕ}
    {δ : ℝ} (hδ : 0 < δ) (hf : ∀ᶠ y : ℝ in atTop, |f y| ≤ log y ^ (-(B : ℝ))) :
    ∀ᶠ x : ℝ in atTop, ∀ y > 0, x ^ δ - 1 ≤ log y →
      |f y| ≤ 2 ^ B * x ^ (-δ * (B : ℝ)) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp hf
  have hpos : 0 < max A 1 := zero_lt_one.trans_le (le_max_right ..)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop hδ).eventually_ge_atTop (log (max A 1) + 1),
    (tendsto_rpow_atTop hδ).eventually_ge_atTop 2] with x hx hxA hx₂
  intro y hy hxy
  have hAy : max A 1 ≤ y := (log_le_log_iff hpos hy).mp (by linarith only [hxA, hxy])
  have hlog : x ^ δ / 2 ≤ log y := by linarith only [hx₂, hxy]
  calc
    |f y| ≤ log y ^ (-(B : ℝ)) := hA y ((le_max_left ..).trans hAy)
    _ ≤ (x ^ δ / 2) ^ (-(B : ℝ)) :=
      rpow_le_rpow_of_nonpos (by positivity) hlog (neg_nonpos.mpr (Nat.cast_nonneg B))
    _ = _ := by
      rw [div_rpow (by positivity) (by norm_num), ← rpow_mul hx.le, mul_neg, ← neg_mul,
        rpow_neg (by norm_num : (0 : ℝ) ≤ 2), rpow_natCast, div_inv_eq_mul, mul_comm]

/-- The weighted error is eventually below any positive multiple of `x ^ r`
as soon as `-δ B + max α 0 < r`. The same threshold works for all allowed
arguments and weights, including weights of either sign. -/
theorem eventually_abs_add_mul_abs_le_mul_rpow_of_log_rpow_decay {f g : ℝ → ℝ} {B : ℕ}
    {δ α r c : ℝ} (hδ : 0 < δ) (hBr : -δ * (B : ℝ) + max α 0 < r) (hc : 0 < c)
    (hf : ∀ᶠ y : ℝ in atTop, |f y| ≤ log y ^ (-(B : ℝ)))
    (hg : ∀ᶠ y : ℝ in atTop, |g y| ≤ log y ^ (-(B : ℝ))) :
    ∀ᶠ x : ℝ in atTop, ∀ y > 0, x ^ δ - 1 ≤ log y → ∀ L ≤ x ^ α + 1,
      |f y| + L * |g y| ≤ c * x ^ r := by
  let s := -δ * (B : ℝ)
  let a := max α 0
  have hgap : 0 < r - (s + a) := sub_pos.mpr hBr
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hgap).eventually_ge_atTop (3 * 2 ^ B / c),
    eventually_abs_le_two_pow_mul_rpow_of_log_rpow_decay hδ hf,
    eventually_abs_le_two_pow_mul_rpow_of_log_rpow_decay hδ hg] with x hx hthree hfx hgx
  intro y hy hxy L hL
  have hx₀ := zero_lt_one.trans_le hx
  have ha : 1 ≤ x ^ a := one_le_rpow hx (le_max_right ..)
  have hL' : L ≤ 2 * x ^ a := by
    have h := rpow_le_rpow_of_exponent_le hx (le_max_left α 0)
    exact hL.trans (by unfold a at *; linarith only [h, ha])
  calc
    _ ≤ 2 ^ B * x ^ s + 2 * x ^ a * (2 ^ B * x ^ s) :=
      add_le_add (hfx y hy hxy) (mul_le_mul hL' (hgx y hy hxy) (abs_nonneg _) (by positivity))
    _ ≤ 3 * 2 ^ B * x ^ (s + a) := by
      rw [rpow_add hx₀]
      linear_combination 2 ^ B * x ^ s * ha
    _ ≤ c * x ^ (r - (s + a)) * x ^ (s + a) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀' hc).mp hthree) (by positivity)
    _ = c * x ^ r := by rw [mul_assoc, ← rpow_add hx₀, sub_add_cancel]

end TauCeti
