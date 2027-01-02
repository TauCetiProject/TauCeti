/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.Asymptotics.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Logarithmic decay at exponentially large arguments

Decay at an inverse power of the logarithm becomes power decay at all arguments
whose logarithms are bounded below by a positive power of the reference scale, even with a
unit rounding error. The comparison generalizes the decay argument in
`New.eventually_abs_primeRemainder_exp_le` in `grh/src/New/Reduction/OneSidedBound.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Real Asymptotics

namespace TauCeti

/-- A unit loss in the lower bound on `log y` costs a factor `2 ^ B`. -/
theorem eventually_abs_le_mul_rpow_of_log_rpow_decay {f : ℝ → ℝ} {B δ C : ℝ}
    (hB : 0 ≤ B) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hf : IsBigOWith C atTop f (fun y ↦ log y ^ (-B))) :
    ∀ᶠ x : ℝ in atTop, ∀ y > 0, x ^ δ - 1 ≤ log y →
      |f y| ≤ C * 2 ^ B * x ^ (-δ * B) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp hf.bound
  have hpos : 0 < max A 1 := zero_lt_one.trans_le (le_max_right ..)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop hδ).eventually_ge_atTop (log (max A 1) + 1),
    (tendsto_rpow_atTop hδ).eventually_ge_atTop 2] with x hx hxA hx₂
  intro y hy hxy
  have hAy : max A 1 ≤ y := (log_le_log_iff hpos hy).mp (by linarith only [hxA, hxy])
  have hlog : x ^ δ / 2 ≤ log y := by linarith only [hx₂, hxy]
  have he : (x ^ δ / 2) ^ (-B) = 2 ^ B * x ^ (-δ * B) := by
    rw [div_rpow (by positivity) (by norm_num), ← rpow_mul hx.le]
    rw [show δ * -B = -δ * B by ring, rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (div_inv_eq_mul ..).trans (mul_comm ..)
  have hb := hA y ((le_max_left ..).trans hAy)
  simp only [norm_eq_abs, abs_of_nonneg (rpow_nonneg
    ((by positivity : 0 ≤ x ^ δ / 2).trans hlog) (-B))] at hb
  rw [mul_assoc, ← he]
  exact hb.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (by positivity) hlog (neg_nonpos.mpr hB)) hC)

/-- Both implied constants in the logarithmic decay estimates can be
absorbed at any exponent strictly above `-δ B + max α 0`. The same
threshold works for every allowed argument and weight. -/
theorem eventually_abs_add_mul_abs_le_mul_rpow_of_log_rpow_decay {f g : ℝ → ℝ}
    {B δ α r c : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (hBr : -δ * B + max α 0 < r)
    (hc : 0 < c) (hf : f =O[atTop] (fun y ↦ log y ^ (-B)))
    (hg : g =O[atTop] (fun y ↦ log y ^ (-B))) :
    ∀ᶠ x : ℝ in atTop, ∀ y > 0, x ^ δ - 1 ≤ log y → ∀ L ≤ x ^ α + 1,
      |f y| + L * |g y| ≤ c * x ^ r := by
  obtain ⟨F, hF, hf⟩ := hf.exists_nonneg
  obtain ⟨G, hG, hg⟩ := hg.exists_nonneg
  let s := -δ * B
  let a := max α 0
  let K := (F + 2 * G) * 2 ^ B
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_const_mul_rpow_le_rpow hBr (K / c),
    eventually_abs_le_mul_rpow_of_log_rpow_decay hB hδ hF hf,
    eventually_abs_le_mul_rpow_of_log_rpow_decay hB hδ hG hg] with x hx hK hfx hgx
  intro y hy hxy L hL
  have hx₀ := zero_lt_one.trans_le hx
  have ha : 1 ≤ x ^ a := one_le_rpow hx (le_max_right ..)
  have hL' : L ≤ 2 * x ^ a := by
    have h := rpow_le_rpow_of_exponent_le hx (le_max_left α 0)
    exact hL.trans (by unfold a at *; linarith only [h, ha])
  calc
    _ ≤ F * 2 ^ B * x ^ s + 2 * x ^ a * (G * 2 ^ B * x ^ s) :=
      add_le_add (hfx y hy hxy) (mul_le_mul hL' (hgx y hy hxy) (abs_nonneg _) (by positivity))
    _ ≤ K * x ^ (s + a) := by
      rw [rpow_add hx₀]
      unfold K
      linarith only [le_mul_of_one_le_right (by positivity : 0 ≤ F * 2 ^ B * x ^ s) ha]
    _ ≤ c * x ^ r := by
      rw [div_mul_eq_mul_div] at hK
      exact (div_le_iff₀' hc).mp hK

end TauCeti
