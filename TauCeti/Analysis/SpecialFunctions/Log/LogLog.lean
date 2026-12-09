/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Log.Bounds

/-!
# The iterated logarithm and the scale `√(k * log (log k))`

This file records elementary facts about the iterated logarithm `log ∘ log` and the scale
`√(k * log (log k))` of the law of the iterated logarithm:

* `TauCeti.log_log_add_one_sub_log_log_le`: for `x > 1`, the increment of `log ∘ log` over
  `[x, x + 1]` is at most `1 / (x * log x)`, the discrete form of
  `d/dx log (log x) = 1 / (x log x)`;
* `TauCeti.strictMonoOn_mul_log_log`: `x ↦ x * log (log x)` is strictly increasing on `(1, ∞)`;
* `TauCeti.monotone_sqrt_mul_log_log`: the scale `k ↦ √(k * log (log k))` is monotone on `ℕ`;
* `TauCeti.tendsto_sqrt_mul_log_log`: the scale `k ↦ √(k * log (log k))` tends to infinity;
* `TauCeti.eventually_inv_sqrt_mul_log_log_le`: eventually, `(√((k + 1) * log (log (k + 1))))⁻¹`
  is at most four times the increment of the level `√(k / log (log k))` from `k` to `k + 1`.
  These are the truncation levels of the Hartman–Wintner law.
-/

public section

open Filter Real

namespace TauCeti

/-- The increment of `log ∘ log` over `[x, x + 1]` is at most `1 / (x * log x)`. -/
theorem log_log_add_one_sub_log_log_le {x : ℝ} (hx : 1 < x) :
    log (log (x + 1)) - log (log x) ≤ 1 / (x * log x) := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < log x := log_pos hx
  have hl1 : 0 < log (x + 1) := log_pos (by linarith)
  have h1 : log (x + 1) - log x ≤ 1 / x := by
    linarith [log_sub_one_div_le_log (a := x + 1) (m := x) (by linarith) hx0.le le_rfl]
  rw [← log_div hl1.ne' hl.ne']
  refine (log_le_sub_one_of_pos (div_pos hl1 hl)).trans ?_
  rw [div_sub_one hl.ne', ← div_div]
  exact div_le_div_of_nonneg_right h1 hl.le

/-- The function `x ↦ x * log (log x)` is strictly increasing on `(1, ∞)`, where its derivative
`log (log x) + 1 / log x` is positive. -/
theorem strictMonoOn_mul_log_log : StrictMonoOn (fun x : ℝ ↦ x * log (log x)) (Set.Ioi 1) := by
  have hderiv {x : ℝ} (hx : 1 < x) :
      HasDerivAt (fun y : ℝ ↦ y * log (log y)) (log (log x) + 1 / log x) x := by
    have hx0 : x ≠ 0 := by positivity
    have hl : 0 < log x := log_pos hx
    convert (hasDerivAt_id' x).fun_mul ((hasDerivAt_log hx0).log hl.ne') using 1
    field_simp
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1)
    (fun x hx ↦ (hderiv hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  have hl : 0 < log x := log_pos hx
  rw [(hderiv hx).deriv]
  have h := one_sub_inv_le_log_of_pos hl
  rw [one_div]
  linarith

/-- The scale `√(k * log (log k))` is monotone on `ℕ`: it is `0` for `k ≤ 2`, where
`k * log (log k) ≤ 0`, and increasing from there on. -/
theorem monotone_sqrt_mul_log_log : Monotone fun k : ℕ ↦ √(k * log (log k)) := by
  intro m n hmn
  dsimp only
  rcases le_or_gt ((m : ℝ) * log (log m)) 0 with h | h
  · rw [sqrt_eq_zero'.mpr h]
    exact sqrt_nonneg _
  have hm : (m : ℝ) ≠ 0 := by
    rintro hm
    rw [hm, zero_mul] at h
    exact lt_irrefl _ h
  have hLm : 0 < log (log (m : ℝ)) := pos_of_mul_pos_right h (Nat.cast_nonneg m)
  have hlm : 0 < log (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr
      (Nat.cast_ne_zero.mp hm))
    refine lt_of_le_of_ne (log_nonneg hm1) fun h0 ↦ ?_
    rw [← h0, log_zero] at hLm
    exact lt_irrefl _ hLm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  refine sqrt_le_sqrt (mul_le_mul hmn' ?_ hLm.le (Nat.cast_nonneg n))
  exact log_le_log hlm (log_le_log (lt_of_le_of_ne (Nat.cast_nonneg m) (Ne.symm hm)) hmn')

/-- The scale `√(k * log (log k))` tends to infinity. -/
theorem tendsto_sqrt_mul_log_log :
    Tendsto (fun k : ℕ ↦ √(k * log (log k))) atTop atTop := by
  have hlog : Tendsto (fun k : ℕ ↦ log (k : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ (tendsto_log_atTop.comp hlog))

/-- The reciprocal of `√((x + 1) * L')` is at most four times the increment of
`√(x / L)` to `√((x + 1) / L')`, provided `0 < L ≤ L'` and `2 * x * (L' - L) ≤ L`. -/
private theorem inv_sqrt_mul_le_four_mul_sqrt_div_sub {x L L' : ℝ} (hx : 0 ≤ x) (hL : 0 < L)
    (hLL : L ≤ L') (h : 2 * x * (L' - L) ≤ L) :
    (√((x + 1) * L'))⁻¹ ≤ 4 * (√((x + 1) / L') - √(x / L)) := by
  have hL' : 0 < L' := hL.trans_le hLL
  set a := √(x / L)
  set b := √((x + 1) / L')
  have ha2 : a ^ 2 = x / L := sq_sqrt (by positivity)
  have hb2 : b ^ 2 = (x + 1) / L' := sq_sqrt (by positivity)
  have hgap : 1 / (2 * L') ≤ (x + 1) / L' - x / L := by
    rw [div_sub_div _ _ hL'.ne' hL.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hab : a ≤ b := sqrt_le_sqrt (by linarith [one_div_pos.mpr (mul_pos two_pos hL')])
  have hd : √((x + 1) * L') = L' * b := by
    rw [show (x + 1) * L' = L' ^ 2 * ((x + 1) / L') by field_simp, sqrt_mul (sq_nonneg _),
      sqrt_sq hL'.le]
  have h2 : 1 ≤ 2 * L' * (b ^ 2 - a ^ 2) := by
    rw [ha2, hb2]
    have := mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ 2 * L')
    rwa [mul_one_div_cancel (by positivity)] at this
  have h3 : b ^ 2 - a ^ 2 ≤ 2 * b * (b - a) := by nlinarith [sqrt_nonneg (x / L)]
  rw [hd, inv_eq_one_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * L')]

/-- Eventually, `(√((k + 1) * log (log (k + 1))))⁻¹` is at most four times the increment of
`√(k / log (log k))` from `k` to `k + 1`. -/
theorem eventually_inv_sqrt_mul_log_log_le :
    ∀ᶠ k : ℕ in atTop, (√(((k : ℝ) + 1) * log (log ((k : ℝ) + 1))))⁻¹ ≤
      4 * (√(((k : ℝ) + 1) / log (log ((k : ℝ) + 1))) - √((k : ℝ) / log (log k))) := by
  have hlog : Tendsto (fun k : ℕ ↦ log (k : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hprod : Tendsto (fun k : ℕ ↦ log (log (k : ℝ)) * log k) atTop atTop :=
    (tendsto_log_atTop.comp hlog).atTop_mul_atTop₀ hlog
  filter_upwards [hlog.eventually_gt_atTop 1, hprod.eventually_ge_atTop 2,
    eventually_ge_atTop 2] with k hk1 hk2 hk
  have hx : 1 < (k : ℝ) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set x : ℝ := (k : ℝ)
  have hl : 0 < log x := log_pos hx
  have hL : 0 < log (log x) := log_pos hk1
  have hLL : log (log x) ≤ log (log (x + 1)) :=
    log_le_log hl (log_le_log (by linarith) (by linarith))
  refine inv_sqrt_mul_le_four_mul_sqrt_div_sub (by linarith) hL hLL ?_
  have hinc : x * (log (log (x + 1)) - log (log x)) ≤ 1 / log x := by
    calc x * (log (log (x + 1)) - log (log x)) ≤ x * (1 / (x * log x)) :=
          mul_le_mul_of_nonneg_left (log_log_add_one_sub_log_log_le hx) (by linarith)
      _ = 1 / log x := by field_simp
  have : 1 / log x ≤ log (log x) / 2 := by
    rw [div_le_div_iff₀ hl two_pos]
    linarith
  linarith

end TauCeti
