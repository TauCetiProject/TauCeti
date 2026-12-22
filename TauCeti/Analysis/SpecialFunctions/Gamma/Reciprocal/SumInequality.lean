/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Taylor.Bounds
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Bounds
import TauCeti.NumberTheory.Harmonic.Remainder

/-!
# The reciprocal Gamma function at `x` and `1/x`

For `x > 0` the reciprocal Gamma function satisfies `Γ(x)⁻² + Γ(1/x)⁻² ≤ 2` and hence
`1/Γ(x) + 1/Γ(1/x) ≤ 2`, with equality at `x = 1` (DLMF 5.6.2, 5.6.3).

The squared form is symmetric under `x ↦ 1/x`, so it suffices to take `x ≥ 1`. For `x ≥ 2`
both terms are at most `1`, since `Γ` increases on `[2, ∞)` and decreases on `(0, 1]`. For
`x = 1 + t` with `0 ≤ t < 1` write `1/x = 1 - r`. Taylor bounds for `log Γ` at `1`,
`Real.log_Gamma_one_add_ge` and `Real.log_Gamma_one_sub_ge` from
`TauCeti.Analysis.SpecialFunctions.Gamma.Taylor.Bounds`, bound both terms. The bound
`exp X + exp Y ≤ 2 exp ((X + Y) / 2 + (X - Y)² / 8)` then reduces the claim to a polynomial
inequality in `t`, using `1/2 < γ < 0.57722` and bounds for `π`.

## Main results

* `Real.inv_Gamma_sq_add_inv_Gamma_inv_sq_le_two`: `(1/Γ(x))² + (1/Γ(1/x))² ≤ 2` for `x > 0`.
* `Real.inv_Gamma_add_inv_Gamma_inv_le_two`: `1/Γ(x) + 1/Γ(1/x) ≤ 2` for `x > 0`.

## References

* [NIST DLMF, equations 5.6.2 and 5.6.3](https://dlmf.nist.gov/5.6).
* W. Gautschi, *Some mean value inequalities for the gamma function*, SIAM J. Math. Anal. 5
  (1974), 282–292.

Adapted from `DLMF/Gamma/Inequalities.lean` in
[lean-DLMF](https://github.com/bjbraams/lean-DLMF).
-/

public section

open Set
open scoped Real

namespace Real

/-- The polynomial inequality behind `inv_Gamma_sq_add_inv_Gamma_inv_sq_le_two` for `1 ≤ x ≤ 2`, in
the variable `t = x - 1`. -/
private theorem poly_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (eulerMascheroniConstant * ((1 + t) ^ 2 + (1 + t)) - π ^ 2 / 6 * t ^ 2 * (2 + t) / 2 +
      4 / 9 * t ^ 2 * (1 + t) ^ 2) ^ 2 ≤
      2 * (-eulerMascheroniConstant * (1 + t) + π ^ 2 / 6 * ((1 + t) ^ 2 + 1) / 2 -
        4 / 9 * t * (1 + t) ^ 2) * (1 + t) ^ 2 := by
  have hg0 : 1 / 2 ≤ eulerMascheroniConstant := one_half_lt_eulerMascheroniConstant.le
  have hg1 : eulerMascheroniConstant ≤ 3 / 5 := by
    linarith [TauCeti.eulerMascheroniConstant_lt_d5]
  have hZ0 : 1643 / 1000 ≤ π ^ 2 / 6 := by nlinarith [pi_gt_d2, pi_pos]
  have hZ1 : π ^ 2 / 6 ≤ 1654 / 1000 := by nlinarith [pi_lt_d2, pi_pos]
  generalize eulerMascheroniConstant = g at *
  generalize π ^ 2 / 6 = Z at *
  -- Replace `g` and `Z` by the worst rational bounds, then compare powers of `t ∈ [0, 1]`.
  set e' := 3 / 5 * ((1 + t) ^ 2 + (1 + t)) - 1643 / 1000 * t ^ 2 * (2 + t) / 2 +
    4 / 9 * t ^ 2 * (1 + t) ^ 2
  set f' := -(3 / 5) * (1 + t) + 1643 / 1000 * ((1 + t) ^ 2 + 1) / 2 - 4 / 9 * t * (1 + t) ^ 2
  have ht2 : 0 ≤ t ^ 2 * (2 + t) := by positivity
  have he0 : 0 ≤ g * ((1 + t) ^ 2 + (1 + t)) - Z * t ^ 2 * (2 + t) / 2 +
      4 / 9 * t ^ 2 * (1 + t) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hZ1 ht2
    have := mul_le_mul_of_nonneg_right hg0 (by positivity : (0 : ℝ) ≤ (1 + t) ^ 2 + (1 + t))
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht1),
      mul_nonneg (mul_nonneg ht0 ht0) (sub_nonneg.2 ht1)]
  have hee : g * ((1 + t) ^ 2 + (1 + t)) - Z * t ^ 2 * (2 + t) / 2 +
      4 / 9 * t ^ 2 * (1 + t) ^ 2 ≤ e' := by
    have := mul_le_mul_of_nonneg_right hg1 (by positivity : (0 : ℝ) ≤ (1 + t) ^ 2 + (1 + t))
    have := mul_le_mul_of_nonneg_right hZ0 ht2
    simp only [e']
    nlinarith
  have hff : f' ≤ -g * (1 + t) + Z * ((1 + t) ^ 2 + 1) / 2 - 4 / 9 * t * (1 + t) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hg1 (by positivity : (0 : ℝ) ≤ 1 + t)
    have := mul_le_mul_of_nonneg_right hZ0 (by positivity : (0 : ℝ) ≤ (1 + t) ^ 2 + 1)
    simp only [f']
    nlinarith
  have hpoly : e' ^ 2 ≤ 2 * f' * (1 + t) ^ 2 := by
    have h1 : t ^ 2 ≤ t := by nlinarith
    have h2 : t ^ 3 ≤ t ^ 2 := by nlinarith
    have h3 : t ^ 4 ≤ t ^ 3 := by nlinarith
    have h5 : t ^ 5 ≤ t ^ 4 := by nlinarith
    have h6 : 0 ≤ t ^ 6 := by positivity
    have h7 : t ^ 7 ≤ t ^ 4 := pow_le_pow_of_le_one ht0 ht1 (by norm_num)
    have h8 : t ^ 8 ≤ t ^ 4 := pow_le_pow_of_le_one ht0 ht1 (by norm_num)
    simp only [e', f']
    nlinarith
  calc _ ≤ e' ^ 2 := pow_le_pow_left₀ he0 hee 2
    _ ≤ 2 * f' * (1 + t) ^ 2 := hpoly
    _ ≤ _ := by gcongr

/-- The Taylor lower bounds `P` for `log Γ(1 + t)` and `M` for `log Γ(1 - r)`, `r = t / (1 + t)`,
satisfy `(M - P)² ≤ 2 (M + P)` for `0 ≤ t ≤ 1`. -/
private theorem sq_sub_le_two_mul_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (eulerMascheroniConstant * (t / (1 + t)) + π ^ 2 / 6 * (t / (1 + t)) ^ 2 / 2 -
      (-eulerMascheroniConstant * t + π ^ 2 / 6 * t ^ 2 / 2 - 4 / 9 * t ^ 3)) ^ 2 ≤
      2 * (eulerMascheroniConstant * (t / (1 + t)) + π ^ 2 / 6 * (t / (1 + t)) ^ 2 / 2 +
        (-eulerMascheroniConstant * t + π ^ 2 / 6 * t ^ 2 / 2 - 4 / 9 * t ^ 3)) := by
  have hp := mul_le_mul_of_nonneg_left (poly_le ht0 ht1) (sq_nonneg t)
  -- Both sides carry the factor `t² / (1 + t)⁴`.
  rw [← div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (1 + t) ^ 4)] at hp
  convert hp using 1 <;> field_simp <;> ring

/-- For `x > 0`, `(1 / Γ(x))² + (1 / Γ(1 / x))² ≤ 2`, with equality at `x = 1` (DLMF 5.6.3). -/
theorem inv_Gamma_sq_add_inv_Gamma_inv_sq_le_two {x : ℝ} (hx : 0 < x) :
    (1 / Gamma x) ^ 2 + (1 / Gamma x⁻¹) ^ 2 ≤ 2 := by
  wlog h1 : 1 ≤ x generalizing x
  · have := this (inv_pos.2 hx) ((one_le_inv₀ hx).2 (le_of_lt (not_le.1 h1)))
    rwa [inv_inv, add_comm] at this
  have hsq {G : ℝ} (hG : 1 ≤ G) : (1 / G) ^ 2 ≤ 1 := by
    rw [div_pow, one_pow]
    exact div_le_one_of_le₀ (one_le_pow₀ hG) (by positivity)
  rcases lt_or_ge x 2 with h2 | h2
  · obtain ⟨t, rfl⟩ : ∃ t, x = 1 + t := ⟨x - 1, by ring⟩
    have ht0 : 0 ≤ t := by linarith
    have hinv : (1 + t)⁻¹ = 1 - t / (1 + t) := by field_simp; ring
    have hP := log_Gamma_one_add_ge ht0
    have hM := log_Gamma_one_sub_ge (r := t / (1 + t)) (by positivity)
      (by rw [div_lt_one (by linarith)]; linarith)
    rw [← hinv] at hM
    have hkey := sq_sub_le_two_mul_add ht0 (by linarith)
    -- `(1 / G)² = exp (-2 log G)` for `G > 0`.
    have he {G : ℝ} (hG : 0 < G) : (1 / G) ^ 2 = exp (-2 * log G) := by
      rw [neg_mul, exp_neg, mul_comm, exp_mul, exp_log hG, one_div, inv_pow]
      norm_cast
    rw [he (Gamma_pos_of_pos hx), he (Gamma_pos_of_pos (inv_pos.2 hx))]
    refine (add_le_add (exp_le_exp.2 (by linarith : -2 * log (Gamma (1 + t)) ≤
      -2 * (-eulerMascheroniConstant * t + π ^ 2 / 6 * t ^ 2 / 2 - 4 / 9 * t ^ 3)))
      (exp_le_exp.2 (by linarith : -2 * log (Gamma (1 + t)⁻¹) ≤ -2 *
        (eulerMascheroniConstant * (t / (1 + t)) + π ^ 2 / 6 * (t / (1 + t)) ^ 2 / 2)))).trans
      ((exp_add_exp_le_two_mul_exp _ _).trans ?_)
    calc _ ≤ 2 * exp 0 := by gcongr; nlinarith
      _ = 2 := by simp
  · have hG : 1 ≤ Gamma x := by
      simpa [Gamma_two] using Gamma_strictMonoOn_Ici.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 h2) h2
    have hxi : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have hG' : 1 ≤ Gamma x⁻¹ := by
      simpa [Gamma_one] using
        Gamma_strictAntiOn_Ioc.antitoneOn ⟨inv_pos.2 hx, hxi⟩ ⟨one_pos, le_rfl⟩ hxi
    linarith [hsq hG, hsq hG']

/-- For `x > 0`, `1 / Γ(x) + 1 / Γ(1 / x) ≤ 2`, with equality at `x = 1` (DLMF 5.6.2). -/
theorem inv_Gamma_add_inv_Gamma_inv_le_two {x : ℝ} (hx : 0 < x) :
    1 / Gamma x + 1 / Gamma x⁻¹ ≤ 2 := by
  nlinarith [inv_Gamma_sq_add_inv_Gamma_inv_sq_le_two hx,
    sq_nonneg (1 / Gamma x - 1 / Gamma x⁻¹), sq_nonneg (1 / Gamma x + 1 / Gamma x⁻¹ - 2)]

end Real
