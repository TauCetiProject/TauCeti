/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Comparison of exponentials of real powers

An exponential of a larger positive power eventually absorbs an exponential of a smaller
power, even after multiplying by a polynomial factor or adding a logarithmic term.
-/

public section

open Filter Real

namespace TauCeti

/-- A power prefactor and a logarithmic summand are absorbed by an exponential of a larger
positive power. The coefficients and the exponent of the prefactor may be signed. -/
theorem eventually_rpow_mul_log_add_exp_le_exp_rpow {β δ : ℝ} (hδ : 0 < δ) (hβ : β < δ)
    (A B D κ : ℝ) :
    ∀ᶠ x : ℝ in atTop, x ^ κ * (A * log x + B * exp (D * x ^ β)) ≤ exp (x ^ δ) := by
  let C := |A| + |B| + 1
  have hC : 1 ≤ C := by dsimp only [C]; linarith [abs_nonneg A, abs_nonneg B]
  have hlog := ((isLittleO_log_rpow_atTop hδ).const_mul_left (|log C| + |κ + 1|)).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [eventually_ge_atTop (exp 1), hlog,
    eventually_const_mul_rpow_le_rpow hβ (2 * max D 0)] with x hx hsmall hpow
  have hx1 : 1 ≤ x := (one_le_exp (by norm_num)).trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hlogx : 1 ≤ log x := (le_log_iff_exp_le hx0).mpr hx
  have hlog_le : log x ≤ x := (log_le_sub_one_of_pos hx0).trans (by linarith)
  have hexp : 1 ≤ exp (max D 0 * x ^ β) := one_le_exp (by positivity)
  have hsum : A * log x + B * exp (D * x ^ β) ≤ C * x * exp (max D 0 * x ^ β) := by
    have hA : A * log x ≤ |A| * x * exp (max D 0 * x ^ β) := calc
      _ ≤ |A| * x := mul_le_mul (le_abs_self _) hlog_le (by linarith) (abs_nonneg _)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hexp
    have hB : B * exp (D * x ^ β) ≤ |B| * x * exp (max D 0 * x ^ β) := by
      gcongr
      · exact (le_abs_self B).trans (le_mul_of_one_le_right (abs_nonneg _) hx1)
      · exact le_max_left _ _
    dsimp only [C]
    nlinarith [mul_nonneg hx0.le (exp_nonneg (max D 0 * x ^ β))]
  simp only [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hx0.le δ)] at hsmall
  have hsmall' := (le_abs_self ((|log C| + |κ + 1|) * log x)).trans hsmall
  have hlogsum : log C + (κ + 1) * log x ≤ (1 / 2) * x ^ δ := by
    calc
      _ ≤ |log C| * log x + |κ + 1| * log x := add_le_add
        ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlogx))
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
      _ = (|log C| + |κ + 1|) * log x := (add_mul ..).symm
      _ ≤ _ := hsmall'
  calc
    _ ≤ x ^ κ * (C * x * exp (max D 0 * x ^ β)) :=
      mul_le_mul_of_nonneg_left hsum (rpow_nonneg hx0.le κ)
    _ = C * x ^ (κ + 1) * exp (max D 0 * x ^ β) := by
      rw [rpow_add hx0, rpow_one]
      ring
    _ ≤ exp (x ^ δ) := by
      rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp,
        log_mul (by positivity) (exp_ne_zero _), log_mul (by linarith) (by positivity),
        log_exp, log_rpow hx0]
      linarith [hpow]

end TauCeti
