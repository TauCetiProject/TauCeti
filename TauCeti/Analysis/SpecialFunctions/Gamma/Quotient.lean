/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.LogConvex

/-!
# Limits of quotients of Gamma values

For real `s` and `t`, the quotient `Γ(x + 1 + s) / Γ(x + 1 + t)` behaves like `x ^ (s - t)` as the
real number `x` tends to infinity (`Real.tendsto_rpow_mul_Gamma_div_Gamma`). Together with the
duplication formula this gives the limit of the quotients `Γ(x + 1 + s)² / Γ(2 x + 2 + t)`
(`Real.tendsto_two_rpow_mul_rpow_mul_Gamma_sq_div_Gamma`), a form of Wallis' formula.

These are the limits that turn Beta-type integrals over a growing interval into integrals against
the exponential and the Gaussian weight.
-/

public section

open Asymptotics Filter Topology

namespace Real

/-- For real `s` and `t`, `x ^ (t - s) Γ(x + 1 + s) / Γ(x + 1 + t)` tends to `1` as the real number
`x` tends to infinity. -/
theorem tendsto_rpow_mul_Gamma_div_Gamma (s t : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ (t - s) * (Gamma (x + 1 + s) / Gamma (x + 1 + t))) atTop (𝓝 1) := by
  have h := (IsEquivalent.refl (u := fun x : ℝ ↦ x ^ (t - s))).mul
    ((isEquivalent_Gamma_add_one_div_Gamma_add (1 + t)).div
      (isEquivalent_Gamma_add_one_div_Gamma_add (1 + s)))
  refine (h.symm.tendsto_nhds (tendsto_const_nhds.congr' ?_)).congr' ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [← rpow_sub hx, ← rpow_add hx, show t - s + (1 - (1 + t) - (1 - (1 + s))) = 0 by ring,
      rpow_zero]
  · filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [div_div_div_cancel_left₀ _ _ (Gamma_pos_of_pos (by positivity)).ne', add_assoc, add_assoc]

/-- For real `s` and `t`,
`2 ^ (2 x + 1 + t) x ^ (1 / 2 + t - 2 s) Γ(x + 1 + s)² / Γ(2 x + 2 + t)` tends to `√π` as the real
number `x` tends to infinity. -/
theorem tendsto_two_rpow_mul_rpow_mul_Gamma_sq_div_Gamma (s t : ℝ) :
    Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ (2 * x + 1 + t) * x ^ (1 / 2 + t - 2 * s) *
      (Gamma (x + 1 + s) ^ 2 / Gamma (2 * x + 2 + t))) atTop (𝓝 √π) := by
  have h := ((tendsto_rpow_mul_Gamma_div_Gamma s (t / 2)).mul
    (tendsto_rpow_mul_Gamma_div_Gamma s (t / 2 + 1 / 2))).mul_const √π
  rw [one_mul, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hdup : Gamma (2 * x + 2 + t) = 2 ^ (2 * x + 1 + t) *
      (Gamma (x + 1 + t / 2) * Gamma (x + 1 + (t / 2 + 1 / 2))) / √π := by
    have hd := Gamma_mul_Gamma_add_half (x + 1 + t / 2)
    rw [show x + 1 + t / 2 + 1 / 2 = x + 1 + (t / 2 + 1 / 2) by ring,
      show 2 * (x + 1 + t / 2) = 2 * x + 2 + t by ring] at hd
    rw [hd, show 1 - (2 * x + 2 + t) = -(2 * x + 1 + t) by ring, rpow_neg two_pos.le]
    field_simp
  rw [hdup, show 1 / 2 + t - 2 * s = (t / 2 - s) + (t / 2 + 1 / 2 - s) by ring, rpow_add hx]
  field_simp

end Real
