/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Comparison of stretched exponential scales

A power factor does not affect the asymptotic comparison of two exponentials whose exponents
are different powers of the argument. This lets a larger exponential absorb a smaller one
multiplied by any polynomial bound.
-/

public section

open Asymptotics Filter Real

namespace TauCeti

/-- `x ^ d * exp (x ^ α)` is little-o of `exp (x ^ β)` when `α < β` and `β > 0`. -/
theorem isLittleO_rpow_mul_exp_rpow_atTop (d : ℝ) {α β : ℝ} (hβ : 0 < β) (hαβ : α < β) :
    (fun x : ℝ ↦ x ^ d * exp (x ^ α)) =o[atTop] fun x ↦ exp (x ^ β) := by
  have hpoly : (fun x : ℝ ↦ x ^ d) =o[atTop] fun x ↦ exp ((1 / 2) * x ^ β) := by
    have h := isLittleO_rpow_exp_pos_mul_atTop (d / β) (by norm_num : (0 : ℝ) < 1 / 2)
    refine (h.comp_tendsto (tendsto_rpow_atTop hβ)).congr' ?_ .rfl
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply, ← rpow_mul hx, mul_div_cancel₀ _ hβ.ne']
  have hsmall : (fun x : ℝ ↦ exp (x ^ α)) =O[atTop] fun x ↦ exp ((1 / 2) * x ^ β) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_const_mul_rpow_le_rpow hαβ 2] with x h
    simp only [Real.norm_eq_abs, abs_of_pos (exp_pos _), one_mul]
    exact exp_le_exp.mpr (by linarith only [h])
  refine (hpoly.mul_isBigO hsmall).congr_right fun x ↦ ?_
  rw [← exp_add]
  ring_nf

end TauCeti
