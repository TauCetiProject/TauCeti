/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Limits of trigonometric functions at shrinking angles

Powers of `cos (x / l)` tend to `1` when their natural exponents grow at most linearly in `l`.
The lower bound follows from Bernoulli's inequality and `1 - θ² / 2 ≤ cos θ`. Also
`l sin (x / l / 2) → x / 2`, through `θ sinc θ = sin θ`.

## Main results

* `Real.tendsto_cos_div_pow_of_le_mul`: `cos (x / l) ^ m l → 1` for `m l = O(l)`.
* `Real.tendsto_natCast_mul_sin_div_two`: `l sin (x / l / 2) → x / 2`.
-/

public section

open Filter Topology

namespace Real

/-- Powers of `cos (x / l)` with exponents `m l = O(l)` tend to `1`, by Bernoulli's
inequality and `1 - θ² / 2 ≤ cos θ`. -/
theorem tendsto_cos_div_pow_of_le_mul {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ l : ℕ in atTop, (m l : ℝ) ≤ C * l) (x : ℝ) :
    Tendsto (fun l : ℕ ↦ Real.cos (x / l) ^ m l) atTop (𝓝 1) := by
  have hlow : Tendsto (fun l : ℕ ↦ 1 - C * x ^ 2 / 2 / l) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (C * x ^ 2 / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (.of_forall fun l ↦ (le_abs_self _).trans (by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)))
  filter_upwards [hm, eventually_gt_atTop 0] with l hl hl0
  have hb := one_add_mul_le_pow (a := Real.cos (x / l) - 1)
    (by linarith [Real.neg_one_le_cos (x / l)]) (m l)
  rw [add_sub_cancel] at hb
  have hc := Real.one_sub_sq_div_two_le_cos (x := x / l)
  have hsq : C * l * ((x / l) ^ 2 / 2) = C * x ^ 2 / 2 / l := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (x / l) ^ 2 / 2),
    mul_le_mul_of_nonneg_left (by linarith : 1 - Real.cos (x / l) ≤ (x / l) ^ 2 / 2)
      (Nat.cast_nonneg (m l))]

/-- `l sin (x / l / 2) → x / 2` as `l → ∞` along the natural numbers, through
`θ sinc θ = sin θ`. -/
theorem tendsto_natCast_mul_sin_div_two (x : ℝ) :
    Tendsto (fun l : ℕ ↦ (l : ℝ) * Real.sin (x / l / 2)) atTop (𝓝 (x / 2)) := by
  have hθ : Tendsto (fun l : ℕ ↦ x / l / 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat x).div_const 2
  have h := ((Real.continuous_sinc.tendsto 0).comp hθ).const_mul (x / 2)
  rw [Real.sinc_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with l hl
  have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hl
  rw [Function.comp_apply, ← Real.mul_sinc, ← mul_assoc]
  congr 1
  field_simp

end Real
