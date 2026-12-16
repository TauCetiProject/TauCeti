/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Limits of sine and cosine at shrinking angles

Powers of `cos (x / l)` tend to `1` when their natural exponents grow at most linearly in `l`.
The lower bound follows from Bernoulli's inequality and `1 - θ² / 2 ≤ cos θ`.

On `ℂ`, `n sin (z / n) → z₀` as `n → ∞` and `z → z₀` jointly, since the divided difference of
`sin` at `0` is continuous there with value `cos 0 = 1`.

## Main results

* `Real.tendsto_cos_div_pow_of_le_mul`: `cos (x / l) ^ m l → 1` when `m l = O(l)`.
* `Complex.tendsto_natCast_mul_sin_div_natCast`: `n sin (z / n) → z₀` as `n → ∞`, `z → z₀`.
* `Complex.eventually_norm_natCast_mul_sin_le`: a joint bound for `n sin (z / (2n))`.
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

end Real

namespace Complex

/-- `n sin (z / n) → z₀` as `n → ∞` and `z → z₀`, jointly. -/
theorem tendsto_natCast_mul_sin_div_natCast (z₀ : ℂ) :
    Tendsto (fun p : ℕ × ℂ => (p.1 : ℂ) * sin (p.2 / p.1)) (atTop ×ˢ 𝓝 z₀) (𝓝 z₀) := by
  have hw : Tendsto (fun p : ℕ × ℂ => p.2 / p.1) (atTop ×ˢ 𝓝 z₀) (𝓝 0) := by
    have h := (tendsto_snd (f := atTop (α := ℕ)) (g := 𝓝 z₀)).mul
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ)).comp tendsto_fst)
    rw [mul_zero] at h
    exact h.congr fun p => mul_one_div _ _
  -- `sin w = w · dslope sin 0 w`, and `dslope sin 0` is continuous at `0` with value `cos 0 = 1`
  have hd : ContinuousAt (dslope sin 0) 0 := continuousAt_dslope_same.2 (differentiable_sin 0)
  have h := (tendsto_snd (f := atTop (α := ℕ)) (g := 𝓝 z₀)).mul (hd.tendsto.comp hw)
  rw [Function.comp_def, dslope_same, deriv_sin, cos_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_ne_atTop 0)] with p hp
  have hp' : (p.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have hs := sub_smul_dslope sin 0 (p.2 / p.1)
  rw [sub_zero, sin_zero, sub_zero, smul_eq_mul] at hs
  rw [← hs]
  field_simp

/-- `n sin (z / 2n)` is eventually bounded by `‖z₀‖ / 2 + 1` as `n → ∞` and `z → z₀`. -/
theorem eventually_norm_natCast_mul_sin_le (z₀ : ℂ) :
    ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z₀, ‖(p.1 : ℂ) * Complex.sin (p.2 / 2 / p.1)‖ ≤ ‖z₀‖ / 2 + 1 :=
  ((Complex.tendsto_natCast_mul_sin_div_natCast (z₀ / 2)).comp
    (tendsto_fst.prodMk (tendsto_snd.div_const 2))).norm.eventually
    (eventually_le_nhds (by rw [norm_div, Complex.norm_ofNat]; exact lt_add_one _))

end Complex
