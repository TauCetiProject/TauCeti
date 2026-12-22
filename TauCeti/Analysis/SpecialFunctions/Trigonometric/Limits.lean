/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Limits of sine and cosine at shrinking angles

Powers of `cos (x / l)` tend to `1` when their natural exponents grow at most linearly in `l`.
The lower bound follows from Bernoulli's inequality and `1 - θ² / 2 ≤ cos θ`.

For `G` differentiable at `0`, dividing by `sin² t` instead of `t²` changes `G t / t²` only by
`O(1 / t)` as `t → 0⁺`, once the value `G 0` is used in the second quotient.

On `ℂ`, `n sin (z / n) → z₀` as `n → ∞` and `z → z₀` jointly, since the divided difference of
`sin` at `0` is continuous there with value `cos 0 = 1`.

## Main results

* `Real.tendsto_cos_div_pow_of_le_mul`: `cos (x / l) ^ m l → 1` when `m l = O(l)`.
* `Real.isBigO_div_sin_sq_sub`: `G t / sin² t - G 0 / t² = O(1 / t)` as `t → 0⁺` for `G`
  differentiable at `0`.
* `Complex.tendsto_natCast_mul_sin_div_natCast`: `n sin (z / n) → z₀` as `n → ∞`, `z → z₀`.
-/

public section

open Filter Topology Asymptotics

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

/-- Dividing a function differentiable at `0` by `sin² t` instead of `t²` changes it by
`O(1 / t)` as `t → 0⁺`, after removing the value at `0`: the first-order term contributes
`O(t) / sin² t` and `1 / sin² t - 1 / t²` is bounded. -/
theorem isBigO_div_sin_sq_sub {G : ℝ → ℝ} (hG : DifferentiableAt ℝ G 0) :
    (fun t ↦ G t / Real.sin t ^ 2 - G 0 / t ^ 2) =O[𝓝[>] 0] fun t ↦ t⁻¹ := by
  obtain ⟨C, hC, hCb⟩ := hG.isBigO_sub.exists_pos
  refine IsBigO.of_bound (2 * C + |G 0|) ?_
  filter_upwards [nhdsWithin_le_nhds hCb.bound, Ioc_mem_nhdsGT one_pos] with t ht ht1
  obtain ⟨ht0, ht1⟩ := ht1
  simp only [Real.norm_eq_abs, sub_zero, abs_of_pos ht0] at ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos ht0]
  have hs1 := Real.sin_gt_sub_cube ht0
  have ht3 : t ^ 3 ≤ t := by nlinarith [pow_le_one₀ ht0.le ht1 (n := 2)]
  have hsin : 5 / 6 * t ≤ Real.sin t := by linarith
  have hsin0 : 0 < Real.sin t := by linarith
  -- the first-order term, divided by `sin² t ≥ (25 / 36) t²`
  have key1 : |(G t - G 0) / Real.sin t ^ 2| ≤ 2 * C * t⁻¹ := by
    rw [abs_div, abs_of_pos (pow_pos hsin0 2), div_le_iff₀ (pow_pos hsin0 2)]
    have : 2 * C * t⁻¹ * (5 / 6 * t) ^ 2 ≤ 2 * C * t⁻¹ * Real.sin t ^ 2 := by
      gcongr
    have h' : 2 * C * t⁻¹ * (5 / 6 * t) ^ 2 = 25 / 18 * C * t := by
      field_simp
      norm_num
    nlinarith
  -- with `d = 1 / sin t - 1 / t`, `|d| ≤ t / 5` and `1 / sin² t - 1 / t² = d (d + 2 / t)`
  have key2 : |1 / Real.sin t ^ 2 - 1 / t ^ 2| ≤ t⁻¹ := by
    have hd := TauCeti.abs_one_div_sin_sub_one_div_le (u := t) (by rw [abs_of_pos ht0]; exact ht1)
    rw [abs_of_pos ht0] at hd
    set d := 1 / Real.sin t - 1 / t with hd_def
    have hfac : 1 / Real.sin t ^ 2 - 1 / t ^ 2 = d * (d + 2 / t) := by
      rw [hd_def]
      field_simp
      ring
    have h2t : 0 < 2 / t := by positivity
    rw [hfac, abs_mul]
    calc |d| * |d + 2 / t| ≤ t / 5 * (t / 5 + 2 / t) := by
          gcongr
          exact (abs_add_le _ _).trans (by rw [abs_of_pos h2t]; linarith)
      _ = t ^ 2 / 25 + 2 / 5 := by field_simp; ring
      _ ≤ 1 := by nlinarith
      _ ≤ t⁻¹ := one_le_inv₀ ht0 |>.2 ht1
  calc |G t / Real.sin t ^ 2 - G 0 / t ^ 2|
      = |(G t - G 0) / Real.sin t ^ 2 + G 0 * (1 / Real.sin t ^ 2 - 1 / t ^ 2)| := by ring_nf
    _ ≤ |(G t - G 0) / Real.sin t ^ 2| + |G 0| * |1 / Real.sin t ^ 2 - 1 / t ^ 2| := by
      rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ 2 * C * t⁻¹ + |G 0| * t⁻¹ := by gcongr
    _ = (2 * C + |G 0|) * t⁻¹ := by ring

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

end Complex
