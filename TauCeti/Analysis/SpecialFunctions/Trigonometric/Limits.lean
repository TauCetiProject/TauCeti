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
import TauCeti.Analysis.Normed.Module.ContinuousSMul
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Limits of sine and cosine at shrinking angles

Powers of `cos (x / l)` tend to `1` when their natural exponents grow at most linearly in `l`.
The lower bound follows from Bernoulli's inequality and `1 - θ² / 2 ≤ cos θ`.

For `G` differentiable at `0`, dividing by `sin² t` instead of `t²` changes `G t / t²` only by
`O(1 / t)` as `t → 0`, once the value `G 0` is used in the second quotient.

On `ℂ`, `n sin (z / n) → z₀` as `n → ∞` and `z → z₀` jointly, since the divided difference of
`sin` at `0` is continuous there with value `cos 0 = 1`.

The function `x sin (1 / x)`, with value `0` at `0`, is continuous on `ℝ`, whereas `sin (1 / x)`
takes each of its values arbitrarily near `0`.

## Main results

* `Real.continuous_mul_sin_inv`: continuity of `x sin (1 / x)`, also at `0`.
* `Real.frequently_sin_inv_eq`: `sin (1 / x)` takes the value `sin a` arbitrarily near `0` on the
  right.
* `Real.tendsto_cos_div_pow_of_le_mul`: `cos (x / l) ^ m l → 1` when `m l = O(l)`.
* `DifferentiableAt.isBigO_div_sin_sq_sub`: `G t / sin² t - G 0 / t² = O(1 / t)` as `t → 0` for `G`
  differentiable at `0`.
* `Complex.tendsto_natCast_mul_sin_div_natCast`: `n sin (z / n) → z₀` as `n → ∞`, `z → z₀`.
-/

public section

open Filter Topology Asymptotics

namespace Real

/-- The function `x sin x⁻¹` is continuous on `ℝ`; at `0` its value is `0`. -/
theorem continuous_mul_sin_inv : Continuous fun x : ℝ ↦ x * Real.sin x⁻¹ := by
  simpa only [id_eq, smul_eq_mul, Function.comp_apply] using
    continuous_id.smul_of_continuousOn_of_isBoundedUnder
      (Real.continuous_sin.comp_continuousOn continuousOn_inv₀)
      fun _ _ ↦ isBoundedUnder_of ⟨1, fun _ ↦ Real.abs_sin_le_one _⟩

/-- The function `x ↦ sin x⁻¹` takes each of its values arbitrarily near `0` on the right. -/
theorem frequently_sin_inv_eq (a : ℝ) : ∃ᶠ x in 𝓝[>] (0 : ℝ), Real.sin x⁻¹ = Real.sin a := by
  have h : Tendsto (fun k : ℕ ↦ (a + k * (2 * π))⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp <| tendsto_atTop_add_const_left _ _ <|
      tendsto_natCast_atTop_atTop.atTop_mul_const Real.two_pi_pos
  exact h.frequently (Frequently.of_forall fun k ↦ by simp [Real.sin_add_nat_mul_two_pi])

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

/-- For `G` differentiable at `0`, `G t / sin² t - G 0 / t² = O(1 / t)` as `t → 0`. -/
theorem DifferentiableAt.isBigO_div_sin_sq_sub {G : ℝ → ℝ} (hG : DifferentiableAt ℝ G 0) :
    (fun t ↦ G t / Real.sin t ^ 2 - G 0 / t ^ 2) =O[𝓝 0] fun t ↦ t⁻¹ := by
  -- `G t / sin² t = H t / t²` with `H = G / sinc²` differentiable at `0` and `H 0 = G 0`,
  -- and `H t - H 0 = O(t)`.
  have hH : DifferentiableAt ℝ (fun t ↦ G t / Real.sinc t ^ 2) 0 := by
    fun_prop (disch := simp)
  refine (hH.isBigO_sub.mul (isBigO_refl (fun t : ℝ ↦ (t ^ 2)⁻¹) _)).congr
    (fun t ↦ ?_) (fun t ↦ ?_)
  · simp only [← Real.mul_sinc, Real.sinc_zero]
    ring
  · rw [sub_zero]
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · field_simp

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
