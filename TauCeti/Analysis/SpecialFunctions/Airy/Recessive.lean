/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.SuperexponentialDecay
public import TauCeti.Analysis.SpecialFunctions.Airy.Real
public import TauCeti.Analysis.SpecialFunctions.Airy.Zeta
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Airy.RayIntegral

/-!
# `Ai` as the recessive solution of Airy's equation on `[0, ∞)`

On the positive real axis `Ai` is the solution of Airy's equation `w'' = x w` that decays, while
`Bi` grows without bound. This file proves the decay, the sign and the monotonicity of `Ai` and
`Ai′` there, an explicit exponential tail bound, and that every real solution tending to `0` at
`+∞` is a multiple of `Ai`.

The ray integrals of `Ai` (DLMF 9.5.4) have integrands of modulus `exp(−r³/3 − x r/2)` at a real
point `x`, so `|Ai(x)| ≤ 2/(π x)` for `x > 0`, and `Ai(x) → 0` as `x → ∞`.

## Main results

* `Real.abs_airyAi_le`: `|Ai(x)| ≤ 2/(π x)` for `x > 0`.
* `Real.tendsto_airyAi_atTop`: `Ai(x) → 0` as `x → ∞`.
* `Real.airyAi_pos`, `Real.deriv_airyAi_neg`, `Real.strictAntiOn_airyAi`,
  `Real.strictMonoOn_deriv_airyAi`: on `[0, ∞)`, `Ai > 0` and `Ai′ < 0`, `Ai` is strictly
  decreasing and `Ai′` is strictly increasing.
* `Real.sqrt_mul_airyAi_lt_neg_deriv_airyAi`: the tail bound `√x Ai(x) < −Ai′(x)` for `x ≥ 0`; in
  particular `Ai(x) ≤ −Ai′(x)` for `x ≥ 1` (`Real.airyAi_le_neg_deriv_airyAi`).
* `Real.strictAntiOn_exp_airyZeta_mul_airyAi`, `Real.airyAi_le_airyAi_zero_mul_exp_neg_airyZeta`:
  `e^{ζ} Ai` is strictly decreasing on `[0, ∞)`, where `ζ = (2/3) x^{3/2}` is `Real.airyZeta`, so
  `Ai(x) ≤ Ai(0) e^{−ζ}` there.
* `Real.airyAi_le_airyAi_zero_mul_exp_neg_mul`: `Ai(x) ≤ Ai(0) e^{−k x}` for every rate `k`, once
  `√x ≥ 3k/2`.
* `Real.tendsto_deriv_airyAi_atTop`: `Ai′(x) → 0` as `x → ∞`.
* `Real.exists_abs_airyAi_le_mul_exp_neg`: `|Ai(x)|` and `|Ai′(x)|` are at most `C e^{−x}` on
  `[s, ∞)`, for a constant `C` depending on `s`.
* `TauCeti.superexponentialDecay_airyAi`, `TauCeti.superexponentialDecay_deriv_airyAi`: `Ai` and
  `Ai′` are `O(e^{−k x})` at `∞` for every `k`.
* `Real.exists_forall_abs_airyAi_le`: `Ai` is bounded on `ℝ`.
* `TauCeti.eq_smul_real_airyAi`: a real solution of `w'' = x w` with `w(x) → 0` as `x → ∞` is
  `w(0) Ai(0)⁻¹ Ai`; by `TauCeti.eq_real_airy_combination` it is a combination of `Ai` and `Bi`,
  and `Bi → ∞`.

## References

* NIST Digital Library of Mathematical Functions, §§9.2, 9.5, 9.7, <https://dlmf.nist.gov/9.2>,
  <https://dlmf.nist.gov/9.5>, <https://dlmf.nist.gov/9.7>.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-! ### Decay of `Ai` from its ray integrals -/

/-- On the ray through `c` with `c³ = −1` and `‖c‖ = 1`, the integrand of the ray integral of `Ai`
at a real point `x` has modulus `exp(−r³/3 − x Re(c) r)`. -/
private theorem norm_ray_integrand {c : ℂ} (hc : c ^ 3 = -1) (hc' : ‖c‖ = 1) (x r : ℝ) :
    ‖c * cexp (((r : ℂ) * c) ^ 3 / 3 - (x : ℂ) * ((r : ℂ) * c))‖ =
      Real.exp (-(r ^ 3 / 3) - x * c.re * r) := by
  rw [norm_mul, hc', one_mul, Complex.norm_exp, mul_pow, hc]
  congr 1
  simp [Complex.mul_re, ← Complex.ofReal_pow]
  ring

/-- For `c³ = −1`, `‖c‖ = 1` and `Re c = 1/2`, the ray integral through `c` at `x > 0` has modulus
at most `2/x`. -/
private theorem norm_integral_ray_le {c : ℂ} (hc : c ^ 3 = -1) (hc' : ‖c‖ = 1)
    (hre : c.re = 1 / 2) {x : ℝ} (hx : 0 < x) :
    ‖∫ r in Ioi (0 : ℝ), c * cexp (((r : ℂ) * c) ^ 3 / 3 - (x : ℂ) * ((r : ℂ) * c))‖ ≤ 2 / x := by
  have hint := integrableOn_exp_mul_Ioi (a := -(x / 2)) (by linarith) 0
  calc _ ≤ ∫ r in Ioi (0 : ℝ), Real.exp (-(x / 2) * r) :=
        norm_integral_le_of_norm_le hint (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by
          rw [norm_ray_integrand hc hc', hre, Real.exp_le_exp]
          have : 0 ≤ r ^ 3 := pow_nonneg (le_of_lt hr) 3
          linarith)
    _ = 2 / x := by
        rw [integral_exp_mul_Ioi (by linarith), mul_zero, Real.exp_zero]
        field_simp

/-- `|Ai(x)| ≤ 2/(π x)` for `x > 0`. -/
theorem _root_.Real.abs_airyAi_le {x : ℝ} (hx : 0 < x) : |Real.airyAi x| ≤ 2 / (π * x) := by
  have hn₁ : ‖cexp (π * I / 3)‖ = 1 := by simp [Complex.norm_exp]
  have hn₂ : ‖cexp (-(π * I / 3))‖ = 1 := by simp [Complex.norm_exp]
  have hr₁ : (cexp (π * I / 3)).re = 1 / 2 := by simp [exp_pi_mul_I_div_three]
  have hr₂ : (cexp (-(π * I / 3))).re = 1 / 2 := by simp [exp_neg_pi_mul_I_div_three]
  have h₁ := norm_integral_ray_le exp_pi_mul_I_div_three_pow_three hn₁ hr₁ hx
  have h₂ := norm_integral_ray_le exp_neg_pi_mul_I_div_three_pow_three hn₂ hr₂ hx
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Real.ofReal_real_airyAi, airyAi_eq_ray_integral,
    norm_mul]
  have h2π : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    simp [abs_of_pos Real.pi_pos]
  rw [h2π]
  calc _ ≤ (2 * π)⁻¹ * (2 / x + 2 / x) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) (by positivity)
    _ = 2 / (π * x) := by
        field_simp
        ring

/-- `Ai(x) → 0` as `x → ∞`. -/
theorem _root_.Real.tendsto_airyAi_atTop : Tendsto Real.airyAi atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 2 / (π * x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop Real.pi_pos)
  refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun x hx => ?_) h
  rw [Real.norm_eq_abs]
  exact Real.abs_airyAi_le hx

/-! ### Sign and monotonicity of `Ai` and `Ai′` on `[0, ∞)` -/

/-- `Ai` has no zero on `[0, ∞)`. -/
private theorem real_airyAi_ne_zero {x : ℝ} (hx : 0 ≤ x) : Real.airyAi x ≠ 0 := by
  set A := Real.airyAi
  have hA (y : ℝ) : HasDerivAt A (deriv A y) y := (Real.differentiable_airyAi y).hasDerivAt
  -- `(Ai²)′ = 2 Ai Ai′` has derivative `2 (Ai′² + y Ai²) ≥ 0` on `[0, ∞)`, so `Ai²` is convex
  -- there, and, tending to `0`, it is antitone.
  have hsq (y : ℝ) : HasDerivAt (fun t => A t * A t) (2 * (A y * deriv A y)) y :=
    ((hA y).mul (hA y)).congr_deriv (by ring)
  have hsq' (y : ℝ) : HasDerivAt (fun t => 2 * (A t * deriv A t))
      (2 * (deriv A y * deriv A y + A y * (y * A y))) y :=
    (((hA y).mul (Real.hasDerivAt_deriv_airyAi y)).const_mul 2)
  have hmono : MonotoneOn (fun t => 2 * (A t * deriv A t)) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun y _ => (hsq' y).continuousAt.continuousWithinAt)
      (fun y _ => (hsq' y).hasDerivWithinAt)
      (fun y hy => by
        rw [interior_Ici] at hy
        have : 0 ≤ y * (A y * A y) := mul_nonneg (le_of_lt hy) (mul_self_nonneg _)
        nlinarith [mul_self_nonneg (deriv A y)])
  have hlim : Tendsto (fun t => A t * A t) atTop (𝓝 0) := by
    simpa using Real.tendsto_airyAi_atTop.mul Real.tendsto_airyAi_atTop
  have hanti : AntitoneOn (fun t => A t * A t) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun y _ => (hsq y).continuousAt.continuousWithinAt)
      (fun y _ => (hsq y).hasDerivWithinAt)
      (fun y hy => by
        rw [interior_Ici] at hy
        exact nonpos_of_monotoneOn_of_isBoundedUnder (f' := fun t => 2 * (A t * deriv A t))
          (le_of_lt hy) (fun t _ => hsq t) hmono hlim.isBoundedUnder_le)
  -- A zero at `x` would make `Ai` vanish on `[x, ∞)`, but `Ai` is not identically `0` near `x + 1`.
  intro h0
  have hzero (y : ℝ) (hy : x ≤ y) : A y = 0 := by
    have h := hanti (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans hy)) hy
    simp only [h0, mul_zero] at h
    exact mul_self_eq_zero.mp (le_antisymm h (mul_self_nonneg _))
  exact Real.frequently_airyAi_ne_zero (x + 1) <|
    (eventually_ge_nhds (lt_add_one x)).mono fun y hy => not_not.2 (hzero y hy)

/-- `Ai(x) > 0` for `x ≥ 0`. -/
theorem _root_.Real.airyAi_pos {x : ℝ} (hx : 0 ≤ x) : 0 < Real.airyAi x := by
  by_contra! h
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx
    Real.differentiable_airyAi.continuous.continuousOn ⟨h, realAiryAi_zero_pos.le⟩
  exact real_airyAi_ne_zero hy.1 hy0

/-- `Ai′` is strictly increasing on `[0, ∞)`, where `Ai'' = x Ai > 0`. -/
theorem _root_.Real.strictMonoOn_deriv_airyAi : StrictMonoOn (deriv Real.airyAi) (Ici 0) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (fun y _ => (Real.hasDerivAt_deriv_airyAi y).continuousAt.continuousWithinAt)
    (fun y _ => (Real.hasDerivAt_deriv_airyAi y).hasDerivWithinAt)
    (fun y hy => by
      rw [interior_Ici] at hy
      exact mul_pos hy (Real.airyAi_pos (le_of_lt hy)))

/-- `Ai′(x) < 0` for `x ≥ 0`. -/
theorem _root_.Real.deriv_airyAi_neg {x : ℝ} (hx : 0 ≤ x) : deriv Real.airyAi x < 0 := by
  have h := nonpos_of_monotoneOn_of_isBoundedUnder (by linarith : (0 : ℝ) ≤ x + 1)
    (fun y _ => (Real.differentiable_airyAi y).hasDerivAt)
    Real.strictMonoOn_deriv_airyAi.monotoneOn Real.tendsto_airyAi_atTop.isBoundedUnder_le
  exact (Real.strictMonoOn_deriv_airyAi (mem_Ici.mpr hx) (mem_Ici.mpr (by linarith))
    (by linarith)).trans_le h

/-- `Ai` is strictly decreasing on `[0, ∞)`. -/
theorem _root_.Real.strictAntiOn_airyAi : StrictAntiOn Real.airyAi (Ici 0) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
    Real.differentiable_airyAi.continuous.continuousOn
    (fun y _ => (Real.differentiable_airyAi y).hasDerivAt.hasDerivWithinAt)
    (fun y hy => by
      rw [interior_Ici] at hy
      exact Real.deriv_airyAi_neg (le_of_lt hy))

/-! ### The tail bound -/

/-- `e^{−ζ} (Ai′ + √x Ai)` has derivative `e^{−ζ} Ai/(2√x)` at `x > 0`. -/
private theorem hasDerivAt_exp_neg_airyZeta_mul {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Real.exp (-Real.airyZeta t) * (deriv Real.airyAi t + √t * Real.airyAi t))
      (Real.exp (-Real.airyZeta x) * (Real.airyAi x / (2 * √x))) x := by
  have h := ((Real.hasDerivAt_airyZeta x).neg.exp).mul ((Real.hasDerivAt_deriv_airyAi x).add
    ((Real.hasDerivAt_sqrt hx.ne').mul (Real.differentiable_airyAi x).hasDerivAt))
  refine h.congr_deriv ?_
  have hxx : √x * √x = x := Real.mul_self_sqrt hx.le
  simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
  linear_combination (-(Real.exp (-Real.airyZeta x) * Real.airyAi x)) * hxx

/-- `e^{−ζ} (Ai′ + √x Ai) → 0` as `x → ∞`. -/
private theorem tendsto_exp_neg_airyZeta_mul :
    Tendsto (fun t => Real.exp (-Real.airyZeta t) * (deriv Real.airyAi t + √t * Real.airyAi t))
      atTop (𝓝 0) := by
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp Real.tendsto_airyZeta_atTop)
    |>.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le (a := -deriv Real.airyAi 0 +
      2 / π) ((eventually_ge_atTop 1).mono fun t ht => ?_))
  -- `Ai′(0) ≤ Ai′(t) < 0`, and `|√t Ai(t)| ≤ t |Ai(t)| ≤ 2/π` for `t ≥ 1`.
  have ht0 : (0 : ℝ) < t := by linarith
  have h₁ := Real.strictMonoOn_deriv_airyAi.monotoneOn (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr ht0.le) ht0.le
  have h₂ := Real.deriv_airyAi_neg ht0.le
  have h₃ := Real.abs_airyAi_le ht0
  have hst : √t ≤ t := (Real.sqrt_le_left ht0.le).mpr (by nlinarith)
  have h₄ : |√t * Real.airyAi t| ≤ 2 / π := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)]
    calc √t * |Real.airyAi t| ≤ t * (2 / (π * t)) :=
          mul_le_mul hst h₃ (abs_nonneg _) ht0.le
      _ = 2 / π := by field_simp
  simp only [Function.comp_apply, Real.norm_eq_abs]
  calc _ ≤ |deriv Real.airyAi t| + |√t * Real.airyAi t| := abs_add_le _ _
    _ ≤ _ := by
        rw [abs_of_neg h₂]
        linarith

/-- **The tail bound**: `√x Ai(x) < −Ai′(x)` for `x ≥ 0`. -/
theorem _root_.Real.sqrt_mul_airyAi_lt_neg_deriv_airyAi {x : ℝ} (hx : 0 ≤ x) :
    √x * Real.airyAi x < -deriv Real.airyAi x := by
  -- `e^{−ζ} (Ai′ + √x Ai)` is strictly increasing on `[0, ∞)` with limit `0`.
  have hcont : Continuous fun t =>
      Real.exp (-Real.airyZeta t) * (deriv Real.airyAi t + √t * Real.airyAi t) := by
    exact (Real.continuous_exp.comp Real.continuous_airyZeta.neg).mul
      (Real.differentiable_deriv_airyAi.continuous.add
        (Real.continuous_sqrt.mul Real.differentiable_airyAi.continuous))
  have h := lt_of_tendsto_atTop_of_hasDerivAt_neg (x := x)
    (f := fun t => -(Real.exp (-Real.airyZeta t) * (deriv Real.airyAi t + √t * Real.airyAi t)))
    hcont.neg.continuousOn
    (fun y hy => (hasDerivAt_exp_neg_airyZeta_mul (hx.trans_lt hy)).neg)
    (by simpa using tendsto_exp_neg_airyZeta_mul.neg)
    (fun y hy => by
      have := Real.airyAi_pos (hx.trans hy.le)
      have := Real.sqrt_pos.mpr (hx.trans_lt hy)
      have := Real.exp_pos (-Real.airyZeta y)
      simp only [neg_lt_zero]
      positivity)
  have hneg : deriv Real.airyAi x + √x * Real.airyAi x < 0 :=
    neg_of_mul_neg_right (by simpa using h) (Real.exp_pos _).le
  linarith

/-- `Ai(x) ≤ −Ai′(x)` for `x ≥ 1`. -/
theorem _root_.Real.airyAi_le_neg_deriv_airyAi {x : ℝ} (hx : 1 ≤ x) :
    Real.airyAi x ≤ -deriv Real.airyAi x :=
  (le_mul_of_one_le_left (Real.airyAi_pos (by linarith)).le (Real.one_le_sqrt.2 hx)).trans
    (Real.sqrt_mul_airyAi_lt_neg_deriv_airyAi (by linarith)).le

/-- `e^{ζ} Ai` is strictly decreasing on `[0, ∞)`. -/
theorem _root_.Real.strictAntiOn_exp_airyZeta_mul_airyAi :
    StrictAntiOn (fun x => Real.exp (Real.airyZeta x) * Real.airyAi x) (Ici 0) := by
  have hd (y : ℝ) : HasDerivAt (fun x => Real.exp (Real.airyZeta x) * Real.airyAi x)
      (Real.exp (Real.airyZeta y) * (deriv Real.airyAi y + √y * Real.airyAi y)) y :=
    ((Real.hasDerivAt_airyZeta y).exp.mul (Real.differentiable_airyAi y).hasDerivAt).congr_deriv
      (by ring)
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => (hd y).hasDerivWithinAt)
    (fun y hy => mul_neg_of_pos_of_neg (Real.exp_pos _) ?_)
  rw [interior_Ici] at hy
  linarith [Real.sqrt_mul_airyAi_lt_neg_deriv_airyAi (le_of_lt hy)]

/-- `Ai(x) ≤ Ai(0) e^{−ζ}` for `x ≥ 0`. -/
theorem _root_.Real.airyAi_le_airyAi_zero_mul_exp_neg_airyZeta {x : ℝ} (hx : 0 ≤ x) :
    Real.airyAi x ≤ Real.airyAi 0 * Real.exp (-Real.airyZeta x) := by
  have h := Real.strictAntiOn_exp_airyZeta_mul_airyAi.antitoneOn (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr hx) hx
  simp only [Real.airyZeta_zero, Real.exp_zero, one_mul] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  simpa [mul_comm] using h

/-- **`Ai` decays faster than every exponential**: `Ai(x) ≤ Ai(0) e^{−k x}` for every rate `k`, once
`x ≥ 0` and `√x ≥ 3k/2`. -/
theorem _root_.Real.airyAi_le_airyAi_zero_mul_exp_neg_mul {k x : ℝ} (hx : 0 ≤ x)
    (hk : 3 * k / 2 ≤ √x) : Real.airyAi x ≤ Real.airyAi 0 * Real.exp (-(k * x)) := by
  -- `ζ(x) = (2/3) x √x` is at least `k x`.
  have hζ : k * x ≤ Real.airyZeta x := by
    rw [Real.airyZeta_def, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add' hx (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
    linarith [mul_le_mul_of_nonneg_left hk hx]
  have := (Real.airyAi_pos le_rfl).le
  exact (Real.airyAi_le_airyAi_zero_mul_exp_neg_airyZeta hx).trans (by gcongr)

/-- `−Ai′(x) ≤ Ai(x − 1)` for `x ≥ 1`, by the convexity of `Ai` on `[0, ∞)`. -/
theorem _root_.Real.neg_deriv_airyAi_le_airyAi_sub_one {x : ℝ} (hx : 1 ≤ x) :
    -deriv Real.airyAi x ≤ Real.airyAi (x - 1) := by
  obtain ⟨ξ, hξ, h⟩ := exists_deriv_eq_slope Real.airyAi (sub_one_lt x)
    Real.differentiable_airyAi.continuous.continuousOn
    Real.differentiable_airyAi.differentiableOn
  have hmono := Real.strictMonoOn_deriv_airyAi (mem_Ici.mpr (by linarith [hξ.1]))
    (mem_Ici.mpr (by linarith)) hξ.2
  rw [h, sub_sub_cancel, div_one] at hmono
  linarith [Real.airyAi_pos (by linarith : 0 ≤ x)]

/-- `Ai′(x) → 0` as `x → ∞`. -/
theorem _root_.Real.tendsto_deriv_airyAi_atTop : Tendsto (deriv Real.airyAi) atTop (𝓝 0) := by
  have h : Tendsto (fun x ↦ -Real.airyAi (x - 1)) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using (Real.tendsto_airyAi_atTop.comp
      (tendsto_atTop_add_const_right _ (-1) tendsto_id)).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with x hx
    linarith [Real.neg_deriv_airyAi_le_airyAi_sub_one hx]
  · filter_upwards [eventually_ge_atTop 0] with x hx using (Real.deriv_airyAi_neg hx).le

/-- On every half-line `[s, ∞)`, `|Ai(x)|` and `|Ai′(x)|` are at most `C e^{−x}` for a constant
`C` depending on `s`. -/
theorem _root_.Real.exists_abs_airyAi_le_mul_exp_neg (s : ℝ) :
    ∃ C, ∀ x, s ≤ x → |Real.airyAi x| ≤ C * Real.exp (-x) ∧
      |deriv Real.airyAi x| ≤ C * Real.exp (-x) := by
  have hcont : Continuous fun x ↦ Real.exp x * (|Real.airyAi x| + |deriv Real.airyAi x|) := by
    have h₀ := Real.differentiable_airyAi.continuous
    have h₁ := Real.differentiable_deriv_airyAi.continuous
    fun_prop
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := s) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  -- `e^y Ai(y) ≤ Ai(0) e^{1/3}` on `[0, ∞)`, from `Ai(y) ≤ Ai(0) e^{-ζ}` and `y ≤ ζ + 1/3`
  have hle {y : ℝ} (hy : 0 ≤ y) :
      Real.exp y * Real.airyAi y ≤ Real.airyAi 0 * Real.exp (1 / 3) := by
    have := (realAiryAi_zero_pos).le
    calc Real.exp y * Real.airyAi y
        ≤ Real.exp y * (Real.airyAi 0 * Real.exp (-Real.airyZeta y)) :=
          mul_le_mul_of_nonneg_left (Real.airyAi_le_airyAi_zero_mul_exp_neg_airyZeta hy)
            (Real.exp_pos y).le
      _ = Real.airyAi 0 * Real.exp (y + -Real.airyZeta y) := by rw [Real.exp_add]; ring
      _ ≤ Real.airyAi 0 * Real.exp (1 / 3) := by
          gcongr
          linarith [Real.le_airyZeta_add_third y]
  refine ⟨max C₁ (Real.airyAi 0 * Real.exp (1 / 3) * (1 + Real.exp 1)), fun x hx ↦ ?_⟩
  have key : Real.exp x * (|Real.airyAi x| + |deriv Real.airyAi x|) ≤
      max C₁ (Real.airyAi 0 * Real.exp (1 / 3) * (1 + Real.exp 1)) := by
    rcases le_total x 1 with hx1 | hx1
    · have h := hC₁ x ⟨hx, hx1⟩
      rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans (h.trans (le_max_left _ _))
    · refine le_trans ?_ (le_max_right _ _)
      have h0 : 0 ≤ x := by linarith
      rw [abs_of_pos (Real.airyAi_pos h0), abs_of_neg (Real.deriv_airyAi_neg h0)]
      -- `-Ai′(x) ≤ Ai(x - 1)` and `e^x Ai(x - 1) = e · e^{x-1} Ai(x - 1)`
      have h1 := mul_le_mul_of_nonneg_left (Real.neg_deriv_airyAi_le_airyAi_sub_one hx1)
        (Real.exp_pos x).le
      have h2 := mul_le_mul_of_nonneg_left (hle (sub_nonneg.mpr hx1)) (Real.exp_pos 1).le
      have h3 : Real.exp x * Real.airyAi (x - 1) =
          Real.exp 1 * (Real.exp (x - 1) * Real.airyAi (x - 1)) := by
        rw [← mul_assoc, ← Real.exp_add, add_sub_cancel]
      linarith [hle h0]
  have hS : |Real.airyAi x| + |deriv Real.airyAi x| ≤
      max C₁ (Real.airyAi 0 * Real.exp (1 / 3) * (1 + Real.exp 1)) * Real.exp (-x) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos x)]
    exact key
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hS,
    (le_add_of_nonneg_left (abs_nonneg _)).trans hS⟩

/-- `Ai` decays superexponentially. -/
theorem superexponentialDecay_airyAi : SuperexponentialDecay Real.airyAi := by
  refine .intro Real.differentiable_airyAi.continuous fun k ↦ ?_
  refine IsBigO.of_bound (Real.airyAi 0) ?_
  filter_upwards [eventually_ge_atTop 0,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (3 * k / 2)] with x hx hk
  rw [Real.norm_eq_abs, abs_of_pos (Real.airyAi_pos hx), Real.norm_eq_abs, Real.abs_exp]
  exact Real.airyAi_le_airyAi_zero_mul_exp_neg_mul hx hk

/-- `Ai′` decays superexponentially. -/
theorem superexponentialDecay_deriv_airyAi : SuperexponentialDecay (deriv Real.airyAi) := by
  refine .intro Real.differentiable_deriv_airyAi.continuous fun k ↦ ?_
  have h := (superexponentialDecay_airyAi.isBigO k).comp_tendsto
    (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
  refine (IsBigO.trans ?_ h).trans (IsBigO.of_bound (Real.exp k) (.of_forall fun x ↦ ?_))
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [one_mul, Real.norm_eq_abs, abs_of_neg (Real.deriv_airyAi_neg (by linarith))]
    exact (Real.neg_deriv_airyAi_le_airyAi_sub_one hx).trans (le_abs_self _)
  · simp only [Function.comp_apply, id_eq, Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add]
    exact le_of_eq (by ring_nf)

/-- **`Ai` is bounded on the real line.** -/
theorem _root_.Real.exists_forall_abs_airyAi_le : ∃ C, ∀ x, |Real.airyAi x| ≤ C := by
  obtain ⟨C, hC⟩ := Real.exists_abs_airyAi_le_mul_exp_neg (-1)
  -- For `x < 0` the energy `Ai(x)² - Ai′(x)² / x` has derivative `Ai′(x)² / x² ≥ 0`.
  set E : ℝ → ℝ := fun x ↦ Real.airyAi x ^ 2 - deriv Real.airyAi x ^ 2 / x
  have hE {x : ℝ} (hx : x < 0) : HasDerivAt E (deriv Real.airyAi x ^ 2 / x ^ 2) x := by
    have h₀ := (Real.differentiable_airyAi x).hasDerivAt.pow 2
    have h₁ := ((Real.hasDerivAt_deriv_airyAi x).pow 2).div (hasDerivAt_id x) hx.ne
    refine (h₀.sub h₁).congr_deriv ?_
    simp only [id_eq, Pi.pow_apply]
    field_simp [hx.ne]
    ring
  have hmono : MonotoneOn E (Iio 0) :=
    monotoneOn_of_deriv_nonneg (convex_Iio 0)
      (fun x hx ↦ (hE hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hE (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by rw [(hE (interior_subset hx)).deriv]; positivity
  refine ⟨max (C * Real.exp 1) (√(E (-1))), fun x ↦ ?_⟩
  rcases le_total (-1) x with hx | hx
  · have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0 (by norm_num)).1
    refine ((hC x hx).1.trans ?_).trans (le_max_left _ _)
    gcongr
    linarith
  · refine le_trans (Real.abs_le_sqrt ?_) (le_max_right _ _)
    have hx0 : x < 0 := by linarith
    refine le_trans ?_ (hmono hx0 (by norm_num : (-1 : ℝ) ∈ Iio 0) hx)
    have := div_nonpos_of_nonneg_of_nonpos (sq_nonneg (deriv Real.airyAi x)) hx0.le
    simp only [E]
    linarith

/-! ### The recessive solution -/

/-- **`Ai` is the recessive solution**: a real solution of Airy's equation `w'' = x w` that tends
to `0` at `+∞` is `w(0) Ai(0)⁻¹ Ai`. -/
theorem eq_smul_real_airyAi {w : ℝ → ℝ} (hw : Differentiable ℝ w)
    (hw' : ∀ x, HasDerivAt (deriv w) (x * w x) x) (hlim : Tendsto w atTop (𝓝 0)) :
    w = (w 0 / Real.airyAi 0) • Real.airyAi := by
  have hcomb := eq_real_airy_combination hw hw'
  set c₁ := π * (w 0 * deriv Real.airyBi 0 - deriv w 0 * Real.airyBi 0)
  set c₂ := π * (deriv w 0 * Real.airyAi 0 - w 0 * deriv Real.airyAi 0)
  -- The coefficient of `Bi` vanishes, since `Bi → ∞` while `w` and `Ai` tend to `0`.
  have hc₂ : c₂ = 0 := by
    by_contra hc₂
    have h : Tendsto (fun x => (w x - c₁ * Real.airyAi x) / c₂) atTop (𝓝 0) := by
      simpa using (hlim.sub (Real.tendsto_airyAi_atTop.const_mul c₁)).div_const c₂
    refine not_tendsto_nhds_of_tendsto_atTop Real.tendsto_airyBi_atTop 0 (h.congr fun x => ?_)
    rw [hcomb]
    field_simp
    ring
  have hA0 := realAiryAi_zero_pos.ne'
  have hc₁ : c₁ = w 0 / Real.airyAi 0 := by
    rw [eq_div_iff hA0]
    have := congrFun hcomb 0
    simp only [hc₂, zero_mul, add_zero] at this
    exact this.symm
  funext x
  rw [Pi.smul_apply, smul_eq_mul, ← hc₁, congrFun hcomb x, hc₂, zero_mul, add_zero]

end TauCeti
