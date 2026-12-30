/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.SinCosIntegral.Generalized
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.MellinTransform.Series
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Residue
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.LargeArgument
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi

/-!
# Integral representations of the generalized sine and cosine integrals

The integrals DLMF 8.21.4–8.21.7 of the generalized sine and cosine integrals `Si(a, z)`,
`Ci(a, z)` and of their tails `si(a, z)`, `ci(a, z)`, the sums `Si(a, z) + si(a, z)` and
`Ci(a, z) + ci(a, z)` (DLMF 8.21.8–8.21.9), and the limits on the positive axis
(DLMF 8.21.12–8.21.13).

## Main results

* `TauCeti.hasDerivAt_generalizedSinIntegralTail`, `TauCeti.hasDerivAt_generalizedCosIntegralTail`:
  `si(a, ·)` and `ci(a, ·)` have the derivatives `−z^{a−1} sin z` and `−z^{a−1} cos z` on the slit
  plane.
* `TauCeti.tendsto_generalizedSinIntegralTail_add_ofReal`,
  `TauCeti.tendsto_generalizedCosIntegralTail_add_ofReal`: for `Re a < 1` both tails tend to `0`
  along every horizontal ray `z + t`, `t → ∞`.
* `TauCeti.tendsto_integral_cpow_mul_sin_atTop`, `TauCeti.tendsto_integral_cpow_mul_cos_atTop`:
  DLMF 8.21.4–8.21.5, `si(a, z) = ∫_z^∞ t^{a−1} sin t dt` and `ci(a, z) = ∫_z^∞ t^{a−1} cos t dt`
  for `Re a < 1`, as improper integrals along the ray `z + t`, `t ≥ 0`, for `z` in the slit plane.
* `TauCeti.generalizedSinIntegral_eq_integral`, `TauCeti.generalizedCosIntegral_eq_integral`:
  DLMF 8.21.6–8.21.7, `Si(a, z) = ∫₀^z t^{a−1} sin t dt` for `−1 < Re a` and
  `Ci(a, z) = ∫₀^z t^{a−1} cos t dt` for `0 < Re a`, along the segment from `0` to `z`. The
  integrands are integrable (`TauCeti.intervalIntegrable_segment_cpow_mul_sin`,
  `TauCeti.intervalIntegrable_segment_cpow_mul_cos`).
* `TauCeti.generalizedSinIntegral_add_tail`, `TauCeti.generalizedCosIntegral_add_tail`:
  DLMF 8.21.8–8.21.9, `Si(a, z) + si(a, z) = Γ(a) sin(πa/2)` and
  `Ci(a, z) + ci(a, z) = Γ(a) cos(πa/2)` for `a ∉ −ℕ` and `z ≠ 0`;
  `TauCeti.generalizedSinIntegral_neg_two_mul_add_tail`,
  `TauCeti.generalizedCosIntegral_neg_two_mul_add_one_add_tail`: at the poles of `Γ` where
  `Si(·, z)`, resp. `Ci(·, z)`, is analytic, the sums are the limits
  `(−1)ⁿ π / (2 (2n)!)` at `a = −2n` and `−(−1)ⁿ π / (2 (2n + 1)!)` at `a = −(2n + 1)`.
* `TauCeti.tendsto_generalizedSinIntegral_atTop`, `TauCeti.tendsto_generalizedCosIntegral_atTop`:
  DLMF 8.21.12–8.21.13, `Si(a, x) → Γ(a) sin(πa/2)` and `Ci(a, x) → Γ(a) cos(πa/2)` as `x → ∞`,
  for `Re a < 1` and `a ∉ −ℕ`; `TauCeti.tendsto_generalizedSinIntegral_neg_two_mul_atTop` and
  `TauCeti.tendsto_generalizedCosIntegral_neg_two_mul_add_one_atTop` are the cases `a = −2n` and
  `a = −(2n + 1)`.

## References

* *NIST Digital Library of Mathematical Functions*, §8.21, <https://dlmf.nist.gov/8.21>.

The statements follow B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/IncompleteGamma/SineCosine/GeneralizedIntegrals.lean` and
`DLMF/IncompleteGamma/SineCosine/GammaRepresentations.lean`. As there, the ray integrals come from
the derivatives of the tails, the segment integrals from termwise integration of the power series,
and the exceptional orders from continuity in `a`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology Nat

namespace TauCeti

/-! ### Derivatives of the tails -/

/-- The derivative of `e^{ca} Γ(a, z e^{-c})` in `z` is `−z^{a−1} e^{−z e^{−c}}`. -/
private theorem hasDerivAt_exp_mul_upperIncompleteGammaLog_log_sub (a c : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasDerivAt (fun u ↦ cexp (c * a) * upperIncompleteGammaLog a (Complex.log u - c))
      (-(z ^ (a - 1) * cexp (-(z * cexp (-c))))) z := by
  have hz0 := slitPlane_ne_zero hz
  have h := ((hasDerivAt_upperIncompleteGammaLog a (Complex.log z - c)).comp z
    ((Complex.hasDerivAt_log hz).sub_const c)).const_mul (cexp (c * a))
  refine h.congr_deriv ?_
  have hexp : cexp (Complex.log z - c) = z * cexp (-c) := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_log hz0]
  have hsplit : cexp (a * (Complex.log z - c) - z * cexp (-c)) =
      cexp (-(c * a)) * z ^ a * cexp (-(z * cexp (-c))) := by
    rw [cpow_def_of_ne_zero hz0, ← Complex.exp_add, ← Complex.exp_add]
    ring_nf
  have hc : cexp (c * a) * cexp (-(c * a)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hpow : z ^ (a - 1) = z ^ a * z⁻¹ := by
    rw [cpow_sub _ _ hz0, cpow_one, div_eq_mul_inv]
  rw [hexp, hsplit, hpow]
  linear_combination -(z ^ a * cexp (-(z * cexp (-c))) * z⁻¹) * hc

/-- The two summands `e^{±πia/2} Γ(a, z e^{∓πi/2})` of the tails have the derivatives
`−z^{a−1} e^{±iz}` on the slit plane. -/
private theorem hasDerivAt_rotatedGamma (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun u ↦ cexp (π * I * a / 2) *
      upperIncompleteGammaLog a (Complex.log u - π * I / 2)) (-(z ^ (a - 1) * cexp (z * I))) z ∧
    HasDerivAt (fun u ↦ cexp (-(π * I * a / 2)) *
      upperIncompleteGammaLog a (Complex.log u + π * I / 2))
      (-(z ^ (a - 1) * cexp (-z * I))) z := by
  constructor
  · have h := hasDerivAt_exp_mul_upperIncompleteGammaLog_log_sub a (π / 2 * I) hz
    rw [Complex.exp_neg (π / 2 * I), exp_pi_div_two_mul_I, inv_I, mul_neg, neg_neg] at h
    convert h using 5 <;> ring
  · have h := hasDerivAt_exp_mul_upperIncompleteGammaLog_log_sub a (-(π / 2 * I)) hz
    rw [neg_neg, exp_pi_div_two_mul_I, ← neg_mul z I] at h
    convert h using 5 <;> ring

/-- `si(a, ·)` has the derivative `−z^{a−1} sin z` on the slit plane. -/
theorem hasDerivAt_generalizedSinIntegralTail (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (generalizedSinIntegralTail a) (-(z ^ (a - 1) * Complex.sin z)) z := by
  obtain ⟨h₁, h₂⟩ := hasDerivAt_rotatedGamma a hz
  rw [funext (generalizedSinIntegralTail_def a)]
  refine ((h₁.sub h₂).div_const (2 * I)).congr_deriv ?_
  rw [Complex.sin, div_eq_iff (mul_ne_zero two_ne_zero I_ne_zero)]
  linear_combination (z ^ (a - 1) * (cexp (-z * I) - cexp (z * I))) * I_sq

/-- `ci(a, ·)` has the derivative `−z^{a−1} cos z` on the slit plane. -/
theorem hasDerivAt_generalizedCosIntegralTail (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (generalizedCosIntegralTail a) (-(z ^ (a - 1) * Complex.cos z)) z := by
  obtain ⟨h₁, h₂⟩ := hasDerivAt_rotatedGamma a hz
  rw [funext (generalizedCosIntegralTail_def a)]
  refine ((h₁.add h₂).div_const 2).congr_deriv ?_
  rw [Complex.cos]
  ring

/-! ### Limits of the tails along horizontal rays -/

/-- For `Re a < 1`, `Γ(a, (z + t) e^{c}) → 0` as `t → ∞` on the sheets `c = ±πi/2`. -/
private theorem tendsto_upperIncompleteGammaLog_log_add_ofReal {a : ℂ} (ha : a.re < 1) (z : ℂ)
    {c : ℂ} (hc : c = π * I / 2 ∨ c = -(π * I / 2)) :
    Tendsto (fun t : ℝ ↦ upperIncompleteGammaLog a (Complex.log (z + t) + c)) atTop (𝓝 0) := by
  have hre := tendsto_re_log_add_ofReal_atTop z
  have him := tendsto_im_log_add_ofReal_atTop z
  have hcre : c.re = 0 := by rcases hc with rfl | rfl <;> simp
  have hcim : |c.im| ≤ π / 2 := by
    rcases hc with rfl | rfl <;> simp [abs_of_pos Real.pi_div_two_pos]
  have hcexp (t : ℝ) (ht : z + t ≠ 0) :
      (cexp (Complex.log (z + t) + c)).re = (z * cexp c).re := by
    have hc' : (cexp c).re = 0 := by
      rcases hc with rfl | rfl <;> simp [Complex.exp_re]
    rw [Complex.exp_add, Complex.exp_log ht, add_mul, add_re, re_ofReal_mul, hc', mul_zero,
      add_zero]
  have hw : Tendsto (fun t : ℝ ↦ Complex.log (z + t) + c) atTop
      (comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 2 - π / 2}) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 (by simpa [Function.comp_def, hcre] using hre),
      tendsto_principal.2 ?_⟩
    filter_upwards [him.eventually (Metric.ball_mem_nhds 0 (half_pos Real.pi_pos))] with t ht
    rw [dist_zero_right, Real.norm_eq_abs] at ht
    rw [add_im]
    linarith [abs_add_le (Complex.log (z + t)).im c.im]
  -- `e^{(1−a)w + e^w} Γ(a, e^w)` is bounded, and `e^{−(1−a)w − e^w}` tends to `0`
  have hbdd := ((hasAsymptoticExpansion_upperIncompleteGammaLog a (half_pos Real.pi_pos)).isBigO
    0).comp_tendsto hw
  have hexp : Tendsto (fun t : ℝ ↦ cexp (-((1 - a) * (Complex.log (z + t) + c) +
      cexp (Complex.log (z + t) + c)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Complex.norm_exp]
    refine Real.tendsto_exp_atBot.comp ?_
    have h₁ := hre.const_mul_atTop (sub_pos.2 ha)
    have h₂ : Tendsto (fun t : ℝ ↦ a.im * ((Complex.log (z + t)).im + c.im) + (z * cexp c).re)
        atTop (𝓝 (a.im * (0 + c.im) + (z * cexp c).re)) :=
      ((him.add_const c.im).const_mul a.im).add_const _
    refine (tendsto_neg_atTop_atBot.comp (h₁.atTop_add h₂)).congr' ?_
    filter_upwards [hre.eventually_gt_atTop 0] with t ht
    have hz : z + t ≠ 0 := fun h ↦ by simp [h] at ht
    rw [Function.comp_apply, neg_re, add_re, hcexp t hz, mul_re (1 - a), sub_re,
      sub_im, one_re, one_im, add_re, add_im, hcre]
    ring
  simp only [Function.comp_def, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero,
    zero_mul, neg_zero, Complex.exp_zero] at hbdd
  refine ((hbdd.mul (Asymptotics.isBigO_refl _ _)).trans_tendsto
    (by simpa only [one_mul] using hexp)).congr fun t ↦ ?_
  rw [mul_right_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- For `Re a < 1`, `si(a, z + t) → 0` as `t → ∞`. -/
theorem tendsto_generalizedSinIntegralTail_add_ofReal {a : ℂ} (ha : a.re < 1) (z : ℂ) :
    Tendsto (fun t : ℝ ↦ generalizedSinIntegralTail a (z + t)) atTop (𝓝 0) := by
  have hp := tendsto_upperIncompleteGammaLog_log_add_ofReal ha z (.inl rfl)
  have hm := tendsto_upperIncompleteGammaLog_log_add_ofReal ha z (.inr rfl)
  simpa only [generalizedSinIntegralTail_def, sub_eq_add_neg, mul_zero, neg_zero, add_zero,
    zero_div] using ((hm.const_mul (cexp (π * I * a / 2))).sub
      (hp.const_mul (cexp (-(π * I * a / 2))))).div_const (2 * I)

/-- For `Re a < 1`, `ci(a, z + t) → 0` as `t → ∞`. -/
theorem tendsto_generalizedCosIntegralTail_add_ofReal {a : ℂ} (ha : a.re < 1) (z : ℂ) :
    Tendsto (fun t : ℝ ↦ generalizedCosIntegralTail a (z + t)) atTop (𝓝 0) := by
  have hp := tendsto_upperIncompleteGammaLog_log_add_ofReal ha z (.inl rfl)
  have hm := tendsto_upperIncompleteGammaLog_log_add_ofReal ha z (.inr rfl)
  simpa only [generalizedCosIntegralTail_def, sub_eq_add_neg, mul_zero, add_zero,
    zero_div] using ((hm.const_mul (cexp (π * I * a / 2))).add
      (hp.const_mul (cexp (-(π * I * a / 2))))).div_const 2

/-! ### DLMF 8.21.4–8.21.5 -/

/-- If `F` tends to `0` along the ray `z + t`, `z ∈ slitPlane`, and has the derivative
`−u^{a−1} f(u)` on the slit plane, then `∫₀^T (z + t)^{a−1} f(z + t) dt → F(z)`. -/
private theorem tendsto_integral_cpow_mul_atTop {a z : ℂ} (hz : z ∈ slitPlane) {F f : ℂ → ℂ}
    (hF : ∀ u ∈ slitPlane, HasDerivAt F (-(u ^ (a - 1) * f u)) u)
    (hlim : Tendsto (fun t : ℝ ↦ F (z + t)) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (z + t) ^ (a - 1) * f (z + t)) atTop (𝓝 (F z)) := by
  have hmem {t : ℝ} (ht : 0 ≤ t) : z + t ∈ slitPlane := by
    rcases hz with h | h
    · exact .inl (by rw [add_re, ofReal_re]; positivity)
    · exact .inr (by simpa using h)
  have h := hlim.const_sub (F z)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  have hderiv (t : ℝ) (ht : t ∈ uIcc 0 T) :
      HasDerivAt (fun t : ℝ ↦ -F (z + t)) ((z + t) ^ (a - 1) * f (z + t)) t := by
    rw [uIcc_of_le hT] at ht
    exact ((hF _ (hmem ht.1)).comp_const_add z (t : ℂ)).comp_ofReal.fun_neg.congr_deriv
      (neg_neg _)
  -- the integrand is `−F′` along the ray, and `F′` is holomorphic
  have hcont : ContinuousOn (fun t : ℝ ↦ (z + t) ^ (a - 1) * f (z + t)) (uIcc 0 T) := by
    have hF' : ContinuousOn (deriv F) slitPlane := (DifferentiableOn.deriv (fun u hu ↦
      (hF u hu).differentiableAt.differentiableWithinAt) isOpen_slitPlane).continuousOn
    rw [uIcc_of_le hT]
    refine (hF'.neg.comp (by fun_prop : ContinuousOn (fun t : ℝ ↦ z + (t : ℂ)) (Icc 0 T))
      fun t ht ↦ hmem ht.1).congr fun t ht ↦ ?_
    simp [(hF _ (hmem ht.1)).deriv]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [ofReal_zero, add_zero]
  ring

/-- **DLMF 8.21.4**: `si(a, z) = ∫_z^∞ t^{a−1} sin t dt` for `Re a < 1` and `z` in the slit plane,
as an improper integral along the horizontal ray `z + t`, `t ≥ 0`. -/
theorem tendsto_integral_cpow_mul_sin_atTop {a : ℂ} (ha : a.re < 1) {z : ℂ}
    (hz : z ∈ slitPlane) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (z + t) ^ (a - 1) * Complex.sin (z + t)) atTop
      (𝓝 (generalizedSinIntegralTail a z)) :=
  tendsto_integral_cpow_mul_atTop hz (fun _ ↦ hasDerivAt_generalizedSinIntegralTail a)
    (tendsto_generalizedSinIntegralTail_add_ofReal ha z)

/-- **DLMF 8.21.5**: `ci(a, z) = ∫_z^∞ t^{a−1} cos t dt` for `Re a < 1` and `z` in the slit plane,
as an improper integral along the horizontal ray `z + t`, `t ≥ 0`. -/
theorem tendsto_integral_cpow_mul_cos_atTop {a : ℂ} (ha : a.re < 1) {z : ℂ}
    (hz : z ∈ slitPlane) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (z + t) ^ (a - 1) * Complex.cos (z + t)) atTop
      (𝓝 (generalizedCosIntegralTail a z)) :=
  tendsto_integral_cpow_mul_atTop hz (fun _ ↦ hasDerivAt_generalizedCosIntegralTail a)
    (tendsto_generalizedCosIntegralTail_add_ofReal ha z)

/-! ### DLMF 8.21.6–8.21.7 -/

/-- The segment integral of `t^{a−1} f(t)` in terms of the integral over `[0, 1]`. -/
private theorem integral_segment_eq (a z : ℂ) (f : ℂ → ℂ) :
    ∫ s in (0 : ℝ)..1, z * ((s : ℂ) * z) ^ (a - 1) * f (s * z) =
      z * z ^ (a - 1) * ∫ s in (0 : ℝ)..1, (s : ℂ) ^ (a - 1) * f (s * z) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_uIoo fun s hs ↦ ?_
  rw [uIoo_of_le zero_le_one] at hs
  simp only [ofReal_mul_cpow hs.1.le]
  ring

/-- On `(0, 1)` the integrand of the segment integral is a multiple of `s^{a−1} f(s z)`. -/
private theorem intervalIntegrable_segment {a z : ℂ} {f : ℂ → ℂ}
    (h : IntervalIntegrable (fun s : ℝ ↦ (s : ℂ) ^ (a - 1) * f (s * z)) volume 0 1) :
    IntervalIntegrable (fun s : ℝ ↦ z * ((s : ℂ) * z) ^ (a - 1) * f (s * z)) volume 0 1 := by
  refine (h.const_mul (z * z ^ (a - 1))).congr fun s hs ↦ ?_
  rw [uIoc_of_le zero_le_one] at hs
  simp only [ofReal_mul_cpow hs.1.le]
  ring

/-- The power series of `sin (s z)` in `s`. -/
private theorem hasSum_sin_mul (s : ℝ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ (s : ℂ) ^ (2 * k + 1) * ((-1) ^ k * z ^ (2 * k + 1) / (2 * k + 1)!))
      (Complex.sin (s * z)) :=
  (Complex.hasSum_sin (s * z)).congr_fun fun k ↦ by rw [mul_pow]; ring

/-- The power series of `cos (s z)` in `s`. -/
private theorem hasSum_cos_mul (s : ℝ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ (s : ℂ) ^ (2 * k) * ((-1) ^ k * z ^ (2 * k) / (2 * k)!))
      (Complex.cos (s * z)) :=
  (Complex.hasSum_cos (s * z)).congr_fun fun k ↦ by rw [mul_pow]; ring

/-- For `−1 < Re a` the integrand of DLMF 8.21.6 on the segment from `0` to `z` is integrable. -/
theorem intervalIntegrable_segment_cpow_mul_sin {a : ℂ} (ha : -1 < a.re) (z : ℂ) :
    IntervalIntegrable (fun s : ℝ ↦ z * ((s : ℂ) * z) ^ (a - 1) * Complex.sin ((s : ℂ) * z))
      volume 0 1 :=
  intervalIntegrable_segment <| intervalIntegrable_cpow_mul_of_hasSum (n := fun k ↦ 2 * k + 1)
    (fun k ↦ by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    fun s _ ↦ hasSum_sin_mul s z

/-- For `0 < Re a` the integrand of DLMF 8.21.7 on the segment from `0` to `z` is integrable. -/
theorem intervalIntegrable_segment_cpow_mul_cos {a : ℂ} (ha : 0 < a.re) (z : ℂ) :
    IntervalIntegrable (fun s : ℝ ↦ z * ((s : ℂ) * z) ^ (a - 1) * Complex.cos ((s : ℂ) * z))
      volume 0 1 :=
  intervalIntegrable_segment <| intervalIntegrable_cpow_mul_of_hasSum (n := fun k ↦ 2 * k)
    (fun _ ↦ add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _)) fun s _ ↦ hasSum_cos_mul s z

/-- **DLMF 8.21.6**: `Si(a, z) = ∫₀^z t^{a−1} sin t dt` for `−1 < Re a`, along the segment from
`0` to `z`, with the principal power. It holds for every `z`. -/
theorem generalizedSinIntegral_eq_integral {a : ℂ} (ha : -1 < a.re) (z : ℂ) :
    generalizedSinIntegral a z =
      ∫ s in (0 : ℝ)..1, z * ((s : ℂ) * z) ^ (a - 1) * Complex.sin ((s : ℂ) * z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have h := hasSum_integral_cpow_mul (a := a) (n := fun k ↦ 2 * k + 1)
    (c := fun k ↦ (-1) ^ k * z ^ (2 * k + 1) / (2 * k + 1)!) (g := fun s ↦ Complex.sin (s * z))
    (fun k ↦ by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    fun s _ ↦ hasSum_sin_mul s z
  rw [integral_segment_eq, ← h.tsum_eq, generalizedSinIntegral_def,
    mul_cpow_sub_one hz]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [div_div]
  push_cast
  ring_nf

/-- **DLMF 8.21.7**: `Ci(a, z) = ∫₀^z t^{a−1} cos t dt` for `0 < Re a`, along the segment from
`0` to `z`, with the principal power. It holds for every `z`. -/
theorem generalizedCosIntegral_eq_integral {a : ℂ} (ha : 0 < a.re) (z : ℂ) :
    generalizedCosIntegral a z =
      ∫ s in (0 : ℝ)..1, z * ((s : ℂ) * z) ^ (a - 1) * Complex.cos ((s : ℂ) * z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have h := hasSum_integral_cpow_mul (a := a) (n := fun k ↦ 2 * k)
    (c := fun k ↦ (-1) ^ k * z ^ (2 * k) / (2 * k)!) (g := fun s ↦ Complex.cos (s * z))
    (fun _ ↦ add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _))
    fun s _ ↦ hasSum_cos_mul s z
  rw [integral_segment_eq, ← h.tsum_eq, generalizedCosIntegral_def,
    mul_cpow_sub_one hz]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [div_div]
  push_cast
  ring_nf

/-! ### DLMF 8.21.8–8.21.9 -/

/-- `(Ci + ci) ± i (Si + si) = e^{±πia/2} Γ(a)` for `a ∉ −ℕ` and `z ≠ 0`. -/
private theorem generalizedIntegral_add_tail {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) {z : ℂ}
    (hz : z ≠ 0) :
    (generalizedCosIntegral a z + generalizedCosIntegralTail a z) +
        I * (generalizedSinIntegral a z + generalizedSinIntegralTail a z) =
      cexp (π * a / 2 * I) * Gamma a ∧
    (generalizedCosIntegral a z + generalizedCosIntegralTail a z) -
        I * (generalizedSinIntegral a z + generalizedSinIntegralTail a z) =
      cexp (-(π * a / 2) * I) * Gamma a := by
  have hL₁ := generalizedCosIntegral_add_I_mul_generalizedSinIntegral ha z
  have hL₂ := generalizedCosIntegral_sub_I_mul_generalizedSinIntegral ha z
  have hU₁ := generalizedCosIntegralTail_add_I_mul_generalizedSinIntegralTail a z
  have hU₂ := generalizedCosIntegralTail_sub_I_mul_generalizedSinIntegralTail a z
  rw [upperIncompleteGammaLog_eq_Gamma_sub ha, mul_div_right_comm (π : ℂ) I 2,
    exp_log_sub_pi_div_two_mul_I hz] at hU₁
  rw [upperIncompleteGammaLog_eq_Gamma_sub ha, mul_div_right_comm (π : ℂ) I 2,
    exp_log_add_pi_div_two_mul_I hz] at hU₂
  have e₁ : cexp (π * I * a / 2) * cexp (a * (Complex.log z - π / 2 * I)) = z ^ a := by
    rw [cpow_def_of_ne_zero hz, ← Complex.exp_add]
    ring_nf
  have e₂ : cexp (-(π * I * a / 2)) * cexp (a * (Complex.log z + π / 2 * I)) = z ^ a := by
    rw [cpow_def_of_ne_zero hz, ← Complex.exp_add]
    ring_nf
  rw [show π * a / 2 * I = π * I * a / 2 by ring, show -(π * a / 2) * I = -(π * I * a / 2) by ring]
  constructor
  · linear_combination hL₁ + hU₁ - Gamma a * tricomiIncompleteGamma a (-I * z) * e₁
  · linear_combination hL₂ + hU₂ - Gamma a * tricomiIncompleteGamma a (I * z) * e₂

/-- **DLMF 8.21.8**: `Si(a, z) + si(a, z) = Γ(a) sin(πa/2)` for `a ∉ −ℕ` and `z ≠ 0`. The value at
`a = −2n` is `TauCeti.generalizedSinIntegral_neg_two_mul_add_tail`. -/
theorem generalizedSinIntegral_add_tail {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) {z : ℂ} (hz : z ≠ 0) :
    generalizedSinIntegral a z + generalizedSinIntegralTail a z =
      Gamma a * Complex.sin (π * a / 2) := by
  obtain ⟨h₁, h₂⟩ := generalizedIntegral_add_tail ha hz
  rw [Complex.sin]
  linear_combination -I / 2 * (h₁ - h₂) +
    (generalizedSinIntegral a z + generalizedSinIntegralTail a z) * I_sq

/-- **DLMF 8.21.9**: `Ci(a, z) + ci(a, z) = Γ(a) cos(πa/2)` for `a ∉ −ℕ` and `z ≠ 0`. The value at
`a = −(2n + 1)` is `TauCeti.generalizedCosIntegral_neg_two_mul_add_one_add_tail`. -/
theorem generalizedCosIntegral_add_tail {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) {z : ℂ} (hz : z ≠ 0) :
    generalizedCosIntegral a z + generalizedCosIntegralTail a z =
      Gamma a * Complex.cos (π * a / 2) := by
  obtain ⟨h₁, h₂⟩ := generalizedIntegral_add_tail ha hz
  rw [Complex.cos]
  linear_combination (h₁ + h₂) / 2

/-- **DLMF 8.21.8 at `a = −2n`**: `Si(−2n, z) + si(−2n, z) = (−1)ⁿ π / (2 (2n)!)` for `z ≠ 0`, the
limit of `Γ(a) sin(πa/2)`. -/
theorem generalizedSinIntegral_neg_two_mul_add_tail (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    generalizedSinIntegral (-(2 * n)) z + generalizedSinIntegralTail (-(2 * n)) z =
      (-1) ^ n * π / (2 * (2 * n)!) := by
  have hcast : (-(2 * n) : ℂ) = -((2 * n : ℕ) : ℂ) := by push_cast; ring
  have harg : π * -((2 * n : ℕ) : ℂ) / 2 = -(n * π) := by push_cast; ring
  have hd : HasDerivAt (fun b : ℂ ↦ Complex.sin (π * b / 2)) ((-1) ^ n * (π / 2))
      (-((2 * n : ℕ) : ℂ)) := by
    refine (((hasDerivAt_id _).const_mul (π : ℂ)).div_const 2).csin.congr_deriv ?_
    rw [id, harg, Complex.cos_neg, Complex.cos_nat_mul_pi, mul_one]
  rw [hcast, eq_of_eq_Gamma_mul (n := 2 * n)
    (F := fun b ↦ generalizedSinIntegral b z + generalizedSinIntegralTail b z)
    ((analyticAt_generalizedSinIntegral_left z fun m hm ↦ ?_).continuousAt.add
      (differentiable_generalizedSinIntegralTail_left z).continuous.continuousAt)
    (fun b hb ↦ generalizedSinIntegral_add_tail hb hz) hd,
    (even_two_mul n).neg_one_pow]
  · ring
  · have h := neg_injective hm
    norm_cast at h
    lia

/-- **DLMF 8.21.9 at `a = −(2n + 1)`**: `Ci(a, z) + ci(a, z) = −(−1)ⁿ π / (2 (2n + 1)!)` for
`z ≠ 0`, the limit of `Γ(a) cos(πa/2)`. -/
theorem generalizedCosIntegral_neg_two_mul_add_one_add_tail (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    generalizedCosIntegral (-(2 * n + 1)) z + generalizedCosIntegralTail (-(2 * n + 1)) z =
      -((-1) ^ n * π / (2 * (2 * n + 1)!)) := by
  have hcast : (-(2 * n + 1) : ℂ) = -((2 * n + 1 : ℕ) : ℂ) := by push_cast; ring
  have harg : π * -((2 * n + 1 : ℕ) : ℂ) / 2 = -(n * π + π / 2) := by push_cast; ring
  have hd : HasDerivAt (fun b : ℂ ↦ Complex.cos (π * b / 2)) ((-1) ^ n * (π / 2))
      (-((2 * n + 1 : ℕ) : ℂ)) := by
    refine (((hasDerivAt_id _).const_mul (π : ℂ)).div_const 2).ccos.congr_deriv ?_
    rw [id, harg, Complex.sin_neg, Complex.sin_add_pi_div_two, Complex.cos_nat_mul_pi, mul_one,
      neg_neg]
  rw [hcast, eq_of_eq_Gamma_mul (n := 2 * n + 1)
    (F := fun b ↦ generalizedCosIntegral b z + generalizedCosIntegralTail b z)
    ((analyticAt_generalizedCosIntegral_left z fun m hm ↦ ?_).continuousAt.add
      (differentiable_generalizedCosIntegralTail_left z).continuous.continuousAt)
    (fun b hb ↦ generalizedCosIntegral_add_tail hb hz) hd,
    (odd_two_mul_add_one n).neg_one_pow]
  · ring
  · have h := neg_injective hm
    norm_cast at h
    lia

/-! ### DLMF 8.21.12–8.21.13 -/

/-- If `F + G = L` off `0` and `G` tends to `0` along the positive axis, then `F` tends to `L`. -/
private theorem tendsto_ofReal_of_add_eq {F G : ℂ → ℂ} {L : ℂ} (h : ∀ z ≠ 0, F z + G z = L)
    (hG : Tendsto (fun t : ℝ ↦ G (0 + t)) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ F x) atTop (𝓝 L) := by
  have hL := hG.const_sub L
  rw [sub_zero] at hL
  refine hL.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with x hx
  rw [zero_add, ← h x (ofReal_ne_zero.2 hx), add_sub_cancel_right]

/-- **DLMF 8.21.12**: `Si(a, x) → Γ(a) sin(πa/2)` as `x → ∞`, for `Re a < 1` and `a ∉ −ℕ`. The
limit at `a = −2n` is `TauCeti.tendsto_generalizedSinIntegral_neg_two_mul_atTop`. -/
theorem tendsto_generalizedSinIntegral_atTop {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (ha' : a.re < 1) :
    Tendsto (fun x : ℝ ↦ generalizedSinIntegral a x) atTop
      (𝓝 (Gamma a * Complex.sin (π * a / 2))) :=
  tendsto_ofReal_of_add_eq (fun _ ↦ generalizedSinIntegral_add_tail ha)
    (tendsto_generalizedSinIntegralTail_add_ofReal ha' 0)

/-- **DLMF 8.21.13**: `Ci(a, x) → Γ(a) cos(πa/2)` as `x → ∞`, for `Re a < 1` and `a ∉ −ℕ`. The
limit at `a = −(2n + 1)` is `TauCeti.tendsto_generalizedCosIntegral_neg_two_mul_add_one_atTop`. -/
theorem tendsto_generalizedCosIntegral_atTop {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (ha' : a.re < 1) :
    Tendsto (fun x : ℝ ↦ generalizedCosIntegral a x) atTop
      (𝓝 (Gamma a * Complex.cos (π * a / 2))) :=
  tendsto_ofReal_of_add_eq (fun _ ↦ generalizedCosIntegral_add_tail ha)
    (tendsto_generalizedCosIntegralTail_add_ofReal ha' 0)

/-- **DLMF 8.21.12 at `a = −2n`**: `Si(−2n, x) → (−1)ⁿ π / (2 (2n)!)` as `x → ∞`. -/
theorem tendsto_generalizedSinIntegral_neg_two_mul_atTop (n : ℕ) :
    Tendsto (fun x : ℝ ↦ generalizedSinIntegral (-(2 * n)) x) atTop
      (𝓝 ((-1) ^ n * π / (2 * (2 * n)!))) := by
  have ha : (-(2 * n) : ℂ).re < 1 := by
    have : (-(2 * n) : ℂ).re = -(2 * n) := by simp
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact tendsto_ofReal_of_add_eq (fun _ ↦ generalizedSinIntegral_neg_two_mul_add_tail n)
    (tendsto_generalizedSinIntegralTail_add_ofReal ha 0)

/-- **DLMF 8.21.13 at `a = −(2n + 1)`**: `Ci(a, x) → −(−1)ⁿ π / (2 (2n + 1)!)` as `x → ∞`. -/
theorem tendsto_generalizedCosIntegral_neg_two_mul_add_one_atTop (n : ℕ) :
    Tendsto (fun x : ℝ ↦ generalizedCosIntegral (-(2 * n + 1)) x) atTop
      (𝓝 (-((-1) ^ n * π / (2 * (2 * n + 1)!)))) := by
  have ha : (-(2 * n + 1) : ℂ).re < 1 := by
    have : (-(2 * n + 1) : ℂ).re = -(2 * n + 1) := by simp
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact tendsto_ofReal_of_add_eq (fun _ ↦ generalizedCosIntegral_neg_two_mul_add_one_add_tail n)
    (tendsto_generalizedCosIntegralTail_add_ofReal ha 0)

end TauCeti
