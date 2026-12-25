/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.CriticalLine.Phase
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.RealSolutions
import Mathlib.Analysis.SpecificLimits.RCLike
import TauCeti.Analysis.LaplaceTransform.Watson.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.LaplaceForm
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.RotatedConnection

/-!
# The real solutions `W(a, ±x)` of the oscillatory Weber equation for large `x`

For real `a`, Weber's solutions `W(a, x)` and `W(a, −x)` (`Real.parabolicCylinderW`) of
`w'' + (x²/4 − a) w = 0` oscillate as `x → +∞`, with the common phase

`ω = x²/4 − a log x + π/4 + φ₂(a)/2`,

where `φ₂(a) = ph Γ(½ + ia)` is `Real.gammaHalfPhase`. With `k = √(1 + e^{2πa}) − e^{πa}`, their
amplitudes are the real and imaginary parts of

`s(x) = e^{−iω} (√(x/(2k)) W(a, x) + i √(kx/2) W(a, −x))`,

which has the asymptotic expansion `s(x) ∼ ∑ (−i)^r (½ + ia)_{2r} / (2^r r! x^{2r})`
(DLMF 12.14.17–12.14.23).

## Main results

* `Real.exp_mul_parabolicCylinderW_add_eq`: `s(x) = e^{z²/4} z^{ia+½} U(ia, z)` at
  `z = x e^{−iπ/4}`.
* `Real.parabolicCylinderW_eq_sqrt_mul_cos_sub_sin`,
  `Real.parabolicCylinderW_neg_eq_sqrt_mul_sin_add_cos`: `W(a, ±x)` through the phase `ω` and the
  real and imaginary parts of `s(x)` (DLMF 12.14.17–12.14.18).
* `Real.isBigO_parabolicCylinderW_sub_sum`: the expansion of `s(x)`.
* `Real.isBigO_sqrt_mul_parabolicCylinderW_sub_cos`,
  `Real.isBigO_sqrt_mul_parabolicCylinderW_neg_sub_sin`: the leading behaviour
  `W(a, x) = √(2k/x) (cos ω + O(x^{−2}))` and `W(a, −x) = √(2/(kx)) (sin ω + O(x^{−2}))`.

## Implementation notes

The expansion comes from the Laplace integral DLMF 12.5.1 of `U(ia, z)`, which is available because
`Re (ia) = 0 > −½`. The ray `arg z = −π/4` lies inside the half-plane `Re z > 0`, so Watson's lemma
in a sector applies to it.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.14(viii)](https://dlmf.nist.gov/12.14#viii).
* M. Abramowitz and I. A. Stegun, *Handbook of Mathematical Functions*, §19.21.
-/

public section

noncomputable section

open Asymptotics Bornology Complex Filter MeasureTheory Set TauCeti
open scoped Nat Real Topology

namespace Real

/-! ### The expansion of `U` in the right half-plane -/

/-- The integrand `t^{a−½} e^{−t²/2}` of the Laplace form of `U` has the expansion
`∑ (−1)^s / (2^s s!) t^{2s+a−½}` at `0`. -/
private theorem isBigO_cpow_mul_cexp_neg_sq_sub_sum (a : ℂ) (N : ℕ) :
    (fun t : ℝ => (t : ℂ) ^ (a - 1 / 2) * cexp (-(t : ℂ) ^ 2 / 2) -
        ∑ s ∈ Finset.range N, (-1) ^ s / (2 ^ s * s !) * (t : ℂ) ^ (2 * s + (a + 1 / 2) - 1))
      =O[𝓝[>] 0] fun t => t ^ ((2 * N + (a + 1 / 2) : ℂ).re - 1) := by
  have hlim : Tendsto (fun t : ℝ => -(t : ℂ) ^ 2 / 2) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun t : ℝ => -(t : ℂ) ^ 2 / 2).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  have h := ((isBigO_refl (fun t : ℝ => (t : ℂ) ^ (a - 1 / 2)) (𝓝[>] 0)).mul
    ((Complex.exp_sub_sum_range_isBigO_pow N).comp_tendsto hlim))
  refine (h.congr' ?_ .rfl).trans (.of_bound 1 ?_)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    simp only [Function.comp_apply, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show (2 * s + (a + 1 / 2) - 1 : ℂ) = (a - 1 / 2) + (2 * s : ℕ) by push_cast; ring,
      cpow_add _ _ ht', cpow_natCast, pow_mul, div_pow, neg_pow]
    ring
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hre : (2 * N + (a + 1 / 2) : ℂ).re - 1 = (a - 1 / 2).re + (2 * N : ℕ) := by
      simp
      ring
    rw [Function.comp_apply, norm_mul, norm_pow, norm_div, norm_neg, norm_pow, norm_real,
      Real.norm_of_nonneg ht.le, norm_cpow_eq_rpow_re_of_pos ht, hre, Real.rpow_add ht,
      Real.rpow_natCast, one_mul, norm_mul, norm_pow, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg ht.le, pow_mul]
    gcongr
    simp only [Complex.norm_ofNat]
    linarith [sq_nonneg t]

/-- The Laplace form DLMF 12.5.1 as the Laplace transform of `t^{a−½} e^{−t²/2}`. -/
private theorem cexp_mul_parabolicCylinderU_eq {a : ℂ} (ha : -1 / 2 < a.re) (z : ℂ) :
    cexp (z ^ 2 / 4) * parabolicCylinderU a z = (Complex.Gamma (1 / 2 + a))⁻¹ *
      ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) * ((t : ℂ) ^ (a - 1 / 2) * cexp (-(t : ℂ) ^ 2 / 2)) := by
  have he : cexp (z ^ 2 / 4) * cexp (-z ^ 2 / 4) = 1 := by
    rw [← Complex.exp_add, neg_div, add_neg_cancel, Complex.exp_zero]
  rw [parabolicCylinderU_eq_integral ha, ← mul_assoc, ← mul_div_assoc, he, one_div]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [sub_eq_neg_add (-(t : ℂ) ^ 2 / 2), Complex.exp_add]
  ring

/-- The expansion DLMF 12.9.1 of `U(a, z)` in the closed sectors inside `Re z > 0`, for
`Re a > −½`, by Watson's lemma. -/
private theorem hasAsymptoticExpansion_parabolicCylinderU_of_re {a : ℂ} (ha : -1 / 2 < a.re)
    {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ})
      (fun s z => (z ^ (2 * s))⁻¹)
      (fun s => (-1) ^ s * (ascPochhammer ℂ (2 * s)).eval (1 / 2 + a) / (s ! * 2 ^ s))
      fun z => cexp (z ^ 2 / 4) * z ^ (a + 1 / 2) * parabolicCylinderU a z := by
  have hs : 0 < (a + 1 / 2).re := by simp; linarith
  have hs' : 0 < (1 / 2 + a).re := by rwa [add_comm]
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-0 * t) •
      ((t : ℂ) ^ (a - 1 / 2) * cexp (-(t : ℂ) ^ 2 / 2))) (Ioi 0) := by
    refine (integrableOn_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi (b := 1 / 2) (by simp) hs 0).congr_fun
      (fun t _ => ?_) measurableSet_Ioi
    simp only [neg_zero, zero_mul, Real.exp_zero, one_smul, sub_zero]
    ring_nf
  have hα (s : ℕ) : 0 < (2 * s + (a + 1 / 2) : ℂ).re := by
    rw [add_re, ← Nat.cast_ofNat, ← Nat.cast_mul, natCast_re]
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hs
  have h := hasAsymptoticExpansion_laplace_sector_of_re_pos
    (α := fun s : ℕ => 2 * s + (a + 1 / 2)) (c := fun s => (-1) ^ s / (2 ^ s * s !)) (σ := 0)
    hα hδ hint (isBigO_cpow_mul_cexp_neg_sq_sub_sum a)
  have h0 : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ π / 2 - δ}, z ≠ 0 :=
    mem_inf_of_left (eventually_ne_cobounded 0)
  have hΓ : Complex.Gamma (1 / 2 + a) ≠ 0 := Gamma_ne_zero_of_re_pos hs'
  refine (((h.smul_left fun z => (Complex.Gamma (1 / 2 + a))⁻¹ * z ^ (a + 1 / 2)).smul_scale
    (κ := fun _ => (Complex.Gamma (1 / 2 + a))⁻¹) fun s => ?_).congr_coeff fun s => ?_).congr' ?_
  · filter_upwards [h0] with z hz
    have hw : z ^ (a + 1 / 2) ≠ 0 := fun h => hz ((cpow_eq_zero_iff _ _).1 h).1
    rw [show -(2 * s + (a + 1 / 2) : ℂ) = -((2 * s : ℕ) : ℂ) + -(a + 1 / 2) by push_cast; ring,
      Complex.cpow_add (-((2 * s : ℕ) : ℂ)) _ hz, Complex.cpow_neg, Complex.cpow_neg, cpow_natCast]
    generalize z ^ (a + 1 / 2) = w at hw ⊢
    field_simp
  · rw [show (2 * s + (a + 1 / 2) : ℂ) = 1 / 2 + a + (2 * s : ℕ) by push_cast; ring,
      Complex.Gamma_add_natCast_eq_ascPochhammer_eval_mul (ne_neg_natCast_of_re_pos hs')]
    rw [smul_eq_mul]
    generalize Complex.Gamma (1 / 2 + a) = g at hΓ ⊢
    field_simp
  · refine Eventually.of_forall fun z => ?_
    simp only [smul_eq_mul]
    linear_combination -z ^ (a + 1 / 2) * cexp_mul_parabolicCylinderU_eq ha z

/-! ### The amplitude -/

/-- On the ray `arg z = −π/4`, `log (x e^{−iπ/4}) = log x − iπ/4`. -/
private theorem log_ofReal_mul_exp_neg_pi_mul_I_div_four {x : ℝ} (hx : 0 < x) :
    Complex.log (x * cexp (-(π * I / 4))) = log x - π * I / 4 := by
  have him : (-(π * I / 4) : ℂ).im = -(π / 4) := by simp
  rw [Complex.log_ofReal_mul hx (Complex.exp_ne_zero _), Complex.log_exp, ← sub_eq_add_neg] <;>
    rw [him] <;> linarith [Real.pi_pos]

/-- **The amplitude of `W(a, ±x)` through `U`**: for `x > 0`, with
`k = √(1 + e^{2πa}) − e^{πa}`, `ω = x²/4 − a log x + π/4 + φ₂(a)/2` and `z = x e^{−iπ/4}`,
`e^{−iω} (√(x/(2k)) W(a, x) + i √(kx/2) W(a, −x)) = e^{z²/4} z^{ia+½} U(ia, z)`. -/
theorem exp_mul_parabolicCylinderW_add_eq (a : ℝ) {x : ℝ} (hx : 0 < x) :
    let k := √(1 + rexp (2 * π * a)) - rexp (π * a)
    let ω : ℝ := x ^ 2 / 4 - a * log x + π / 4 + gammaHalfPhase a / 2
    let z : ℂ := x * cexp (-(π * I / 4))
    cexp (-(ω : ℂ) * I) * (√(x / (2 * k)) * parabolicCylinderW a x +
        I * √(k * x / 2) * parabolicCylinderW a (-x)) =
      cexp (z ^ 2 / 4) * z ^ (I * a + 1 / 2) * parabolicCylinderU (I * a) z := by
  intro k ω z
  have hz : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hx.ne') (Complex.exp_ne_zero _)
  have hlog : Complex.log z = log x - π * I / 4 := log_ofReal_mul_exp_neg_pi_mul_I_div_four hx
  have hz2 : z ^ 2 = -I * x ^ 2 := by
    rw [mul_pow, exp_neg_pi_mul_I_div_four_sq]
    ring
  have hsx : (√x : ℂ) = cexp (log x / 2) := by
    rw [← ofReal_ofNat, ← ofReal_div, ← ofReal_exp, Real.exp_half, Real.exp_log hx]
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hw := parabolicCylinderW_add_I_mul_parabolicCylinderW_neg a x
  have h₁ : (√(x / (2 * k)) : ℂ) = √x / √2 * (√k : ℂ)⁻¹ := by
    rw [Real.sqrt_div hx.le, Real.sqrt_mul zero_le_two]
    push_cast
    field_simp
  have h₂ : (√(k * x / 2) : ℂ) = √x / √2 * √k := by
    rw [mul_div_assoc, Real.sqrt_mul' _ (by positivity), Real.sqrt_div hx.le]
    push_cast
    ring
  have he : cexp (-(ω : ℂ) * I) * √x * rexp (π * a / 4) *
      cexp (I * (π / 8 + gammaHalfPhase a / 2)) = cexp (z ^ 2 / 4) * z ^ (I * a + 1 / 2) := by
    rw [cpow_def_of_ne_zero hz, hlog, hz2, hsx, ofReal_exp]
    simp only [← Complex.exp_add]
    congr 1
    simp only [ω]
    push_cast
    linear_combination (π * a / 4 : ℂ) * I_sq
  rw [h₁, h₂, ← he]
  linear_combination (cexp (-(ω : ℂ) * I) * √x / √2) * hw +
    cexp (-(ω : ℂ) * I) * √x * rexp (π * a / 4) * cexp (I * (π / 8 + gammaHalfPhase a / 2)) *
      parabolicCylinderU (I * a) z * (div_self h2)

/-- With `s` the amplitude and `ω` the phase, `√(x/(2k)) W(a, x) = Re (e^{iω} s)` and
`√(kx/2) W(a, −x) = Im (e^{iω} s)`. -/
private theorem sqrt_mul_parabolicCylinderW_eq (a : ℝ) {x : ℝ} (hx : 0 < x) :
    let k := √(1 + rexp (2 * π * a)) - rexp (π * a)
    let ω : ℝ := x ^ 2 / 4 - a * log x + π / 4 + gammaHalfPhase a / 2
    let z : ℂ := x * cexp (-(π * I / 4))
    let s := cexp (z ^ 2 / 4) * z ^ (I * a + 1 / 2) * parabolicCylinderU (I * a) z
    √(x / (2 * k)) * parabolicCylinderW a x = (s * cexp (ω * I)).re ∧
      √(k * x / 2) * parabolicCylinderW a (-x) = (s * cexp (ω * I)).im := by
  intro k ω z s
  have he : cexp (ω * I) * cexp (-(ω : ℂ) * I) = 1 := by
    rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  have hs : cexp (-(ω : ℂ) * I) * (√(x / (2 * k)) * parabolicCylinderW a x +
      I * √(k * x / 2) * parabolicCylinderW a (-x)) = s := exp_mul_parabolicCylinderW_add_eq a hx
  have h : ((√(x / (2 * k)) * parabolicCylinderW a x : ℝ) : ℂ) +
      (√(k * x / 2) * parabolicCylinderW a (-x) : ℝ) * I = s * cexp (ω * I) := by
    push_cast
    linear_combination cexp (ω * I) * hs - (√(x / (2 * k)) * parabolicCylinderW a x +
      I * √(k * x / 2) * parabolicCylinderW a (-x) : ℂ) * he
  rw [← h]
  constructor
  · rw [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
  · rw [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]

/-- **DLMF 12.14.17**: for `x > 0`, `W(a, x) = √(2k/x) (s₁ cos ω − s₂ sin ω)`, where
`k = √(1 + e^{2πa}) − e^{πa}`, `ω = x²/4 − a log x + π/4 + φ₂(a)/2`, and `s₁`, `s₂` are the real and
imaginary parts of `s = e^{z²/4} z^{ia+½} U(ia, z)` at `z = x e^{−iπ/4}`. By
`Real.exp_mul_parabolicCylinderW_add_eq`, `s` is the amplitude whose expansion is
`Real.isBigO_parabolicCylinderW_sub_sum`. -/
theorem parabolicCylinderW_eq_sqrt_mul_cos_sub_sin (a : ℝ) {x : ℝ} (hx : 0 < x) :
    let k := √(1 + rexp (2 * π * a)) - rexp (π * a)
    let ω : ℝ := x ^ 2 / 4 - a * log x + π / 4 + gammaHalfPhase a / 2
    let z : ℂ := x * cexp (-(π * I / 4))
    let s := cexp (z ^ 2 / 4) * z ^ (I * a + 1 / 2) * parabolicCylinderU (I * a) z
    parabolicCylinderW a x = √(2 * k / x) * (s.re * Real.cos ω - s.im * Real.sin ω) := by
  intro k ω z s
  have hk : 0 < k := sqrt_one_add_exp_sub_exp_pos a
  have h : √(x / (2 * k)) * parabolicCylinderW a x = s.re * Real.cos ω - s.im * Real.sin ω := by
    rw [(sqrt_mul_parabolicCylinderW_eq a hx).1, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  rw [← h, ← mul_assoc, ← Real.sqrt_mul (by positivity),
    div_mul_div_cancel₀ hx.ne', div_self (by positivity), Real.sqrt_one, one_mul]

/-- **DLMF 12.14.18**: for `x > 0`, `W(a, −x) = √(2/(kx)) (s₁ sin ω + s₂ cos ω)`, with `k`, `ω`,
`s₁` and `s₂` as in `Real.parabolicCylinderW_eq_sqrt_mul_cos_sub_sin`. -/
theorem parabolicCylinderW_neg_eq_sqrt_mul_sin_add_cos (a : ℝ) {x : ℝ} (hx : 0 < x) :
    let k := √(1 + rexp (2 * π * a)) - rexp (π * a)
    let ω : ℝ := x ^ 2 / 4 - a * log x + π / 4 + gammaHalfPhase a / 2
    let z : ℂ := x * cexp (-(π * I / 4))
    let s := cexp (z ^ 2 / 4) * z ^ (I * a + 1 / 2) * parabolicCylinderU (I * a) z
    parabolicCylinderW a (-x) = √(2 / (k * x)) * (s.re * Real.sin ω + s.im * Real.cos ω) := by
  intro k ω z s
  have hk : 0 < k := sqrt_one_add_exp_sub_exp_pos a
  have h : √(k * x / 2) * parabolicCylinderW a (-x) = s.re * Real.sin ω + s.im * Real.cos ω := by
    rw [(sqrt_mul_parabolicCylinderW_eq a hx).2, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  have hk1 : 2 / (k * x) * (k * x / 2) = 1 := by field_simp
  rw [← h, ← mul_assoc, ← Real.sqrt_mul (by positivity), hk1, Real.sqrt_one, one_mul]

/-! ### The expansion -/

/-- The ray `x e^{−iπ/4}` tends to infinity inside the sector `|arg z| ≤ π/2 − π/4`. -/
private theorem tendsto_ofReal_mul_exp_neg_pi_mul_I_div_four :
    Tendsto (fun x : ℝ => (x : ℂ) * cexp (-(π * I / 4))) atTop
      (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - π / 4}) := by
  refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
  · exact (tendsto_mul_right_cobounded (Complex.exp_ne_zero _)).comp
      (RCLike.tendsto_ofReal_atTop_cobounded ℂ)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have him : (log x - π * I / 4 : ℂ).im = -(π / 4) := by simp
    rw [← Complex.log_im, log_ofReal_mul_exp_neg_pi_mul_I_div_four hx, him, abs_neg,
      abs_of_pos (by positivity)]
    linarith

/-- **The large-`x` expansion of `W(a, ±x)`** (DLMF 12.14.17–12.14.23): with
`k = √(1 + e^{2πa}) − e^{πa}` and `ω = x²/4 − a log x + π/4 + φ₂(a)/2`, for every `N`,
`e^{−iω} (√(x/(2k)) W(a, x) + i √(kx/2) W(a, −x)) = ∑_{r<N} (−i)^r (½ + ia)_{2r} / (2^r r! x^{2r})
  + O(x^{−2N})` as `x → +∞`. -/
theorem isBigO_parabolicCylinderW_sub_sum (a : ℝ) (N : ℕ) :
    let k := √(1 + rexp (2 * π * a)) - rexp (π * a)
    (fun x : ℝ =>
        cexp (-((x ^ 2 / 4 - a * log x + π / 4 + gammaHalfPhase a / 2 : ℝ) : ℂ) * I) *
          (√(x / (2 * k)) * parabolicCylinderW a x +
            I * √(k * x / 2) * parabolicCylinderW a (-x)) -
        ∑ r ∈ Finset.range N, (-I) ^ r * (ascPochhammer ℂ (2 * r)).eval (1 / 2 + I * a) /
          (2 ^ r * (r ! : ℂ) * (x : ℂ) ^ (2 * r)))
      =O[atTop] fun x : ℝ => x ^ (-(2 * N : ℝ)) := by
  intro k
  have h := ((hasAsymptoticExpansion_parabolicCylinderU_of_re (a := I * a)
    (by rw [re_mul_ofReal, I_re, zero_mul]; norm_num)
    (show 0 < π / 4 by positivity)).comp_tendsto
      tendsto_ofReal_mul_exp_neg_pi_mul_I_div_four).isBigO N
  have hc (r : ℕ) (x : ℂ) : (x * cexp (-(π * I / 4))) ^ (2 * r) = (-I) ^ r * x ^ (2 * r) := by
    rw [mul_pow, pow_mul (cexp _), exp_neg_pi_mul_I_div_four_sq, mul_comm]
  refine (h.congr' ?_ .rfl).trans (.of_bound 1 ?_)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [exp_mul_parabolicCylinderW_add_eq a hx]
    simp only [Function.comp_apply]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have hI : ((-I) ^ r : ℂ) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 I_ne_zero)
    have hI2 : ((-1) ^ r : ℂ) = (-I) ^ r * (-I) ^ r := by
      rw [← mul_pow, neg_mul_neg, I_mul_I]
    rw [hc, hI2, smul_eq_mul]
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [hc, norm_inv, norm_mul, norm_pow, norm_neg, norm_I, one_pow, one_mul, norm_pow, norm_real,
      Real.norm_of_nonneg hx.le, one_mul, Real.norm_of_nonneg (by positivity), Real.rpow_neg hx.le,
      show (2 * N : ℝ) = (2 * N : ℕ) by push_cast; rfl, Real.rpow_natCast]

/-- The amplitude is `1 + O(x^{−2})`. -/
private theorem isBigO_amplitude_sub_one (a : ℝ) :
    (fun x : ℝ => cexp ((x * cexp (-(π * I / 4))) ^ 2 / 4) *
        (x * cexp (-(π * I / 4))) ^ (I * a + 1 / 2) *
          parabolicCylinderU (I * a) (x * cexp (-(π * I / 4))) - 1)
      =O[atTop] fun x : ℝ => (x ^ 2)⁻¹ := by
  refine (isBigO_parabolicCylinderW_sub_sum a 1).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [exp_mul_parabolicCylinderW_add_eq a hx]
    simp
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Nat.cast_one, mul_one, Real.rpow_neg hx.le, Real.rpow_two]

/-- **The leading behaviour of `W(a, x)`** as `x → +∞`: with `k = √(1 + e^{2πa}) − e^{πa}` and
`ω = x²/4 − a log x + π/4 + φ₂(a)/2`, `√(x/(2k)) W(a, x) = cos ω + O(x^{−2})`. -/
theorem isBigO_sqrt_mul_parabolicCylinderW_sub_cos (a : ℝ) :
    let k := √(1 + rexp (2 * π * a)) - rexp (π * a)
    (fun x : ℝ => √(x / (2 * k)) * parabolicCylinderW a x -
        Real.cos (x ^ 2 / 4 - a * log x + π / 4 + gammaHalfPhase a / 2))
      =O[atTop] fun x : ℝ => (x ^ 2)⁻¹ := by
  refine IsBigO.trans (.of_bound 1 ?_) (isBigO_amplitude_sub_one a)
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [(sqrt_mul_parabolicCylinderW_eq a hx).1, ← exp_ofReal_mul_I_re, ← sub_re, one_mul]
  refine (abs_re_le_norm _).trans_eq ?_
  rw [← sub_one_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]

/-- **The leading behaviour of `W(a, −x)`** as `x → +∞`: with `k = √(1 + e^{2πa}) − e^{πa}` and
`ω = x²/4 − a log x + π/4 + φ₂(a)/2`, `√(kx/2) W(a, −x) = sin ω + O(x^{−2})`. -/
theorem isBigO_sqrt_mul_parabolicCylinderW_neg_sub_sin (a : ℝ) :
    let k := √(1 + rexp (2 * π * a)) - rexp (π * a)
    (fun x : ℝ => √(k * x / 2) * parabolicCylinderW a (-x) -
        Real.sin (x ^ 2 / 4 - a * log x + π / 4 + gammaHalfPhase a / 2))
      =O[atTop] fun x : ℝ => (x ^ 2)⁻¹ := by
  refine IsBigO.trans (.of_bound 1 ?_) (isBigO_amplitude_sub_one a)
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [(sqrt_mul_parabolicCylinderW_eq a hx).2, ← exp_ofReal_mul_I_im, ← sub_im, one_mul]
  refine (abs_im_le_norm _).trans_eq ?_
  rw [← sub_one_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]

end Real
