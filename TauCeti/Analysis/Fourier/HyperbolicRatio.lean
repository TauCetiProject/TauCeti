/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Residue.Rectangle
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Bounds
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Cosh

/-!
# The Fourier transform of `sin (π a) / (2 (cosh (π x) + cos (π a)))`

For real `a` the function `x ↦ sin (π a) / (2 (cosh (π x) + cos (π a)))` is integrable on the line,
and for `|a| < 1` its Fourier transform is `sinh (2 π a ξ) / sinh (2 π ξ)` for `ξ ≠ 0` and `a` at
`ξ = 0`. For `a = 1 / 2` this says that the hyperbolic secant `1 / cosh (π x)` is its own
Fourier transform.

## Proof

Let `K z = exp (-2 π i ξ z) / (cosh (π z) + cos (π a))`. Then `K (z + 2 i) = exp (4 π ξ) K z`, and
in the strip `0 ≤ Im z ≤ 2` the poles of `K` are `i (1 - a)` and `i (1 + a)`, which are simple if
`0 < |a| < 1`. The residue theorem on the rectangle `[-X, X] × [0, 2]`, whose vertical sides
contribute `O (exp (-π X))`, gives

`(1 - exp (4 π ξ)) ∫ K = (2 / sin (π a)) (exp (2 π (1 - a) ξ) - exp (2 π (1 + a) ξ))`,

which is the formula for `ξ ≠ 0`. The value at `ξ = 0` is the limit, since the Fourier transform of
an integrable function is continuous.

## Main results

* `TauCeti.integrable_sin_div_cosh_add_cos`: integrability, for every real `a`.
* `TauCeti.fourier_sin_div_cosh_add_cos`: the Fourier transform for `|a| < 1`.
* `TauCeti.fourier_inv_cosh_pi_mul`: the Fourier transform of `1 / cosh (π x)` is `1 / cosh (π ξ)`.

## References

* E. M. Stein and R. Shakarchi, *Complex Analysis*, Princeton University Press, 2003, Chapter 5,
  Problem 3 (c).
* F. Oberhettinger, *Tables of Fourier Transforms and Fourier Transforms of Distributions*,
  Springer, 1990, Table I, entry 7.7.
* L. Grafakos, *Classical Fourier Analysis*, Springer, 2014, Exercise 2.4.4.
-/

public section

open Complex Filter FourierTransform MeasureTheory Set TauCeti.Contour
open scoped Real Topology

namespace TauCeti

/-! ### The integrand in the complex plane -/

/-- The integrand of the Fourier transform of `1 / (cosh (π x) + cos (π a))`, as a function of a
complex variable. -/
private noncomputable def ratioKernel (a ξ : ℝ) (z : ℂ) : ℂ :=
  exp (-2 * π * ξ * z * I) / (cosh (π * z) + cos (π * a))

/-- In the strip `0 ≤ Im z ≤ 2` the denominator vanishes only at `(1 - a) i` and `(1 + a) i`. -/
private theorem eq_or_eq_of_cosh_add_cos_eq_zero {a : ℝ} (ha : |a| < 1) {z : ℂ}
    (h0 : 0 ≤ z.im) (h2 : z.im ≤ 2) (hz : cosh (π * z) + cos (π * a) = 0) :
    z = (1 - a) * I ∨ z = (1 + a) * I := by
  obtain ⟨ha₁, ha₂⟩ := abs_lt.1 ha
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h : cos (π * z * I) = cos (π - π * a) := by
    rw [cos_mul_I, cos_pi_sub]
    linear_combination hz
  obtain ⟨k, hk | hk⟩ := cos_eq_cos_iff.1 h
  · have hk' : (1 - a : ℂ) = 2 * k + z * I := mul_left_cancel₀ hπ (by linear_combination hk)
    have hz' : z = ((2 * k - 1 + a : ℝ) : ℂ) * I := by
      push_cast
      linear_combination I * hk' + z * I_sq
    have him : z.im = 2 * k - 1 + a := by simpa using congrArg im hz'
    obtain rfl : k = 1 := by
      have h₁ : (0 : ℝ) < k := by linarith
      have h₂ : (k : ℝ) < 2 := by linarith
      norm_cast at h₁ h₂
      lia
    right
    rw [hz']
    push_cast
    ring
  · have hk' : (1 - a : ℂ) = 2 * k - z * I := mul_left_cancel₀ hπ (by linear_combination hk)
    have hz' : z = ((1 - a - 2 * k : ℝ) : ℂ) * I := by
      push_cast
      linear_combination -I * hk' + z * I_sq
    have him : z.im = 1 - a - 2 * k := by simpa using congrArg im hz'
    obtain rfl : k = 0 := by
      have h₁ : (-1 : ℝ) < k := by linarith
      have h₂ : (k : ℝ) < 1 := by linarith
      norm_cast at h₁ h₂
      lia
    left
    rw [hz']
    push_cast
    ring

/-- `sin (π a)` does not vanish for `0 < |a| < 1`. -/
private theorem sin_pi_mul_ne_zero {a : ℝ} (ha : |a| < 1) (ha0 : a ≠ 0) :
    Real.sin (π * a) ≠ 0 := by
  obtain ⟨ha₁, ha₂⟩ := abs_lt.1 ha
  rw [Ne, Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])]
  exact mul_ne_zero Real.pi_ne_zero ha0

/-- The denominator vanishes at `(1 - a) i`. -/
private theorem cosh_add_cos_eq_zero (a : ℂ) : cosh (π * ((1 - a) * I)) + cos (π * a) = 0 := by
  rw [← mul_assoc, cosh_mul_I, mul_sub, mul_one, cos_pi_sub, neg_add_cancel]

/-- The residue of the integrand at `(1 - a) i`. The pole `(1 + a) i` is the case of `-a`. -/
private theorem residue_ratioKernel {a : ℝ} (hs : Real.sin (π * a) ≠ 0) (ξ : ℝ) :
    residue (ratioKernel a ξ) ((1 - a) * I) =
      exp (2 * π * ξ * (1 - a)) / (π * (sin (π * a) * I)) := by
  have hd : HasDerivAt (fun z : ℂ ↦ cosh (π * z) + cos (π * a)) (π * (sin (π * a) * I))
      ((1 - a) * I) := by
    refine (((hasDerivAt_id' ((1 - a) * I : ℂ)).const_mul (π : ℂ)).ccosh.add_const
      (cos (π * a))).congr_deriv ?_
    rw [← mul_assoc (π : ℂ) (1 - a) I, sinh_mul_I, mul_sub, mul_one, sin_pi_sub]
    ring
  have hne : (π * (sin (π * a) * I) : ℂ) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) (mul_ne_zero (by exact_mod_cast hs) I_ne_zero)
  have h := residue_div_of_zero_deriv_ne_zero (g := fun z : ℂ ↦ exp (-2 * π * ξ * z * I))
    (h := fun z : ℂ ↦ cosh (π * z) + cos (π * a)) (z₀ := (1 - a) * I)
    (by fun_prop) (by fun_prop) (cosh_add_cos_eq_zero a) (by rwa [hd.deriv])
  rw [hd.deriv] at h
  refine h.trans ?_
  congr 2
  linear_combination (-2 * π * ξ * (1 - a)) * I_sq

/-- The integrand is multiplied by `exp (4 π ξ)` under the translation by `2 i`. -/
private theorem ratioKernel_add_two_mul_I (a ξ : ℝ) (z : ℂ) :
    ratioKernel a ξ (z + (2 : ℝ) * I) = exp (4 * π * ξ) * ratioKernel a ξ z := by
  have h₁ : cosh (π * (z + (2 : ℝ) * I)) = cosh (π * z) := by
    rw [← cos_mul_I, ← cos_mul_I, ← cos_add_two_pi (π * (z + (2 : ℝ) * I) * I)]
    congr 1
    push_cast
    linear_combination (2 * π) * I_sq
  rw [ratioKernel, ratioKernel, h₁, mul_div_assoc', ← exp_add]
  congr 2
  push_cast
  linear_combination (-4 * π * ξ) * I_sq

/-- On the vertical sides of the rectangle `[-X, X] × [0, 2]` the integrand decays with `X`. -/
private theorem norm_ratioKernel_le (a ξ : ℝ) {z : ℂ} (h0 : 0 ≤ z.im) (h2 : z.im ≤ 2)
    (hz : 1 < Real.sinh (π * |z.re|)) :
    ‖ratioKernel a ξ z‖ ≤ Real.exp (4 * π * |ξ|) / (Real.sinh (π * |z.re|) - 1) := by
  rw [ratioKernel, norm_div, norm_exp]
  refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 ?_) (sub_pos.2 hz) ?_
  · have h : (-2 * π * ξ * z * I : ℂ).re = 2 * π * (ξ * z.im) := by simp; ring
    have h' : ξ * z.im ≤ |ξ| * 2 :=
      mul_le_mul (le_abs_self ξ) h2 h0 (abs_nonneg ξ)
    rw [h]
    nlinarith [Real.pi_pos]
  · have h₁ : Real.sinh (π * |z.re|) ≤ ‖cosh (π * z)‖ := by
      have h := abs_sinh_re_le_norm_sinh (π * z + π * I / 2)
      rw [Complex.sinh_add_pi_mul_I_div_two, norm_mul, norm_I, one_mul] at h
      have hre : (π * z + π * I / 2 : ℂ).re = π * z.re := by simp
      rwa [hre, Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos] at h
    have h₂ : ‖cos (π * a : ℂ)‖ ≤ 1 := by
      rw [← ofReal_mul, ← ofReal_cos, norm_real]
      exact Real.abs_cos_le_one _
    have h₃ := norm_sub_le_norm_add (cosh (π * z)) (cos (π * a))
    linarith

/-- The residue theorem on the rectangle `[-X, X] × [0, 2]`. -/
private theorem rectangle_ratioKernel {a : ℝ} (ha : |a| < 1) (ha0 : a ≠ 0) (ξ : ℝ) {X : ℝ}
    (hX : 0 < X) :
    (1 - exp (4 * π * ξ)) * (∫ x : ℝ in -X..X, ratioKernel a ξ x) +
        I * (∫ y : ℝ in (0 : ℝ)..2, ratioKernel a ξ (X + y * I)) -
        I * (∫ y : ℝ in (0 : ℝ)..2, ratioKernel a ξ ((-X : ℝ) + y * I)) =
      2 / sin (π * a) * (exp (2 * π * ξ * (1 - a)) - exp (2 * π * ξ * (1 + a))) := by
  classical
  obtain ⟨ha₁, ha₂⟩ := abs_lt.1 ha
  have hs := sin_pi_mul_ne_zero ha ha0
  have hdiff {s : Set ℂ} (hs : ∀ z ∈ s, 0 ≤ z.im ∧ z.im ≤ 2) : DifferentiableOn ℂ
      (ratioKernel a ξ) (s \ ({(1 - a) * I, (1 + a) * I} : Finset ℂ)) := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold ratioKernel
    refine DifferentiableAt.fun_div (by fun_prop) (by fun_prop) fun h ↦ hz.2 ?_
    simpa using eq_or_eq_of_cosh_add_cos_eq_zero ha (hs z hz.1).1 (hs z hz.1).2 h
  have hr := rectangle_boundary_integral_eq_residues (σ₁ := -X) (σ₂ := X) (t₁ := 0) (t₂ := 2)
    (by linarith) (by norm_num) (P := {(1 - a) * I, (1 + a) * I}) (f := ratioKernel a ξ)
    (by
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · simp [mem_reProdIm, hX]
        constructor <;> linarith
      · rw [Finset.mem_singleton.1 hp]
        simp [mem_reProdIm, hX]
        constructor <;> linarith)
    (hdiff fun z hz ↦ (mem_reProdIm.1 hz).2).continuousOn
    (hdiff fun z hz ↦ Ioo_subset_Icc_self (mem_reProdIm.1 hz).2)
  have hne : ((1 - a) * I : ℂ) ≠ (1 + a) * I := fun h ↦ ha0 <| by
    have := congrArg im h
    simp at this
    linarith
  have hr₂ := residue_ratioKernel (a := -a) (by simpa using hs) ξ
  have hk : ratioKernel (-a) ξ = ratioKernel a ξ := by
    funext z
    simp [ratioKernel]
  rw [hk] at hr₂
  simp only [ofReal_neg, sub_neg_eq_add, mul_neg, sin_neg] at hr₂
  rw [Finset.sum_pair hne, residue_ratioKernel hs, hr₂] at hr
  simp_rw [ratioKernel_add_two_mul_I, intervalIntegral.integral_const_mul] at hr
  have hs' : sin (π * a : ℂ) ≠ 0 := by exact_mod_cast hs
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [ofReal_zero, zero_mul, add_zero] at hr
  rw [sub_mul, one_mul, hr]
  field_simp
  ring

/-- The integrals over the vertical sides of `[-X, X] × [0, 2]` tend to `0`; `g X` stands for `X`
or `-X`. -/
private theorem tendsto_integral_ratioKernel_vertical (a ξ : ℝ) {g : ℝ → ℝ}
    (hg : ∀ᶠ X in atTop, |g X| = X) :
    Tendsto (fun X ↦ ∫ y : ℝ in (0 : ℝ)..2, ratioKernel a ξ (g X + y * I)) atTop (𝓝 0) := by
  have hsinh : Tendsto (fun X ↦ Real.sinh (π * X)) atTop atTop :=
    Real.tendsto_sinh_atTop.comp (tendsto_id.const_mul_atTop Real.pi_pos)
  have hlim : Tendsto (fun X ↦ Real.exp (4 * π * |ξ|) / (Real.sinh (π * X) - 1) * |(2 : ℝ) - 0|)
      atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using ((tendsto_atTop_add_const_right _ (-1) hsinh).const_div_atTop
      (Real.exp (4 * π * |ξ|))).mul_const |(2 : ℝ) - 0|
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hg, hsinh.eventually_gt_atTop 1] with X hgX hX
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
  rw [uIoc_of_le zero_le_two] at hy
  have hre : (g X + y * I : ℂ).re = g X := by simp
  have him : (g X + y * I : ℂ).im = y := by simp
  have h := norm_ratioKernel_le a ξ (him.symm ▸ hy.1.le) (him.symm ▸ hy.2) (by rwa [hre, hgX])
  rwa [hre, hgX] at h

/-! ### The Fourier transform -/

/-- The function `x ↦ 1 / (cosh (π x) + cos (π a))` is integrable if `sin (π a) ≠ 0`. -/
private theorem integrable_inv_cosh_add_cos {a : ℝ} (hs : Real.sin (π * a) ≠ 0) :
    Integrable fun x : ℝ ↦ (Real.cosh (π * x) + Real.cos (π * a))⁻¹ := by
  have hc : Real.cos (π * a) ^ 2 < 1 := by
    linarith [Real.sin_sq_add_cos_sq (π * a), sq_pos_of_ne_zero hs]
  have h : Integrable fun x : ℝ ↦ (Real.cos (π * a) + 1 * Real.cosh |x|)⁻¹ :=
    MeasureTheory.integrable_comp_abs (integrableOn_Ioi_inv_add_mul_cosh one_pos
      (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hc)).1)
  refine (h.comp_mul_left' Real.pi_ne_zero).congr (.of_forall fun x ↦ ?_)
  simp only [Real.cosh_abs, one_mul, add_comm]

/-- The function `x ↦ sin (π a) / (2 (cosh (π x) + cos (π a)))` is integrable for every real `a`. If
`cos (π a) = -1`, then `sin (π a) = 0` and the function is `0`. -/
theorem integrable_sin_div_cosh_add_cos (a : ℝ) :
    Integrable fun x : ℝ ↦
      Real.sin (π * a) / (2 * (Real.cosh (π * x) + Real.cos (π * a))) := by
  rcases eq_or_ne (Real.sin (π * a)) 0 with hs | hs
  · simp [hs]
  refine ((integrable_inv_cosh_add_cos hs).const_mul (Real.sin (π * a) / 2)).congr
    (.of_forall fun x ↦ ?_)
  simp only [← div_eq_mul_inv, div_div]

/-- The integrand is integrable on the real line if `sin (π a) ≠ 0`. -/
private theorem integrable_ratioKernel {a : ℝ} (hs : Real.sin (π * a) ≠ 0) (ξ : ℝ) :
    Integrable fun x : ℝ ↦ ratioKernel a ξ x := by
  refine (integrable_inv_cosh_add_cos hs).norm.mono'
    (by unfold ratioKernel; exact Measurable.aestronglyMeasurable (by fun_prop))
    (.of_forall fun x ↦ le_of_eq ?_)
  have h : (-2 * π * ξ * x * I : ℂ) = ((-2 * π * ξ * x : ℝ) : ℂ) * I := by push_cast; ring
  rw [ratioKernel, h, norm_div, norm_exp_ofReal_mul_I, one_div, norm_inv, ← norm_real]
  push_cast
  rfl

/-- The integral of `exp (-2 π i ξ x) / (cosh (π x) + cos (π a))`, multiplied by `1 - exp (4 π ξ)`.
-/
private theorem one_sub_exp_mul_integral_ratioKernel {a : ℝ} (ha : |a| < 1) (ha0 : a ≠ 0)
    (ξ : ℝ) :
    (1 - exp (4 * π * ξ)) * ∫ x : ℝ, ratioKernel a ξ x =
      2 / sin (π * a) * (exp (2 * π * ξ * (1 - a)) - exp (2 * π * ξ * (1 + a))) := by
  have h₁ := intervalIntegral_tendsto_integral
    (integrable_ratioKernel (sin_pi_mul_ne_zero ha ha0) ξ)
    tendsto_neg_atTop_atBot tendsto_id
  have h₂ := tendsto_integral_ratioKernel_vertical a ξ (g := id)
    ((eventually_ge_atTop 0).mono fun X hX ↦ abs_of_nonneg hX)
  have h₃ := tendsto_integral_ratioKernel_vertical a ξ (g := Neg.neg)
    ((eventually_ge_atTop 0).mono fun X hX ↦ by rw [abs_neg, abs_of_nonneg hX])
  have h := ((h₁.const_mul (1 - exp (4 * π * ξ))).add (h₂.const_mul I)).sub (h₃.const_mul I)
  rw [mul_zero, add_zero, sub_zero] at h
  refine tendsto_nhds_unique (h.congr' ?_) tendsto_const_nhds
  filter_upwards [eventually_gt_atTop 0] with X hX using rectangle_ratioKernel ha ha0 ξ hX

/-- `sinh (2 π a ξ) / sinh (2 π ξ)` tends to `a` as `ξ → 0`. -/
private theorem tendsto_sinh_div_sinh (a : ℝ) :
    Tendsto (fun ξ : ℝ ↦ Real.sinh (2 * π * a * ξ) / Real.sinh (2 * π * ξ)) (𝓝[≠] 0) (𝓝 a) := by
  have h (c : ℝ) : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.sinh (c * t)) (𝓝[≠] 0) (𝓝 c) := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul c).sinh).tendsto_slope_zero
    simpa using h
  have h2π : 2 * π ≠ 0 := by positivity
  have hq := (h (2 * π * a)).div (h (2 * π)) h2π
  rw [mul_div_cancel_left₀ a h2π] at hq
  refine hq.congr' (eventually_mem_nhdsWithin.mono fun ξ hξ ↦ ?_)
  exact mul_div_mul_left _ _ (inv_ne_zero hξ)

/-- The Fourier transform at `ξ ≠ 0`. -/
private theorem fourier_sin_div_cosh_add_cos_of_ne_zero {a : ℝ} (ha : |a| < 1) {ξ : ℝ}
    (hξ : ξ ≠ 0) :
    𝓕 (fun x : ℝ ↦ ((Real.sin (π * a) /
        (2 * (Real.cosh (π * x) + Real.cos (π * a))) : ℝ) : ℂ)) ξ =
      ((Real.sinh (2 * π * a * ξ) / Real.sinh (2 * π * ξ) : ℝ) : ℂ) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [Real.fourier_real_eq]
  have hs : sin (π * a : ℂ) ≠ 0 := by exact_mod_cast sin_pi_mul_ne_zero ha ha0
  have hF : 𝓕 (fun x : ℝ ↦ ((Real.sin (π * a) /
      (2 * (Real.cosh (π * x) + Real.cos (π * a))) : ℝ) : ℂ)) ξ =
        sin (π * a) / 2 * ∫ x : ℝ, ratioKernel a ξ x := by
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have h : (((-2 * π * x * ξ : ℝ) : ℂ) * I) = -2 * π * ξ * x * I := by push_cast; ring
    simp only [ratioKernel, h, smul_eq_mul]
    push_cast
    rw [← div_div]
    ring
  have hJ := one_sub_exp_mul_integral_ratioKernel ha ha0 ξ
  have hp : exp (4 * π * ξ : ℂ) = exp (2 * π * ξ) ^ 2 := by
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hsinh : sinh (2 * π * ξ : ℂ) ≠ 0 := by
    exact_mod_cast Real.sinh_ne_zero.2 (mul_ne_zero (by positivity) hξ)
  have hden : (1 : ℂ) - exp (2 * π * ξ) ^ 2 = -2 * exp (2 * π * ξ) * sinh (2 * π * ξ) := by
    rw [sinh, exp_neg]
    field_simp [exp_ne_zero]
    ring
  have hnum : exp (2 * π * ξ * (1 - a) : ℂ) - exp (2 * π * ξ * (1 + a)) =
      -2 * exp (2 * π * ξ) * sinh (2 * π * a * ξ) := by
    rw [sinh, mul_sub, mul_add, mul_one, exp_sub, exp_add, exp_neg, mul_right_comm _ (ξ : ℂ) a]
    field_simp [exp_ne_zero]
    ring
  rw [hp, hden, hnum] at hJ
  rw [hF]
  push_cast
  rw [eq_div_iff hsinh]
  refine mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.2 two_ne_zero) (exp_ne_zero (2 * π * ξ))) ?_
  calc _ = sin (π * a) / 2 * (-2 * exp (2 * π * ξ) * sinh (2 * π * ξ) *
        ∫ x : ℝ, ratioKernel a ξ x) := by ring
    _ = _ := by
      rw [hJ]
      field_simp

/-- For `|a| < 1` the Fourier transform of `x ↦ sin (π a) / (2 (cosh (π x) + cos (π a)))` is
`sinh (2 π a ξ) / sinh (2 π ξ)` for `ξ ≠ 0`, and `a` at `ξ = 0`. -/
theorem fourier_sin_div_cosh_add_cos {a : ℝ} (ha : |a| < 1) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ ((Real.sin (π * a) /
        (2 * (Real.cosh (π * x) + Real.cos (π * a))) : ℝ) : ℂ)) ξ =
      if ξ = 0 then (a : ℂ) else
        ((Real.sinh (2 * π * a * ξ) / Real.sinh (2 * π * ξ) : ℝ) : ℂ) := by
  split_ifs with hξ
  · subst hξ
    have hc := (integrable_sin_div_cosh_add_cos a).ofReal (𝕜 := ℂ) |>.continuous_fourier
    refine tendsto_nhds_unique ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
    refine ((continuous_ofReal.tendsto a).comp (tendsto_sinh_div_sinh a)).congr' ?_
    exact eventually_mem_nhdsWithin.mono fun ξ hξ ↦
      (fourier_sin_div_cosh_add_cos_of_ne_zero ha hξ).symm
  · exact fourier_sin_div_cosh_add_cos_of_ne_zero ha hξ

/-- The hyperbolic secant `x ↦ 1 / cosh (π x)` is its own Fourier transform. -/
theorem fourier_inv_cosh_pi_mul (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (((Real.cosh (π * x))⁻¹ : ℝ) : ℂ)) ξ = ((Real.cosh (π * ξ))⁻¹ : ℝ) := by
  have ha : |(2⁻¹ : ℝ)| < 1 := by norm_num
  have h2 : 𝓕 (fun x : ℝ ↦ (((Real.cosh (π * x))⁻¹ : ℝ) : ℂ)) ξ =
      2 * 𝓕 (fun x : ℝ ↦ ((Real.sin (π * 2⁻¹) /
        (2 * (Real.cosh (π * x) + Real.cos (π * 2⁻¹))) : ℝ) : ℂ)) ξ := by
    rw [Real.fourier_real_eq, Real.fourier_real_eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [← div_eq_mul_inv, Real.sin_pi_div_two, Real.cos_pi_div_two, add_zero,
      Circle.smul_def, smul_eq_mul]
    push_cast
    field_simp
  rw [h2, fourier_sin_div_cosh_add_cos ha]
  split_ifs with hξ
  · simp [hξ]
  · have hs : Real.sinh (π * ξ) ≠ 0 := Real.sinh_ne_zero.2 (mul_ne_zero Real.pi_ne_zero hξ)
    have h₁ : 2 * π * 2⁻¹ * ξ = π * ξ := by ring
    rw [h₁, mul_assoc 2 π ξ, Real.sinh_two_mul]
    have hc := (Real.cosh_pos (π * ξ)).ne'
    norm_cast
    field_simp

end TauCeti
