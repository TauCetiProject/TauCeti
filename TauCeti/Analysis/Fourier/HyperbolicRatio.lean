/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import TauCeti.Analysis.Complex.VerticalStrip.PoissonKernel.Basic
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Residue.VerticalLineShift
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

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

which is the formula for `ξ ≠ 0`. The value at `ξ = 0` follows from the mass of the
reflected strip Poisson kernel, whose integrability is given by `integrable_stripPoissonKernel`.

## Main results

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

open Complex.HadamardThreeLines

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
    convert Complex.cosh_periodic (π * z) using 2
    push_cast
    ring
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

/-- The rotated kernel has uniformly vanishing horizontal sides. -/
private theorem ratioKernel_bound (a ξ : ℝ) :
    ∃ B : ℝ → ℝ, Tendsto B atTop (𝓝 0) ∧ ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (-2 : ℝ) 0,
      ‖ratioKernel a ξ (-I * (x + T * I))‖ ≤ B T ∧
      ‖ratioKernel a ξ (-I * (x - T * I))‖ ≤ B T := by
  have hsinh : Tendsto (fun X ↦ Real.sinh (π * X)) atTop atTop :=
    Real.tendsto_sinh_atTop.comp (tendsto_id.const_mul_atTop Real.pi_pos)
  refine ⟨_, (tendsto_atTop_add_const_right _ (-1) hsinh).const_div_atTop
    (Real.exp (4 * π * |ξ|)), ?_⟩
  filter_upwards [hsinh.eventually_gt_atTop 1, eventually_ge_atTop 0] with T ht hT
  intro x hx
  have aux (z : ℂ) (hr : |z.re| = T) (hi : z.im = -x) := by
    have h := norm_ratioKernel_le a ξ (z := z) (by linarith [hx.2]) (by linarith [hx.1])
      (by rwa [hr])
    rw [hr] at h
    exact h
  constructor <;> apply aux <;> simp [abs_of_nonneg hT, sub_eq_add_neg]

/-! ### The Fourier transform -/

/-- The real-axis kernel is the Fourier character times the reciprocal denominator. -/
private theorem ratioKernel_real (a ξ x : ℝ) :
    ratioKernel a ξ x = Real.fourierChar (-inner ℝ x ξ) •
      (((Real.cosh (π * x) + Real.cos (π * a))⁻¹ : ℝ) : ℂ) := by
  simp only [ratioKernel, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
    Real.inner_apply, div_eq_mul_inv]
  push_cast
  ring_nf

/-- The sum of the two residues after rotation by a right angle. -/
private theorem ratioKernel_residue_sum {a : ℝ} (hs : Real.sin (π * a) ≠ 0) (ξ : ℝ) :
    2 * π * ∑ p ∈ ({(a : ℂ) - 1, -1 - (a : ℂ)} : Finset ℂ),
        residue (fun w ↦ ratioKernel a ξ (-I * w)) p =
      2 / sin (π * a) * (exp (2 * π * ξ * (1 - a)) - exp (2 * π * ξ * (1 + a))) := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at hs
  have hne : (a : ℂ) - 1 ≠ -1 - (a : ℂ) := by
    intro h
    have := congrArg re h
    simp at this
    exact ha0 (by linarith)
  have hr₂ := residue_ratioKernel (a := -a) (by simpa using hs) ξ
  have hk : ratioKernel (-a) ξ = ratioKernel a ξ := by
    funext z
    simp [ratioKernel]
  rw [hk] at hr₂
  simp only [ofReal_neg, sub_neg_eq_add, mul_neg, sin_neg] at hr₂
  rw [Finset.sum_pair hne, residue_comp_const_mul,
    residue_comp_const_mul, show -I * (a - 1) = (1 - a) * I by ring,
    show -I * (-1 - (a : ℂ)) = (1 + a) * I by ring, residue_ratioKernel hs, hr₂]
  have hs' : sin (π * a : ℂ) ≠ 0 := by exact_mod_cast hs
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [inv_neg, inv_I, neg_neg]
  field_simp
  ring

/-- Shift the rotated kernel across the two poles on the negative real axis. -/
private theorem one_sub_exp_mul_integral_ratioKernel {a : ℝ} (ha : |a| < 1) (ha0 : a ≠ 0)
    (ξ : ℝ) :
    (1 - exp (4 * π * ξ)) * ∫ x : ℝ, ratioKernel a ξ x =
      2 / sin (π * a) * (exp (2 * π * ξ * (1 - a)) - exp (2 * π * ξ * (1 + a))) := by
  have hs := sin_pi_mul_ne_zero_of_mem_Ioo_of_ne_zero (abs_lt.mp ha) ha0
  have hi : Integrable fun x : ℝ ↦ ratioKernel a ξ x := by
    simp_rw [ratioKernel_real]
    apply (Real.fourierIntegral_convergent_iff ξ).2
    apply Integrable.ofReal
    refine ((integrable_stripPoissonKernel (1 - a)).const_mul (2 / Real.sin (π * a))).congr
      (.of_forall fun x ↦ ?_)
    simp only [stripPoissonKernel_one_sub, div_eq_mul_inv, mul_inv]
    field_simp
    exact one_div _
  obtain ⟨ha₁, ha₂⟩ := abs_lt.1 ha
  let G := fun w ↦ ratioKernel a ξ (-I * w)
  have hdiff {s : Set ℂ} (hs : ∀ z ∈ s, -2 ≤ z.re ∧ z.re ≤ 0) :
      DifferentiableOn ℂ G (s \ ({(a : ℂ) - 1, -1 - (a : ℂ)} : Finset ℂ)) := by
    intro z hz
    obtain ⟨hl, hu⟩ := hs z hz.1
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold G ratioKernel
    refine DifferentiableAt.fun_div (by fun_prop) (by fun_prop) fun h ↦ hz.2 ?_
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_eq_of_cosh_add_cos_eq_zero ha (z := -I * z)
        (by simpa using hu) (by simp; linarith) h with he | he
    · left
      apply mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero)
      linear_combination he
    · right
      apply mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero)
      linear_combination he
  have h0 (y : ℝ) : G ((0 : ℝ) + y * I) = ratioKernel a ξ y := by
    simp [G, mul_left_comm I]
  have h2 (y : ℝ) : G ((-2 : ℝ) + y * I) = exp (4 * π * ξ) * ratioKernel a ξ y := by
    rw [← ratioKernel_add_two_mul_I]
    unfold G
    congr 1
    push_cast
    linear_combination -y * I_sq
  obtain ⟨B, hB, hb⟩ := ratioKernel_bound a ξ
  have hr := integral_vertical_sub_eq_two_pi_mul_sum_residue_of_norm_le G
    (d := -2) (c := 0) (by norm_num) {(a : ℂ) - 1, -1 - (a : ℂ)}
    (by simp; constructor <;> constructor <;> linarith)
    (hdiff fun _ hz ↦ hz).continuousOn (hdiff fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩)
    (by simp_rw [h0]; exact hi) (by simp_rw [h2]; exact hi.const_mul _) hB hb
  simp_rw [h0, h2, integral_const_mul] at hr
  rw [sub_mul, one_mul, hr, ratioKernel_residue_sum hs]

/-- The Fourier transform at `ξ ≠ 0`. -/
private theorem fourier_sin_div_cosh_add_cos_of_ne_zero {a : ℝ} (ha : |a| < 1) {ξ : ℝ}
    (hξ : ξ ≠ 0) :
    𝓕 (fun x : ℝ ↦ ((Real.sin (π * a) /
        (2 * (Real.cosh (π * x) + Real.cos (π * a))) : ℝ) : ℂ)) ξ =
      ((Real.sinh (2 * π * a * ξ) / Real.sinh (2 * π * ξ) : ℝ) : ℂ) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [Real.fourier_real_eq]
  have hs : sin (π * a : ℂ) ≠ 0 := by
    exact_mod_cast sin_pi_mul_ne_zero_of_mem_Ioo_of_ne_zero (abs_lt.mp ha) ha0
  have hF : 𝓕 (fun x : ℝ ↦ ((Real.sin (π * a) /
      (2 * (Real.cosh (π * x) + Real.cos (π * a))) : ℝ) : ℂ)) ξ =
        sin (π * a) / 2 * ∫ x : ℝ, ratioKernel a ξ x := by
    simp_rw [ratioKernel_real]
    rw [← Real.fourier_eq, ← smul_eq_mul (sin (π * a : ℂ) / 2), ← Pi.smul_apply,
      ← Real.fourier_const_smul]
    refine congrArg (fun f : ℝ → ℂ ↦ 𝓕 f ξ) ?_
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [← div_div, div_eq_mul_inv _ (cosh _ + _)]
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
    have hu : 1 - a ∈ Ioo (0 : ℝ) 2 := by
      obtain ⟨hl, hu⟩ := abs_lt.mp ha
      constructor <;> linarith
    simp_rw [← stripPoissonKernel_one_sub]
    rw [Real.fourier_apply_zero, integral_complex_ofReal, integral_stripPoissonKernel hu,
      sub_sub_cancel]
  · exact fourier_sin_div_cosh_add_cos_of_ne_zero ha hξ

/-- The hyperbolic secant `x ↦ 1 / cosh (π x)` is its own Fourier transform. -/
theorem fourier_inv_cosh_pi_mul (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (((Real.cosh (π * x))⁻¹ : ℝ) : ℂ)) ξ = ((Real.cosh (π * ξ))⁻¹ : ℝ) := by
  have ha : |(2⁻¹ : ℝ)| < 1 := by norm_num
  have h2 : 𝓕 (fun x : ℝ ↦ (((Real.cosh (π * x))⁻¹ : ℝ) : ℂ)) ξ =
      2 * 𝓕 (fun x : ℝ ↦ ((Real.sin (π * 2⁻¹) /
        (2 * (Real.cosh (π * x) + Real.cos (π * 2⁻¹))) : ℝ) : ℂ)) ξ := by
    rw [← smul_eq_mul, ← Pi.smul_apply,
      ← Real.fourier_const_smul]
    refine congrArg (fun f : ℝ → ℂ ↦ 𝓕 f ξ) ?_
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, ← div_eq_mul_inv, Real.sin_pi_div_two,
      Real.cos_pi_div_two, add_zero]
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
