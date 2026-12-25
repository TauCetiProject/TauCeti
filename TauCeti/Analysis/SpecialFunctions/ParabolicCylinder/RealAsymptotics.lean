/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import TauCeti.Analysis.SpecialFunctions.Dawson
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
import Mathlib.Analysis.SpecificLimits.RCLike
import TauCeti.Analysis.Calculus.Deriv.Growth
import TauCeti.Analysis.SpecialFunctions.Gaussian.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Erfc
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Hermite
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.LaplaceForm
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Recurrences
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.StandardWronskians

/-!
# Leading behaviour of Weber's functions on the positive real axis

For every complex `a`, as `x → +∞` along the real axis,

* `U(a, x) ∼ x^{−a−½} e^{−x²/4}`,
* `V(a, x) ∼ √(2/π) x^{a−½} e^{x²/4}`.

These are the leading terms of the expansions DLMF 12.9.1 and 12.9.2.

For `Re a > −½` the equivalence for `U` follows from the Laplace form DLMF 12.5.1: the
substitution `t = u/x` turns the integral into `x^{−a−½} ∫₀^∞ u^{a−½} e^{−u²/(2x²) − u} du`, and
the last integral tends to `Γ(a + ½)`. The recurrence DLMF 12.8.1 extends it to every `a`. The
equivalence for `V` follows from the one for `U` through the Wronskian DLMF 12.2.10, which gives
`(V/U)′ = √(2/π)/U²`: the right side is equivalent to the derivative of `√(2/π) x^{2a} e^{x²/2}`,
and l'Hôpital's rule compares the primitives.

At `a = ½` the equivalence for `U` is the classical `erfc t ∼ e^{−t²}/(t√π)`, and at `a = −½` the
equivalence for `V` is `F(t) ∼ 1/(2t)` for Dawson's integral `F`.

## Main results

* `TauCeti.isEquivalent_parabolicCylinderU_atTop`: `U(a, x) ∼ x^{−a−½} e^{−x²/4}`.
* `TauCeti.eventually_parabolicCylinderU_ne_zero_atTop`: `U(a, x) ≠ 0` for large `x`.
* `TauCeti.isEquivalent_parabolicCylinderV_atTop`: `V(a, x) ∼ √(2/π) x^{a−½} e^{x²/4}`.
* `TauCeti.Real.isEquivalent_erfc_atTop`: `erfc t ∼ e^{−t²}/(t√π)`.
* `TauCeti.isEquivalent_dawson_atTop`: `F(t) ∼ 1/(2t)`.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.9(i)](https://dlmf.nist.gov/12.9.i),
  equations 12.9.1 and 12.9.2.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 6, §6.1,
  p. 207.
-/

public section

open Asymptotics Complex Filter MeasureTheory Set Topology

open scoped Real

namespace TauCeti

/-! ### The function `U` -/

/-- `∫₀^∞ u^{s−1} e^{−u²/(2x²) − u} du → Γ(s)` as `x → +∞`, for `Re s > 0`. -/
private theorem tendsto_integral_cpow_mul_cexp_Gamma {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun x : ℝ => ∫ u in Ioi (0 : ℝ),
      (u : ℂ) ^ (s - 1) * cexp (-(1 / 2 * ((x⁻¹ : ℝ) : ℂ) ^ 2) * (u : ℂ) ^ 2 - 1 * u))
      atTop (𝓝 (Gamma s)) := by
  rw [Gamma_eq_integral hs, GammaIntegral]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => Real.exp (-u) * u ^ (s.re - 1)) (Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ?_) (Real.GammaIntegral_convergent hs) ?_
  · refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
    exact ((continuousAt_ofReal_cpow_const u (s - 1) (Or.inr (ne_of_gt hu))).mul
      (by fun_prop)).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h : (1 / 2 * ((x⁻¹ : ℝ) : ℂ) ^ 2).re = 1 / 2 * x⁻¹ ^ 2 := by
      rw [← ofReal_pow, ← ofReal_one, ← ofReal_ofNat, ← ofReal_div, ← ofReal_mul, ofReal_re]
    rw [norm_cpow_mul_cexp_neg_mul_sq_sub_mul _ _ _ hu, h, mul_comm, sub_re, one_re, one_mul]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (le_of_lt hu) _)
    nlinarith [mul_nonneg (sq_nonneg x⁻¹) (sq_nonneg u)]
  · refine Eventually.of_forall fun u => ?_
    have h : Tendsto (fun x : ℝ => ((x⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    have hc : Continuous fun y : ℂ =>
        (u : ℂ) ^ (s - 1) * cexp (-(1 / 2 * y ^ 2) * (u : ℂ) ^ 2 - 1 * u) := by fun_prop
    have h₀ : ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (s - 1) =
        (u : ℂ) ^ (s - 1) * cexp (-(1 / 2 * ((0 : ℝ) : ℂ) ^ 2) * (u : ℂ) ^ 2 - 1 * u) := by
      push_cast
      ring_nf
    rw [h₀]
    exact (hc.tendsto _).comp h

/-- `x⁻² → 0` in `ℂ` as `x → +∞` along the real axis. -/
private theorem tendsto_inv_ofReal_sq_atTop :
    Tendsto (fun x : ℝ => ((x : ℂ) ^ 2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv₀_cobounded.comp ((tendsto_pow_cobounded_cobounded two_ne_zero).comp
    (RCLike.tendsto_ofReal_atTop_cobounded ℂ))

/-- The leading behaviour of `U` for `Re a > −½`, from the Laplace form DLMF 12.5.1. -/
private theorem isEquivalent_parabolicCylinderU_of_neg_half_lt_re {a : ℂ} (ha : -1 / 2 < a.re) :
    (fun x : ℝ => parabolicCylinderU a x) ~[atTop]
      fun x : ℝ => (x : ℂ) ^ (-a - 1 / 2) * cexp (-(x : ℂ) ^ 2 / 4) := by
  have hs : 0 < (1 / 2 + a).re := by simp; linarith
  have hΓ : Gamma (1 / 2 + a) ≠ 0 := Gamma_ne_zero_of_re_pos hs
  have hlim := (tendsto_integral_cpow_mul_cexp_Gamma hs).div_const (Gamma (1 / 2 + a))
  rw [div_self hΓ] at hlim
  refine isEquivalent_iff_exists_eq_mul.2 ⟨_, hlim, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hpow : ((x⁻¹ : ℝ) : ℂ) ^ (-(1 / 2 + a)) * (x : ℂ) ^ (-a - 1 / 2) = 1 := by
    rw [ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne),
      show -(1 / 2 + a) = -a - 1 / 2 by ring,
      inv_mul_cancel₀ (cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 hx.ne')))]
  have hI : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1 / 2) * cexp (-(t : ℂ) ^ 2 / 2 - x * t) =
      ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (1 / 2 + a - 1) *
        cexp (-(1 / 2) * (v : ℂ) ^ 2 - (1 / ((x⁻¹ : ℝ) : ℂ)) * v) := by
    congr! 4 with t
    · ring
    · rw [ofReal_inv, one_div (_⁻¹), inv_inv]; ring
  rw [Pi.mul_apply, parabolicCylinderU_eq_integral ha, hI,
    integral_cpow_mul_cexp_neg_mul_sq_mul_sq_sub_mul_Ioi_eq_cpow_mul_integral (inv_pos.2 hx)]
  linear_combination (-(cexp (-(x : ℂ) ^ 2 / 4) / Gamma (1 / 2 + a) *
    ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (1 / 2 + a - 1) *
      cexp (-(1 / 2) * (v : ℂ) ^ 2 - (1 / ((x⁻¹ : ℝ) : ℂ)) * v))) * hpow

/-- The recurrence DLMF 12.8.1 carries the leading behaviour of `U` from the parameters `a + 1`
and `a + 2` to `a`. -/
private theorem isEquivalent_parabolicCylinderU_of_add_one_of_add_two {a : ℂ}
    (h₁ : (fun x : ℝ => parabolicCylinderU (a + 1) x) ~[atTop]
      fun x : ℝ => (x : ℂ) ^ (-(a + 1) - 1 / 2) * cexp (-(x : ℂ) ^ 2 / 4))
    (h₂ : (fun x : ℝ => parabolicCylinderU (a + 2) x) ~[atTop]
      fun x : ℝ => (x : ℂ) ^ (-(a + 2) - 1 / 2) * cexp (-(x : ℂ) ^ 2 / 4)) :
    (fun x : ℝ => parabolicCylinderU a x) ~[atTop]
      fun x : ℝ => (x : ℂ) ^ (-a - 1 / 2) * cexp (-(x : ℂ) ^ 2 / 4) := by
  have hrec (x : ℝ) : parabolicCylinderU a x = x * parabolicCylinderU (a + 1) x +
      (a + 3 / 2) * parabolicCylinderU (a + 2) x := by
    have h := parabolicCylinderU_recurrence (a + 1) x
    rw [add_sub_cancel_right, add_assoc a 1 1, one_add_one_eq_two] at h
    linear_combination -h
  have hpow {x : ℝ} (hx : 0 < x) (n : ℕ) :
      (x : ℂ) ^ (-a - 1 / 2) = (x : ℂ) ^ n * (x : ℂ) ^ (-(a + n) - 1 / 2) := by
    rw [← cpow_natCast, ← cpow_add _ _ (ofReal_ne_zero.2 hx.ne')]
    ring_nf
  have hlead : (fun x : ℝ => (x : ℂ) * parabolicCylinderU (a + 1) x) ~[atTop]
      fun x : ℝ => (x : ℂ) ^ (-a - 1 / 2) * cexp (-(x : ℂ) ^ 2 / 4) := by
    refine (IsEquivalent.refl.mul h₁).congr_right ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have := hpow hx 1
    simp only [Nat.cast_one, pow_one] at this
    simp only [Pi.mul_apply, this, mul_assoc]
  have hrest : (fun x : ℝ => (a + 3 / 2) * parabolicCylinderU (a + 2) x) =o[atTop]
      fun x : ℝ => (x : ℂ) ^ (-a - 1 / 2) * cexp (-(x : ℂ) ^ 2 / 4) := by
    refine (h₂.isBigO.const_mul_left _).trans_isLittleO ?_
    refine (((isLittleO_one_iff ℂ).2 tendsto_inv_ofReal_sq_atTop).mul_isBigO
      (isBigO_refl _ _)).congr' ?_ (.of_forall fun x => one_mul _)
    filter_upwards [eventually_gt_atTop 0] with x hx
    have := hpow hx 2
    rw [Nat.cast_ofNat] at this
    rw [this, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero 2 (ofReal_ne_zero.2 hx.ne'))]
  exact (hlead.add_isLittleO hrest).congr_left (.of_forall fun x => (hrec x).symm)

/-- **Leading behaviour of `U`**: for every complex `a`, `U(a, x) ∼ x^{−a−½} e^{−x²/4}` as
`x → +∞` along the real axis. This is the leading term of DLMF 12.9.1. -/
theorem isEquivalent_parabolicCylinderU_atTop (a : ℂ) :
    (fun x : ℝ => parabolicCylinderU a x) ~[atTop]
      fun x : ℝ => (x : ℂ) ^ (-a - 1 / 2) * cexp (-(x : ℂ) ^ 2 / 4) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-1 / 2 - a.re)
  induction n generalizing a with
  | zero => exact isEquivalent_parabolicCylinderU_of_neg_half_lt_re (by simpa using hn)
  | succ n ih =>
    push_cast at hn
    exact isEquivalent_parabolicCylinderU_of_add_one_of_add_two
      (ih (a + 1) (by simp; linarith)) (ih (a + 2) (by simp; linarith))

/-- For every complex `a`, `U(a, x) ≠ 0` for all sufficiently large real `x`. -/
theorem eventually_parabolicCylinderU_ne_zero_atTop (a : ℂ) :
    ∀ᶠ x : ℝ in atTop, parabolicCylinderU a x ≠ 0 := by
  filter_upwards [(isEquivalent_parabolicCylinderU_atTop a).symm.isBigO.eq_zero_imp,
    eventually_gt_atTop 0] with x h hx h₀
  exact mul_ne_zero (cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 hx.ne'))) (exp_ne_zero _) (h h₀)

/-! ### The function `V` -/

/-- The derivative of `x^{2a} e^{x²/2}` for `x > 0`. -/
private theorem hasDerivAt_cpow_mul_cexp_sq (a : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ (2 * a) * cexp ((y : ℂ) ^ 2 / 2))
      ((1 + 2 * a * ((x : ℂ) ^ 2)⁻¹) * ((x : ℂ) ^ (2 * a + 1) * cexp ((x : ℂ) ^ 2 / 2))) x := by
  have hx₀ : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h₁ : HasDerivAt (fun z : ℂ => z ^ (2 * a)) (2 * a * (x : ℂ) ^ (2 * a - 1)) (x : ℂ) := by
    simpa using (hasDerivAt_id' (x : ℂ)).cpow_const (c := 2 * a) (ofReal_mem_slitPlane.2 hx)
  have h₂ : HasDerivAt (fun z : ℂ => cexp (z ^ 2 / 2)) (cexp ((x : ℂ) ^ 2 / 2) * x) (x : ℂ) := by
    convert ((hasDerivAt_pow 2 (x : ℂ)).div_const 2).cexp using 1
    simp
  refine (h₁.mul h₂).comp_ofReal.congr_deriv ?_
  rw [cpow_sub _ _ hx₀, cpow_add _ _ hx₀, cpow_one]
  field_simp
  ring

/-- The derivative of `x^{2r} e^{x²/2}` for `x > 0`. -/
private theorem hasDerivAt_rpow_mul_exp_sq (r : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => y ^ (2 * r) * Real.exp (y ^ 2 / 2))
      ((1 + 2 * r * (x ^ 2)⁻¹) * (x ^ (2 * r + 1) * Real.exp (x ^ 2 / 2))) x := by
  have h₂ : HasDerivAt (fun y : ℝ => Real.exp (y ^ 2 / 2)) (Real.exp (x ^ 2 / 2) * x) x := by
    convert ((hasDerivAt_pow 2 x).div_const 2).exp using 1
    simp
  refine ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).mul h₂).congr_deriv ?_
  rw [Real.rpow_sub_one hx.ne', Real.rpow_add_one hx.ne']
  field_simp
  ring

/-- `x^{2r} e^{x²/2} → +∞` as `x → +∞`, for every real `r`. -/
private theorem tendsto_rpow_mul_exp_sq_atTop (r : ℝ) :
    Tendsto (fun x : ℝ => x ^ (2 * r) * Real.exp (x ^ 2 / 2)) atTop atTop := by
  refine ((tendsto_exp_mul_div_rpow_atTop (-r) (1 / 2) one_half_pos).comp
    (tendsto_pow_atTop two_ne_zero)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Function.comp_apply, Real.rpow_neg (sq_nonneg x), div_inv_eq_mul, mul_comm (2 : ℝ),
    ← Real.rpow_natCast_mul hx.le, Nat.cast_ofNat]
  ring_nf

/-- The norm of `x^b e^{x²/2}` for `x > 0`. -/
private theorem norm_cpow_mul_cexp_sq (b : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) ^ b * cexp ((x : ℂ) ^ 2 / 2)‖ = x ^ b.re * Real.exp (x ^ 2 / 2) := by
  have h := norm_cpow_mul_cexp_neg_mul_sq_sub_mul ((-(1 / 2) : ℝ) : ℂ) b 0 hx
  rw [ofReal_re, zero_re] at h
  convert h using 4
  · push_cast
    ring
  · ring

/-- The derivative of `x^{2r} e^{x²/2}` is eventually at least half of `x^{2r+1} e^{x²/2}`. -/
private theorem eventually_half_mul_le_deriv_rpow_mul_exp_sq (r : ℝ) :
    ∀ᶠ x : ℝ in atTop, 1 / 2 * (x ^ (2 * r + 1) * Real.exp (x ^ 2 / 2)) ≤
      (1 + 2 * r * (x ^ 2)⁻¹) * (x ^ (2 * r + 1) * Real.exp (x ^ 2 / 2)) := by
  have h := ((tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop (α := ℝ) two_ne_zero)).const_mul (2 * r)).const_add 1
  rw [mul_zero, add_zero] at h
  filter_upwards [h.eventually_const_le one_half_lt_one, eventually_gt_atTop 0] with x hx hx₀
  exact mul_le_mul_of_nonneg_right hx (by positivity)

/-- `x^{2a+1} e^{x²/2}` is `O` of the derivative of `x^{2 Re a} e^{x²/2}`. -/
private theorem isBigO_cpow_mul_cexp_sq (a : ℂ) :
    (fun x : ℝ => (x : ℂ) ^ (2 * a + 1) * cexp ((x : ℂ) ^ 2 / 2)) =O[atTop] fun x : ℝ =>
      (1 + 2 * a.re * (x ^ 2)⁻¹) * (x ^ (2 * a.re + 1) * Real.exp (x ^ 2 / 2)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_half_mul_le_deriv_rpow_mul_exp_sq a.re, eventually_gt_atTop 0]
    with x hx hx₀
  have hre : (2 * a + 1).re = 2 * a.re + 1 := by simp
  rw [norm_cpow_mul_cexp_sq _ hx₀, hre]
  linarith [Real.le_norm_self
    ((1 + 2 * a.re * (x ^ 2)⁻¹) * (x ^ (2 * a.re + 1) * Real.exp (x ^ 2 / 2)))]

/-- `V/U` has derivative `√(2/π)/U²` along the real axis where `U ≠ 0`, by the Wronskian
DLMF 12.2.10. -/
private theorem hasDerivAt_parabolicCylinderV_div_parabolicCylinderU {a : ℂ} {x : ℝ}
    (hx : parabolicCylinderU a x ≠ 0) :
    HasDerivAt (fun y : ℝ => parabolicCylinderV a y / parabolicCylinderU a y)
      (√(2 / π) / parabolicCylinderU a x ^ 2) x := by
  refine ((differentiable_parabolicCylinderV a x).hasDerivAt.div
    (differentiable_parabolicCylinderU a x).hasDerivAt hx).comp_ofReal.congr_deriv ?_
  rw [← parabolicCylinderU_mul_deriv_parabolicCylinderV_sub a x]
  ring

/-- `V(a, x)/U(a, x) ∼ √(2/π) x^{2a} e^{x²/2}` as `x → +∞`, by comparing derivatives. -/
private theorem isEquivalent_parabolicCylinderV_div_parabolicCylinderU (a : ℂ) :
    (fun x : ℝ => parabolicCylinderV a x / parabolicCylinderU a x) ~[atTop]
      fun x : ℝ => (√(2 / π) : ℂ) * ((x : ℂ) ^ (2 * a) * cexp ((x : ℂ) ^ 2 / 2)) := by
  set c : ℂ := (√(2 / π) : ℂ)
  have hc : c ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  -- the common leading term of the derivatives of the two sides
  set D : ℝ → ℂ := fun x => (x : ℂ) ^ (2 * a + 1) * cexp ((x : ℂ) ^ 2 / 2)
  have hF : (fun x : ℝ => c / parabolicCylinderU a x ^ 2) ~[atTop] fun x => c * D x := by
    refine (IsEquivalent.refl.div ((isEquivalent_parabolicCylinderU_atTop a).pow 2)).congr_right
      (.of_forall fun x => ?_)
    simp only [Pi.div_apply, Pi.pow_apply, D]
    rw [div_eq_mul_inv, mul_pow, ← cpow_nat_mul, ← exp_natCast_mul, mul_inv, ← cpow_neg, ← exp_neg]
    ring_nf
  have hK : (fun x : ℝ => c * ((1 + 2 * a * ((x : ℂ) ^ 2)⁻¹) * D x)) ~[atTop]
      fun x => c * D x := by
    refine IsEquivalent.refl.mul (isEquivalent_iff_exists_eq_mul.2
      ⟨fun x : ℝ => 1 + 2 * a * ((x : ℂ) ^ 2)⁻¹, ?_, .rfl⟩)
    simpa using (tendsto_inv_ofReal_sq_atTop.const_mul (2 * a)).const_add 1
  have hlo := isLittleO_atTop_of_hasDerivAt
    (f := fun x : ℝ => parabolicCylinderV a x / parabolicCylinderU a x -
      c * ((x : ℂ) ^ (2 * a) * cexp ((x : ℂ) ^ 2 / 2)))
    ((eventually_parabolicCylinderU_ne_zero_atTop a).mp ((eventually_gt_atTop 0).mono fun x hx h =>
      (hasDerivAt_parabolicCylinderV_div_parabolicCylinderU h).sub
        ((hasDerivAt_cpow_mul_cexp_sq a hx).const_mul c)))
    ((eventually_gt_atTop 0).mono fun x hx => hasDerivAt_rpow_mul_exp_sq a.re hx)
    ((eventually_half_mul_le_deriv_rpow_mul_exp_sq a.re).mp ((eventually_ge_atTop 0).mono
      fun x hx h => le_trans (by positivity) h)) (tendsto_rpow_mul_exp_sq_atTop a.re)
    ((hF.trans hK.symm).isLittleO.trans_isBigO
      (hK.isBigO.trans ((isBigO_cpow_mul_cexp_sq a).const_mul_left c)))
  refine hlo.trans_isBigO (IsBigO.of_bound ‖c‖⁻¹ ?_)
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [norm_mul c, norm_cpow_mul_cexp_sq _ hx, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hc)]
  simp [abs_of_nonneg (Real.rpow_nonneg hx.le _)]

/-- **Leading behaviour of `V`**: for every complex `a`, `V(a, x) ∼ √(2/π) x^{a−½} e^{x²/4}` as
`x → +∞` along the real axis. This is the leading term of DLMF 12.9.2. -/
theorem isEquivalent_parabolicCylinderV_atTop (a : ℂ) :
    (fun x : ℝ => parabolicCylinderV a x) ~[atTop]
      fun x : ℝ => (√(2 / π) : ℂ) * (x : ℂ) ^ (a - 1 / 2) * cexp ((x : ℂ) ^ 2 / 4) := by
  refine (((isEquivalent_parabolicCylinderV_div_parabolicCylinderU a).mul
    (isEquivalent_parabolicCylinderU_atTop a)).congr_left ?_).congr_right ?_
  · filter_upwards [eventually_parabolicCylinderU_ne_zero_atTop a] with x hx
    exact div_mul_cancel₀ _ hx
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have h₁ : (x : ℂ) ^ (a - 1 / 2) = (x : ℂ) ^ (2 * a) * (x : ℂ) ^ (-a - 1 / 2) := by
      rw [← cpow_add _ _ (ofReal_ne_zero.2 hx.ne')]
      ring_nf
    have h₂ : cexp ((x : ℂ) ^ 2 / 4) = cexp ((x : ℂ) ^ 2 / 2) * cexp (-(x : ℂ) ^ 2 / 4) := by
      rw [← exp_add]
      ring_nf
    rw [Pi.mul_apply, h₁, h₂]
    ring

/-! ### The complementary error function and Dawson's integral -/

/-- `erfc t ∼ e^{−t²}/(t√π)` as `t → +∞`, the case `a = ½` of the leading behaviour of
`U(a, ·)`. -/
theorem Real.isEquivalent_erfc_atTop :
    Real.erfc ~[atTop] fun t : ℝ => Real.exp (-t ^ 2) / (t * √π) := by
  have h2 : Tendsto (fun t : ℝ => √2 * t) atTop atTop :=
    tendsto_id.const_mul_atTop (Real.sqrt_pos.2 two_pos)
  have h := (IsEquivalent.refl (u := fun t : ℝ => ((√(2 / π) * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ))
    (l := atTop)).mul ((isEquivalent_parabolicCylinderU_atTop (1 / 2)).comp_tendsto h2)
  have hc : √(2 / π) * √(π / 2) = 1 := by
    rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ Real.pi_ne_zero, div_self two_ne_zero,
      Real.sqrt_one]
  have hexp (t : ℝ) : Real.exp (-t ^ 2 / 2) * Real.exp ((√2 * t) ^ 2 / 4) = 1 := by
    rw [← Real.exp_add, mul_pow, Real.sq_sqrt zero_le_two, ← Real.exp_zero]
    ring_nf
  have h' : (fun t : ℝ => (Real.erfc t : ℂ)) ~[atTop]
      fun t : ℝ => ((Real.exp (-t ^ 2) / (t * √π) : ℝ) : ℂ) := by
    refine (h.congr_left (.of_forall fun t => ?_)).congr_right ?_
    · simp only [Pi.mul_apply, Function.comp_apply]
      rw [parabolicCylinderU_one_half_ofReal, ← ofReal_mul,
        mul_div_cancel_left₀ _ (Real.sqrt_pos.2 two_pos).ne']
      congr 1
      linear_combination Real.erfc t * √(2 / π) * √(π / 2) * hexp t + Real.erfc t * hc
    · filter_upwards [eventually_gt_atTop 0] with t ht
      simp only [Pi.mul_apply, Function.comp_apply]
      rw [show (-(1 / 2) - 1 / 2 : ℂ) = -1 by norm_num, cpow_neg_one,
        show cexp (-((√2 * t : ℝ) : ℂ) ^ 2 / 4) = ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) by
          rw [ofReal_exp, ← ofReal_pow, mul_pow, Real.sq_sqrt zero_le_two]
          push_cast
          ring_nf, ← ofReal_inv, ← ofReal_mul, ← ofReal_mul]
      congr 1
      have hsq : Real.exp (-t ^ 2) = Real.exp (-t ^ 2 / 2) * Real.exp (-t ^ 2 / 2) := by
        rw [← Real.exp_add, add_halves]
      rw [hsq, Real.sqrt_div zero_le_two]
      field_simp
  refine isLittleO_ofReal_left.1 (isLittleO_ofReal_right.1 ?_)
  exact h'.isLittleO.congr_left fun t => (ofReal_sub _ _).symm

/-- `F(t) ∼ 1/(2t)` as `t → +∞` along the real axis for Dawson's integral `F`, the case `a = −½`
of the leading behaviour of `V(a, ·)`. -/
theorem isEquivalent_dawson_atTop :
    (fun t : ℝ => dawson t) ~[atTop] fun t : ℝ => 1 / (2 * (t : ℂ)) := by
  have h2 : Tendsto (fun t : ℝ => √2 * t) atTop atTop :=
    tendsto_id.const_mul_atTop (Real.sqrt_pos.2 two_pos)
  have hs : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne'
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hs2 : (√2 : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt zero_le_two, ofReal_ofNat]
  have h := (IsEquivalent.refl (u := fun t : ℝ => (√π : ℂ) / 2 * cexp (-(t : ℂ) ^ 2 / 2))
    (l := atTop)).mul ((isEquivalent_parabolicCylinderV_atTop (-1 / 2)).comp_tendsto h2)
  have hexp (t : ℝ) : cexp (-(t : ℂ) ^ 2 / 2) * cexp (((√2 * t : ℝ) : ℂ) ^ 2 / 4) = 1 := by
    rw [← exp_add, ofReal_mul, mul_pow, hs2, ← exp_zero]
    ring_nf
  refine (h.congr_left (.of_forall fun t => ?_)).congr_right (.of_forall fun t => ?_)
  · simp only [Pi.mul_apply, Function.comp_apply]
    rw [parabolicCylinderV_neg_one_half, ofReal_mul, mul_div_cancel_left₀ _ hs, ← ofReal_mul]
    linear_combination dawson t * (cexp (-(t : ℂ) ^ 2 / 2) *
      cexp (((√2 * t : ℝ) : ℂ) ^ 2 / 4) * mul_inv_cancel₀ hπ + hexp t)
  · simp only [Pi.mul_apply, Function.comp_apply]
    rw [show (-1 / 2 - 1 / 2 : ℂ) = -1 by norm_num, cpow_neg_one, Real.sqrt_div zero_le_two,
      ofReal_div, ofReal_mul √2 t, mul_inv]
    have he := hexp t
    rw [ofReal_mul] at he
    calc _ = (√π * (√π : ℂ)⁻¹) * (√2 * (√2 : ℂ)⁻¹) *
          (cexp (-(t : ℂ) ^ 2 / 2) * cexp (((√2 : ℂ) * t) ^ 2 / 4)) * (1 / (2 * (t : ℂ))) := by ring
      _ = _ := by rw [he, mul_inv_cancel₀ hπ, mul_inv_cancel₀ hs, one_mul, one_mul, one_mul]

end TauCeti
