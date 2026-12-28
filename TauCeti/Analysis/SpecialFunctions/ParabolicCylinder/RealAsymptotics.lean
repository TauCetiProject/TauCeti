/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.Deriv.Growth
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.RCLike.AtInfinity
import TauCeti.Analysis.SpecialFunctions.Gaussian.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.LaplaceForm
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Recurrences
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.StandardWronskians
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv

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

## Main results

* `TauCeti.isEquivalent_parabolicCylinderU_atTop`: `U(a, x) ∼ x^{−a−½} e^{−x²/4}`.
* `TauCeti.eventually_parabolicCylinderU_ne_zero_atTop`: `U(a, x) ≠ 0` for large `x`.
* `TauCeti.isEquivalent_parabolicCylinderV_atTop`: `V(a, x) ∼ √(2/π) x^{a−½} e^{x²/4}`.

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

/-- The leading behaviour of `U` for `Re a > −½`, from the Laplace form DLMF 12.5.1. -/
private theorem isEquivalent_parabolicCylinderU_of_neg_half_lt_re {a : ℂ} (ha : -1 / 2 < a.re) :
    (fun x : ℝ => parabolicCylinderU a x) ~[atTop]
      fun x : ℝ => (x : ℂ) ^ (-a - 1 / 2) * cexp (-(x : ℂ) ^ 2 / 4) := by
  have hs : 0 < (1 / 2 + a).re := by simp; linarith
  have hΓ : Gamma (1 / 2 + a) ≠ 0 := Gamma_ne_zero_of_re_pos hs
  -- after rescaling, the quadratic rate is `b = x⁻²/2`, which tends to `0`
  have hrate : Tendsto (fun x : ℝ => 1 / 2 * ((x⁻¹ : ℝ) : ℂ) ^ 2) atTop
      (𝓝[{b | 0 ≤ b.re}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun x => ?_⟩
    · have h : Tendsto (fun x : ℝ => ((x : ℂ) ^ 2)⁻¹) atTop (𝓝 0) :=
        RCLike.tendsto_inv_ofReal_pow_atTop_zero two_ne_zero
      simpa only [ofReal_inv, inv_pow, mul_zero] using h.const_mul (1 / 2)
    · rw [mem_ofPred_eq, show 1 / 2 * ((x⁻¹ : ℝ) : ℂ) ^ 2 = ((1 / 2 * x⁻¹ ^ 2 : ℝ) : ℂ) by
        push_cast; rfl, ofReal_re]
      positivity
  have hlim := ((tendsto_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi hs
    (z := 1) (by simp)).comp hrate).div_const (Gamma (1 / 2 + a))
  rw [one_cpow, mul_one, div_self hΓ] at hlim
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
  rw [Pi.mul_apply, Function.comp_apply, parabolicCylinderU_eq_integral ha, hI,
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
    have hinv : Tendsto (fun x : ℝ => ((x : ℂ) ^ 2)⁻¹) atTop (𝓝 0) :=
      RCLike.tendsto_inv_ofReal_pow_atTop_zero two_ne_zero
    refine (((isLittleO_one_iff ℂ).2 hinv).mul_isBigO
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
  exact (isEquivalent_parabolicCylinderU_atTop a).eventually_ne_zero
    ((eventually_gt_atTop 0).mono fun x hx =>
      mul_ne_zero (cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 hx.ne'))) (exp_ne_zero _))

/-! ### The function `V` -/

/-- The derivative of `x^{2a} e^{x²/2}` for `x > 0`, with its leading term factored out. -/
private theorem hasDerivAt_cpow_mul_cexp_sq (a : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ (2 * a) * cexp (1 / 2 * (y : ℂ) ^ 2))
      ((1 + 2 * a * ((x : ℂ) ^ 2)⁻¹) * ((x : ℂ) ^ (2 * a + 1) * cexp (1 / 2 * (x : ℂ) ^ 2))) x := by
  have hx₀ : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  refine (hasDerivAt_ofReal_cpow_mul_cexp_mul_sq (2 * a) (1 / 2) hx.ne').congr_deriv ?_
  rw [cpow_sub _ _ hx₀, cpow_add _ _ hx₀, cpow_one]
  field_simp
  ring

/-- The derivative of `x^{2r} e^{x²/2}` for `x > 0`, with its leading term factored out. -/
private theorem hasDerivAt_rpow_mul_exp_sq (r : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => y ^ (2 * r) * Real.exp (1 / 2 * y ^ 2))
      ((1 + 2 * r * (x ^ 2)⁻¹) * (x ^ (2 * r + 1) * Real.exp (1 / 2 * x ^ 2))) x := by
  refine (Real.hasDerivAt_rpow_mul_exp_mul_sq (2 * r) (1 / 2) hx.ne').congr_deriv ?_
  rw [Real.rpow_sub_one hx.ne', Real.rpow_add_one hx.ne']
  field_simp
  ring

/-- The norm of `x^b e^{x²/2}` for `x > 0`. -/
private theorem norm_cpow_mul_cexp_sq (b : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) ^ b * cexp (1 / 2 * (x : ℂ) ^ 2)‖ = x ^ b.re * Real.exp (1 / 2 * x ^ 2) := by
  have h := norm_cpow_mul_cexp_neg_mul_sq_sub_mul ((-(1 / 2) : ℝ) : ℂ) b 0 hx
  rw [ofReal_re, zero_re] at h
  convert h using 4
  · push_cast
    ring
  · ring

/-- The derivative of `x^{2r} e^{x²/2}` is eventually at least half of `x^{2r+1} e^{x²/2}`. -/
private theorem eventually_half_mul_le_deriv_rpow_mul_exp_sq (r : ℝ) :
    ∀ᶠ x : ℝ in atTop, 1 / 2 * (x ^ (2 * r + 1) * Real.exp (1 / 2 * x ^ 2)) ≤
      (1 + 2 * r * (x ^ 2)⁻¹) * (x ^ (2 * r + 1) * Real.exp (1 / 2 * x ^ 2)) := by
  have h := ((tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop (α := ℝ) two_ne_zero)).const_mul (2 * r)).const_add 1
  rw [mul_zero, add_zero] at h
  filter_upwards [h.eventually_const_le one_half_lt_one, eventually_gt_atTop 0] with x hx hx₀
  exact mul_le_mul_of_nonneg_right hx (by positivity)

/-- `x^{2a+1} e^{x²/2}` is `O` of the derivative of `x^{2 Re a} e^{x²/2}`. -/
private theorem isBigO_cpow_mul_cexp_sq (a : ℂ) :
    (fun x : ℝ => (x : ℂ) ^ (2 * a + 1) * cexp (1 / 2 * (x : ℂ) ^ 2)) =O[atTop] fun x : ℝ =>
      (1 + 2 * a.re * (x ^ 2)⁻¹) * (x ^ (2 * a.re + 1) * Real.exp (1 / 2 * x ^ 2)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_half_mul_le_deriv_rpow_mul_exp_sq a.re, eventually_gt_atTop 0]
    with x hx hx₀
  have hre : (2 * a + 1).re = 2 * a.re + 1 := by simp
  rw [norm_cpow_mul_cexp_sq _ hx₀, hre]
  linarith [Real.le_norm_self
    ((1 + 2 * a.re * (x ^ 2)⁻¹) * (x ^ (2 * a.re + 1) * Real.exp (1 / 2 * x ^ 2)))]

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
      fun x : ℝ => (√(2 / π) : ℂ) * ((x : ℂ) ^ (2 * a) * cexp (1 / 2 * (x : ℂ) ^ 2)) := by
  set c : ℂ := (√(2 / π) : ℂ)
  have hc : c ≠ 0 := ofReal_sqrt_ne_zero (by positivity)
  -- the common leading term of the derivatives of the two sides
  set D : ℝ → ℂ := fun x => (x : ℂ) ^ (2 * a + 1) * cexp (1 / 2 * (x : ℂ) ^ 2)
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
    have hinv : Tendsto (fun x : ℝ => ((x : ℂ) ^ 2)⁻¹) atTop (𝓝 0) :=
      RCLike.tendsto_inv_ofReal_pow_atTop_zero two_ne_zero
    simpa using (hinv.const_mul (2 * a)).const_add 1
  have hlo := isLittleO_atTop_of_hasDerivAt
    (f := fun x : ℝ => parabolicCylinderV a x / parabolicCylinderU a x -
      c * ((x : ℂ) ^ (2 * a) * cexp (1 / 2 * (x : ℂ) ^ 2)))
    ((eventually_parabolicCylinderU_ne_zero_atTop a).mp ((eventually_gt_atTop 0).mono fun x hx h =>
      (hasDerivAt_parabolicCylinderV_div_parabolicCylinderU h).sub
        ((hasDerivAt_cpow_mul_cexp_sq a hx).const_mul c)))
    ((eventually_gt_atTop 0).mono fun x hx => hasDerivAt_rpow_mul_exp_sq a.re hx)
    ((eventually_half_mul_le_deriv_rpow_mul_exp_sq a.re).mp ((eventually_ge_atTop 0).mono
      fun x hx h => le_trans (by positivity) h))
    (Real.tendsto_rpow_mul_exp_mul_sq_atTop (2 * a.re) one_half_pos)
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
    have h₂ : cexp ((x : ℂ) ^ 2 / 4) = cexp (1 / 2 * (x : ℂ) ^ 2) * cexp (-(x : ℂ) ^ 2 / 4) := by
      rw [← exp_add]
      ring_nf
    rw [Pi.mul_apply, h₁, h₂]
    ring

end TauCeti
