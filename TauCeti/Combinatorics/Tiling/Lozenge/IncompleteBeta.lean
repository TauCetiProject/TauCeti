/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Kernel
public import TauCeti.Combinatorics.Tiling.Lozenge.KernelAngles
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Algebra.Ring.Parity
import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.PathIndependence
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Combinatorics.Tiling.Lozenge.Integrable

/-!
# The liquid lozenge kernel is the incomplete beta kernel

Let `ξ` lie in the upper half-plane and let the type weights `w = (w₁, w₂, w₃)` be proportional to
the sides `(|1 − ξ|, |ξ|, 1)` of the triangle `0, 1, ξ`. Such weights are liquid
(`TauCeti.isLiquidWeights_of_eq_mul_norm`). We prove that the infinite inverse Kasteleyn kernel
`G_w` (`TauCeti.lozengeKernel`) is the incomplete beta kernel `K_ξ` (`TauCeti.incompleteBetaKernel`)
up to a conjugation: for `u, v ∈ ℤ²`,
`w₁ G_w(u − v − e₂) = (−1)^{(u₁−v₁)+(u₂−v₂)} |ξ|^{v₁−u₁} |1−ξ|^{u₂−v₂} K_ξ(v; u)`
(`TauCeti.mul_lozengeKernel_eq_mul_incompleteBetaKernel`). The factor is `κ(u) / κ(v)` for
`κ(x, y) = (−1)^{x+y} |ξ|^{−x} |1−ξ|^y`, so for every finite family `v` of points of `ℤ²`
`det [w₁ G_w(v_i − v_j − e₂)] = det [K_ξ(v_i; v_j)]`
(`TauCeti.det_mul_lozengeKernel_eq_det_incompleteBetaKernel`).

The hypothesis covers all liquid weights and all slopes:

* for a slope `(s, t)` with `s, t > 0` and `s + t < 1`, the complex slope `ξ(s, t)`
  (`TauCeti.complexSlope`) belongs to the sine weights
  `(sin πs, sin πt, sin π(1 − s − t))`
  (`TauCeti.sin_mul_lozengeKernel_eq_mul_incompleteBetaKernel`);
* liquid weights `w` belong to `ξ(θ₁/π, θ₂/π)`, where `θ₁`, `θ₂` are the angles opposite `w₁`,
  `w₂` (`TauCeti.IsLiquidWeights.eq_mul_norm_complexSlope`), by the law of sines
  (`TauCeti.IsLiquidWeights.mul_sin_lozengeTriangleAngle`).

## Proof

Integrate `φ` first in `G_w(d)`. With `z = −(w₂/w₃) e^{iθ}` we have `w₃ + w₂ e^{iθ} = w₃ (1 − z)`,
and by the inner integrals `TauCeti.integral_lozengeKernel_integrand_of_neg` and
`TauCeti.integral_lozengeKernel_integrand_of_nonneg` the remaining integral is, up to the factor in
the statement, `(2πi)⁻¹ ∫ (1 − z)^k z^{m−1} dz` with `m = u₁ − v₁` and `k = v₂ − u₂`, along an arc
of the circle `|z| = |ξ|` joining `conj ξ` and `ξ`. For `k ≥ 0` this is the arc `θ₀ ≤ θ ≤ 2π − θ₀`,
which crosses the real axis at `|ξ| > 0`, from `conj ξ` to `ξ`; for `k < 0` it is the arc
`−θ₀ ≤ θ ≤ θ₀`, which crosses at `−|ξ| < 0`, from `ξ` to `conj ξ`. The incomplete beta kernel is the
integral along any such path (`TauCeti.incompleteBetaKernel_eq_inv_mul_intervalIntegral_of_le`,
`TauCeti.incompleteBetaKernel_eq_inv_mul_intervalIntegral_of_lt`).

## References

* A. Okounkov and N. Reshetikhin, *Correlation function of Schur process with application to local
  geometry of a random 3-dimensional Young diagram*, J. Amer. Math. Soc. (2003), equation (36).
* A. Aggarwal, *Universality for lozenge tiling local statistics*, Ann. of Math. (2023),
  Definition 1.3 and equation (1.2).
* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021).
-/

public section

noncomputable section

open Complex Set MeasureTheory
open scoped Real ComplexConjugate

namespace TauCeti

variable {w₁ w₂ w₃ : ℝ} {ξ : ℂ}

/-! ### Weights proportional to the sides of the triangle `0, 1, ξ` -/

/-- The law of cosines in the triangle `0, 1, ξ`. -/
private theorem sq_norm_one_sub (ξ : ℂ) : ‖1 - ξ‖ ^ 2 = 1 - 2 * ξ.re + ‖ξ‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im]
  ring

/-- For `ξ` in the upper half-plane, weights proportional to the sides `|1 − ξ|`, `|ξ|`, `1` of the
triangle `0, 1, ξ` are liquid. -/
theorem isLiquidWeights_of_eq_mul_norm (hξ : 0 < ξ.im) (h₃ : 0 < w₃) (h₁ : w₁ = w₃ * ‖1 - ξ‖)
    (h₂ : w₂ = w₃ * ‖ξ‖) : IsLiquidWeights w₁ w₂ w₃ := by
  have hre : |ξ.re| < ‖ξ‖ := abs_re_lt_norm.2 hξ.ne'
  have hre' : |1 - ξ.re| < ‖1 - ξ‖ := by
    simpa using abs_re_lt_norm (z := 1 - ξ).2 (by simpa using hξ.ne')
  have hsq := sq_norm_one_sub ξ
  obtain ⟨hl, hr⟩ := abs_lt.1 hre
  obtain ⟨hl', hr'⟩ := abs_lt.1 hre'
  have := norm_nonneg ξ
  have := norm_nonneg (1 - ξ)
  rw [isLiquidWeights_iff, h₁, h₂]
  refine ⟨?_, ?_, ?_⟩
  · have : ‖1 - ξ‖ < ‖ξ‖ + 1 := by nlinarith
    nlinarith
  · have : ‖ξ‖ < ‖1 - ξ‖ + 1 := by nlinarith
    nlinarith
  · have : 1 < ‖1 - ξ‖ + ‖ξ‖ := by linarith
    nlinarith

/-- For weights proportional to the sides of the triangle `0, 1, ξ`, the points of the circle
`|z| = |ξ|` at the zero angles: `−|ξ| e^{iθ₀} = conj ξ`. -/
private theorem circleMap_lozengeZeroAngleFst (hξ : 0 < ξ.im) (h₃ : 0 < w₃)
    (h₁ : w₁ = w₃ * ‖1 - ξ‖) (h₂ : w₂ = w₃ * ‖ξ‖) :
    circleMap 0 (-‖ξ‖) (lozengeZeroAngleFst w₁ w₂ w₃) = conj ξ := by
  have hw := isLiquidWeights_of_eq_mul_norm hξ h₃ h₁ h₂
  set θ₀ := lozengeZeroAngleFst w₁ w₂ w₃ with hθ₀
  have hξ₀ : 0 < ‖ξ‖ := norm_pos_iff.2 fun h => by simp [h] at hξ
  have hsq := sq_norm_one_sub ξ
  have hcos : ‖ξ‖ * Real.cos θ₀ = -ξ.re := by
    rw [hθ₀, hw.cos_lozengeZeroAngleFst, h₁, h₂]
    field_simp
    linear_combination hsq
  have hsin : ‖ξ‖ * Real.sin θ₀ = ξ.im := by
    have hpos := Real.sin_pos_of_pos_of_lt_pi hw.lozengeZeroAngleFst_mem_Ioo.1
      hw.lozengeZeroAngleFst_mem_Ioo.2
    refine (pow_left_inj₀ (by positivity) hξ.le two_ne_zero).1 ?_
    have hn : ‖ξ‖ ^ 2 = ξ.re ^ 2 + ξ.im ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]
      ring
    linear_combination ‖ξ‖ ^ 2 * Real.sin_sq_add_cos_sq θ₀ -
      (‖ξ‖ * Real.cos θ₀ - ξ.re) * hcos + hn
  apply Complex.ext
  · simp only [circleMap_zero, mul_re, ofReal_re, ofReal_im, exp_ofReal_mul_I_re, zero_mul,
      sub_zero, conj_re]
    linarith
  · simp only [circleMap_zero, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_im, zero_mul,
      add_zero, conj_im]
    linarith

/-- A point of the circle `|z| = R` lies on the real axis only at `sin θ = 0`. -/
private theorem sin_eq_zero_of_circleMap_im_eq_zero {R θ : ℝ} (hR : R ≠ 0)
    (h : (circleMap 0 R θ).im = 0) : Real.sin θ = 0 := by
  rw [circleMap_zero, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_im, zero_mul,
    add_zero] at h
  exact (mul_eq_zero.1 h).resolve_left hR

/-! ### The comparison -/

/-- The sign `(−1)^{m−k}` splits as `(−1)^m (−1)^k`. -/
private theorem neg_one_zpow_add_neg (m k : ℤ) :
    (-1 : ℂ) ^ (m + -k) = (-1) ^ m * (-1) ^ k := by
  rw [← zpow_add₀ (by norm_num)]
  exact neg_one_zpow_eq_of_even_sub ⟨-k, by ring⟩

/-- The conjugating factor `(−1)^{(u₁−v₁)+(u₂−v₂)} a^{v₁−u₁} b^{u₂−v₂}` is `κ(u) κ(v)⁻¹` for
`κ(x, y) = (−1)^{x+y} a^{−x} b^y`. -/
private theorem conjugating_factor_eq {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (u v : ℤ × ℤ) :
    (-1) ^ ((u.1 - v.1) + (u.2 - v.2)) * a ^ (v.1 - u.1) * b ^ (u.2 - v.2) =
      ((-1) ^ (u.1 + u.2) * a ^ (-u.1) * b ^ u.2) *
        ((-1) ^ (v.1 + v.2) * a ^ (-v.1) * b ^ v.2)⁻¹ := by
  have hn : (-1 : ℂ) ≠ 0 := by norm_num
  rw [show u.1 - v.1 + (u.2 - v.2) = (u.1 + u.2) - (v.1 + v.2) by ring,
    show v.1 - u.1 = -u.1 - -v.1 by ring, zpow_sub₀ hn, zpow_sub₀ ha, zpow_sub₀ hb]
  field_simp

/-- Pointwise form of the comparison. On the circle `z = −|ξ| e^{iθ}` the integrand left after the
`φ`-integration is a multiple of `(1 − z)^k z^{m−1} dz`. -/
private theorem integrand_eq (h₀ : ξ ≠ 0) (h₃ : 0 < w₃)
    (h₁ : w₁ = w₃ * ‖1 - ξ‖) (h₂ : w₂ = w₃ * ‖ξ‖) (m k : ℤ) (θ : ℝ) :
    exp (m * θ * I) * ((w₃ + w₂ * exp (θ * I)) ^ k * (w₁ : ℂ) ^ (-k)) =
      ((-1) ^ m * (‖ξ‖ : ℂ) ^ (-m) * (‖1 - ξ‖ : ℂ) ^ (-k) * I⁻¹) *
        (deriv (circleMap 0 (-‖ξ‖)) θ •
          ((1 - circleMap 0 (-‖ξ‖) θ) ^ k * circleMap 0 (-‖ξ‖) θ ^ (m - 1))) := by
  have hr : (‖ξ‖ : ℂ) ≠ 0 := by simpa using h₀
  have h3 : (w₃ : ℂ) ≠ 0 := ofReal_ne_zero.2 h₃.ne'
  have hn : (-1 : ℂ) ≠ 0 := by norm_num
  set E := exp (θ * I) with hE
  have hE₀ : E ≠ 0 := exp_ne_zero _
  have hz : circleMap 0 (-‖ξ‖) θ = -1 * ‖ξ‖ * E := by
    rw [circleMap_zero, ofReal_neg, neg_one_mul]
  have hEm : exp (m * θ * I) = E ^ m := by rw [hE, ← exp_intCast_mul]; ring_nf
  have ha : (w₃ : ℂ) + w₂ * E = w₃ * (1 - circleMap 0 (-‖ξ‖) θ) := by
    rw [hz, h₂]; push_cast; ring
  have hz₀ : circleMap 0 (-‖ξ‖) θ ≠ 0 := by
    rw [hz]; exact mul_ne_zero (mul_ne_zero hn hr) hE₀
  have hzm : circleMap 0 (-‖ξ‖) θ * circleMap 0 (-‖ξ‖) θ ^ (m - 1) =
      (-1) ^ m * (‖ξ‖ : ℂ) ^ m * E ^ m := by
    rw [mul_comm, ← zpow_add_one₀ hz₀, sub_add_cancel, hz, mul_zpow, mul_zpow]
  have hsign : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := neg_one_zpow_mul_neg_one_zpow m
  rw [deriv_circleMap, hEm, ha, mul_zpow, h₁, ofReal_mul, mul_zpow, smul_eq_mul]
  generalize circleMap 0 (-‖ξ‖) θ = z at *
  have h3k : (w₃ : ℂ) ^ k * (w₃ : ℂ) ^ (-k) = 1 := by rw [← zpow_add₀ h3, add_neg_cancel, zpow_zero]
  have hrm : (‖ξ‖ : ℂ) ^ (-m) * (‖ξ‖ : ℂ) ^ m = 1 := by
    rw [← zpow_add₀ hr, neg_add_cancel, zpow_zero]
  calc E ^ m * ((w₃ : ℂ) ^ k * (1 - z) ^ k * ((w₃ : ℂ) ^ (-k) * (‖1 - ξ‖ : ℂ) ^ (-k)))
      = ((w₃ : ℂ) ^ k * (w₃ : ℂ) ^ (-k)) * (E ^ m * (1 - z) ^ k * (‖1 - ξ‖ : ℂ) ^ (-k)) := by ring
    _ = ((-1) ^ m * (-1) ^ m) * ((‖ξ‖ : ℂ) ^ (-m) * (‖ξ‖ : ℂ) ^ m) * (I⁻¹ * I) *
          (E ^ m * (1 - z) ^ k * (‖1 - ξ‖ : ℂ) ^ (-k)) := by
        rw [h3k, hsign, hrm, inv_mul_cancel₀ I_ne_zero, mul_one, mul_one]
    _ = ((-1) ^ m * (‖ξ‖ : ℂ) ^ (-m) * (‖1 - ξ‖ : ℂ) ^ (-k) * I⁻¹) * I * (1 - z) ^ k *
          ((-1) ^ m * (‖ξ‖ : ℂ) ^ m * E ^ m) := by ring
    _ = _ := by rw [← hzm]; ring

/-- The integrand left by the inner integral at `d = (m, −k−1)` with `d₂ < 0`, in terms of
`a^k w₁^{−k}` for `a = w₃ + w₂ e^{iθ}`. -/
private theorem integrand_of_neg (hw₁ : (w₁ : ℂ) ≠ 0) {d : ℤ × ℤ} {m k : ℤ} (hd₁ : d.1 = m)
    (hd₂ : d.2 = -k - 1) (θ : ℝ) :
    exp (d.1 * θ * I) * (2 * π * (-(w₃ + w₂ * exp (θ * I))) ^ (-d.2 - 1) * (w₁ : ℂ) ^ d.2) =
      2 * π * (-1) ^ k * (w₁ : ℂ)⁻¹ *
        (exp (m * θ * I) * ((w₃ + w₂ * exp (θ * I)) ^ k * (w₁ : ℂ) ^ (-k))) := by
  rw [hd₁, hd₂, show -(-k - 1) - 1 = k by ring, zpow_sub_one₀ hw₁, neg_eq_neg_one_mul, mul_zpow]
  ring

/-- The integrand left by the inner integral at `d = (m, −k−1)` with `d₂ ≥ 0`, in terms of
`a^k w₁^{−k}` for `a = w₃ + w₂ e^{iθ}`. -/
private theorem integrand_of_nonneg (hw₁ : (w₁ : ℂ) ≠ 0) {d : ℤ × ℤ} {m k : ℤ} (hd₁ : d.1 = m)
    (hd₂ : d.2 = -k - 1) (θ : ℝ) :
    exp (d.1 * θ * I) * (2 * π * (-(w₁ : ℂ)) ^ d.2 * (w₃ + w₂ * exp (θ * I)) ^ (-d.2 - 1)) =
      -(2 * π * (-1) ^ k * (w₁ : ℂ)⁻¹) *
        (exp (m * θ * I) * ((w₃ + w₂ * exp (θ * I)) ^ k * (w₁ : ℂ) ^ (-k))) := by
  have h : (-1 : ℂ) ^ (-k) = (-1) ^ k := neg_one_zpow_eq_of_even_sub ⟨-k, by ring⟩
  rw [hd₁, hd₂, show -(-k - 1) - 1 = k by ring, zpow_sub_one₀ (neg_ne_zero.2 hw₁),
    neg_eq_neg_one_mul (w₁ : ℂ), mul_zpow, h, mul_inv, inv_neg_one]
  ring

/-- The inner integral of the kernel is a `2π`-periodic function of `θ`. -/
private theorem periodic_integral_lozengeKernel_integrand (w₁ w₂ w₃ : ℝ) (d : ℤ × ℤ) :
    Function.Periodic (fun θ : ℝ => ∫ φ in Ioc 0 (2 * π),
      exp ((d.1 * θ + d.2 * φ : ℝ) * I) / lozengeCharFun w₁ w₂ w₃ θ φ) (2 * π) := fun θ => by
  refine integral_congr_ae (.of_forall fun φ => ?_)
  have e : exp ((d.1 * (θ + 2 * π) + d.2 * φ : ℝ) * I) = exp ((d.1 * θ + d.2 * φ : ℝ) * I) := by
    refine Eq.trans (congrArg exp ?_) (exp_periodic.int_mul d.1 _)
    push_cast; ring
  have e' : exp ((θ + 2 * π : ℝ) * I) = exp (θ * I) := by
    refine Eq.trans (congrArg exp ?_) (exp_periodic _)
    push_cast; ring
  beta_reduce
  rw [lozengeCharFun_def, lozengeCharFun_def, e, e']

/-- The comparison for `k = v₂ − u₂ ≥ 0`: the arc crosses the real axis at `|ξ|`. -/
private theorem mul_lozengeKernel_of_le (hξ : 0 < ξ.im) (h₃ : 0 < w₃) (h₁ : w₁ = w₃ * ‖1 - ξ‖)
    (h₂ : w₂ = w₃ * ‖ξ‖) {u v : ℤ × ℤ} (huv : u.2 ≤ v.2) :
    (w₁ : ℂ) * lozengeKernel w₁ w₂ w₃ (u - v - (0, 1)) =
      (-1) ^ ((u.1 - v.1) + (u.2 - v.2)) * (‖ξ‖ : ℂ) ^ (v.1 - u.1) *
        (‖1 - ξ‖ : ℂ) ^ (u.2 - v.2) * incompleteBetaKernel ξ v u := by
  have hw := isLiquidWeights_of_eq_mul_norm hξ h₃ h₁ h₂
  have h₀ : ξ ≠ 0 := fun h => by simp [h] at hξ
  have h₀' : 1 - ξ ≠ 0 := fun h => by simpa [hξ.ne'] using congrArg im h
  have hw₁ : (w₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.pos_fst.ne'
  have hθ₀ := hw.lozengeZeroAngleFst_mem_Ioo
  have hγ₀ := circleMap_lozengeZeroAngleFst hξ h₃ h₁ h₂
  have hd : (u - v - (0, 1)).2 < 0 := by simp only [Prod.snd_sub]; lia
  rw [incompleteBetaKernel_eq_inv_mul_intervalIntegral_of_le huv
      (.of_contDiffOn (contDiff_circleMap 0 (-‖ξ‖)).contDiffOn) hγ₀
      (b := 2 * π - lozengeZeroAngleFst w₁ w₂ w₃) ?_ ?_,
    lozengeKernel_eq_integral_integral hw.integrableOn_inv_lozengeCharFun,
    setIntegral_Ioc_eq_intervalIntegral_arc (lozengeZeroAngleFst_mem_Icc w₁ w₂ w₃)
      fun θ hθ => integral_lozengeKernel_integrand_of_neg hw.pos_fst hw.pos_snd h₃ hd hθ]
  · simp_rw [integrand_of_neg hw₁ (d := u - v - (0, 1)) (m := u.1 - v.1) (k := v.2 - u.2) (by simp)
      (by simp only [Prod.snd_sub]; ring), integrand_eq h₀ h₃ h₁ h₂]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, real_smul]
    set X := ∫ θ in lozengeZeroAngleFst w₁ w₂ w₃..2 * π - lozengeZeroAngleFst w₁ w₂ w₃,
      deriv (circleMap 0 (-‖ξ‖)) θ • ((1 - circleMap 0 (-‖ξ‖) θ) ^ (v.2 - u.2) *
        circleMap 0 (-‖ξ‖) θ ^ (u.1 - v.1 - 1))
    rw [show u.2 - v.2 = -(v.2 - u.2) by ring, neg_one_zpow_add_neg, neg_sub u.1 v.1,
      ofReal_inv]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hI := I_ne_zero
    push_cast
    field_simp
    ring
  · rw [sub_eq_neg_add, (periodic_circleMap 0 _) _, ← conj_circleMap_zero, hγ₀, conj_conj]
  · intro θ hθ him
    rw [uIcc_of_le (by linarith [hθ₀.2])] at hθ
    have hsin := sin_eq_zero_of_circleMap_im_eq_zero (neg_ne_zero.2 (norm_ne_zero_iff.2 h₀)) him
    have hθπ : θ = π := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact (Real.sin_pos_of_pos_of_lt_pi (hθ₀.1.trans_le hθ.1) h).ne' hsin
      · have := Real.sin_pos_of_pos_of_lt_pi (x := θ - π) (by linarith)
          (by linarith [hθ.2, hθ₀.1])
        rw [Real.sin_sub_pi, hsin, neg_zero] at this
        exact this.false
    simpa [hθπ, circleMap_zero, exp_pi_mul_I] using h₀

/-- The comparison for `k = v₂ − u₂ < 0`: the arc crosses the real axis at `−|ξ|`. -/
private theorem mul_lozengeKernel_of_lt (hξ : 0 < ξ.im) (h₃ : 0 < w₃) (h₁ : w₁ = w₃ * ‖1 - ξ‖)
    (h₂ : w₂ = w₃ * ‖ξ‖) {u v : ℤ × ℤ} (huv : v.2 < u.2) :
    (w₁ : ℂ) * lozengeKernel w₁ w₂ w₃ (u - v - (0, 1)) =
      (-1) ^ ((u.1 - v.1) + (u.2 - v.2)) * (‖ξ‖ : ℂ) ^ (v.1 - u.1) *
        (‖1 - ξ‖ : ℂ) ^ (u.2 - v.2) * incompleteBetaKernel ξ v u := by
  have hw := isLiquidWeights_of_eq_mul_norm hξ h₃ h₁ h₂
  have h₀ : ξ ≠ 0 := fun h => by simp [h] at hξ
  have h₀' : 1 - ξ ≠ 0 := fun h => by simpa [hξ.ne'] using congrArg im h
  have hw₁ : (w₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.pos_fst.ne'
  have hθ₀ := hw.lozengeZeroAngleFst_mem_Ioo
  have hγ₀ := circleMap_lozengeZeroAngleFst hξ h₃ h₁ h₂
  have hd : 0 ≤ (u - v - (0, 1)).2 := by simp only [Prod.snd_sub]; lia
  rw [incompleteBetaKernel_eq_inv_mul_intervalIntegral_of_lt huv
      (.of_contDiffOn (contDiff_circleMap 0 (-‖ξ‖)).contDiffOn) hγ₀
      (b := -lozengeZeroAngleFst w₁ w₂ w₃) ?_ ?_,
    lozengeKernel_eq_integral_integral hw.integrableOn_inv_lozengeCharFun,
    setIntegral_Ioc_eq_intervalIntegral_symm_arc (lozengeZeroAngleFst_mem_Icc w₁ w₂ w₃)
      (periodic_integral_lozengeKernel_integrand w₁ w₂ w₃ _)
      fun θ hθ => integral_lozengeKernel_integrand_of_nonneg hw.pos_fst hw.pos_snd h₃ hd hθ,
    intervalIntegral.integral_symm (-lozengeZeroAngleFst w₁ w₂ w₃)]
  · simp_rw [integrand_of_nonneg hw₁ (d := u - v - (0, 1)) (m := u.1 - v.1) (k := v.2 - u.2)
      (by simp) (by simp only [Prod.snd_sub]; ring), integrand_eq h₀ h₃ h₁ h₂]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, real_smul]
    set X := ∫ θ in -lozengeZeroAngleFst w₁ w₂ w₃..lozengeZeroAngleFst w₁ w₂ w₃,
      deriv (circleMap 0 (-‖ξ‖)) θ • ((1 - circleMap 0 (-‖ξ‖) θ) ^ (v.2 - u.2) *
        circleMap 0 (-‖ξ‖) θ ^ (u.1 - v.1 - 1))
    rw [show u.2 - v.2 = -(v.2 - u.2) by ring, neg_one_zpow_add_neg, neg_sub u.1 v.1,
      ofReal_inv]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hI := I_ne_zero
    push_cast
    field_simp
    ring
  · rw [← conj_circleMap_zero, hγ₀, conj_conj]
  · intro θ hθ him
    rw [uIcc_of_ge (by linarith [hθ₀.1])] at hθ
    have hsin := sin_eq_zero_of_circleMap_im_eq_zero (neg_ne_zero.2 (norm_ne_zero_iff.2 h₀)) him
    have hθz : θ = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hθ.1, hθ₀.2])
      (by linarith [hθ.2, hθ₀.2])).1 hsin
    simpa [hθz, circleMap_zero] using h₀

/-- **The liquid lozenge kernel is the incomplete beta kernel up to conjugation.** Let `ξ` lie in
the upper half-plane and let `w` be proportional to the sides `(|1 − ξ|, |ξ|, 1)` of the triangle
`0, 1, ξ`. For `u, v ∈ ℤ²`,
`w₁ G_w(u − v − e₂) = (−1)^{(u₁−v₁)+(u₂−v₂)} |ξ|^{v₁−u₁} |1−ξ|^{u₂−v₂} K_ξ(v; u)`. -/
theorem mul_lozengeKernel_eq_mul_incompleteBetaKernel (hξ : 0 < ξ.im) (h₃ : 0 < w₃)
    (h₁ : w₁ = w₃ * ‖1 - ξ‖) (h₂ : w₂ = w₃ * ‖ξ‖) (u v : ℤ × ℤ) :
    (w₁ : ℂ) * lozengeKernel w₁ w₂ w₃ (u - v - (0, 1)) =
      (-1) ^ ((u.1 - v.1) + (u.2 - v.2)) * (‖ξ‖ : ℂ) ^ (v.1 - u.1) *
        (‖1 - ξ‖ : ℂ) ^ (u.2 - v.2) * incompleteBetaKernel ξ v u :=
  (le_or_gt u.2 v.2).elim (mul_lozengeKernel_of_le hξ h₃ h₁ h₂)
    (mul_lozengeKernel_of_lt hξ h₃ h₁ h₂)

/-- **The determinants of the two kernels agree.** Let `ξ` lie in the upper half-plane and let `w`
be proportional to the sides `(|1 − ξ|, |ξ|, 1)` of the triangle `0, 1, ξ`. For every finite family
`v` of points of `ℤ²`, `det [w₁ G_w(v_i − v_j − e₂)] = det [K_ξ(v_i; v_j)]`: the first matrix is the
conjugate of the transpose of the second by the diagonal matrix of
`κ(x, y) = (−1)^{x+y} |ξ|^{−x} |1−ξ|^y`. -/
theorem det_mul_lozengeKernel_eq_det_incompleteBetaKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hξ : 0 < ξ.im) (h₃ : 0 < w₃) (h₁ : w₁ = w₃ * ‖1 - ξ‖) (h₂ : w₂ = w₃ * ‖ξ‖)
    (v : ι → ℤ × ℤ) :
    (Matrix.of fun i j => (w₁ : ℂ) * lozengeKernel w₁ w₂ w₃ (v i - v j - (0, 1))).det =
      (Matrix.of fun i j => incompleteBetaKernel ξ (v i) (v j)).det := by
  have h₀ : (‖ξ‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun h => by simp [h] at hξ)
  have h₀' : (‖1 - ξ‖ : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun h => by simpa [hξ.ne'] using congrArg im h)
  let κ (i : ι) : ℂ :=
    (-1) ^ ((v i).1 + (v i).2) * (‖ξ‖ : ℂ) ^ (-(v i).1) * (‖1 - ξ‖ : ℂ) ^ (v i).2
  have hκ₀ (i : ι) : κ i ≠ 0 :=
    mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ h₀))
      (zpow_ne_zero _ h₀')
  have hentry : (Matrix.of fun i j =>
      (w₁ : ℂ) * lozengeKernel w₁ w₂ w₃ (v i - v j - (0, 1))) =
      Matrix.diagonal κ * (Matrix.of fun i j => incompleteBetaKernel ξ (v i) (v j)).transpose *
        Matrix.diagonal fun i => (κ i)⁻¹ := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.of_apply, mul_lozengeKernel_eq_mul_incompleteBetaKernel hξ h₃ h₁ h₂,
      conjugating_factor_eq h₀ h₀', mul_right_comm]
  rw [hentry, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Matrix.det_diagonal, Finset.prod_inv_distrib, mul_right_comm,
    mul_inv_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => hκ₀ i), one_mul]

/-- The form in which the correlations of the determinantal measure of `w` are stated, with the
edge weights in front: `w₁^m det [G_w(v_i − v_j − e₂)] = det [K_ξ(v_i; v_j)]` for a family of `m`
points. -/
theorem pow_card_mul_det_lozengeKernel_eq_det_incompleteBetaKernel {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hξ : 0 < ξ.im) (h₃ : 0 < w₃) (h₁ : w₁ = w₃ * ‖1 - ξ‖) (h₂ : w₂ = w₃ * ‖ξ‖)
    (v : ι → ℤ × ℤ) :
    (w₁ : ℂ) ^ Fintype.card ι *
        (Matrix.of fun i j => lozengeKernel w₁ w₂ w₃ (v i - v j - (0, 1))).det =
      (Matrix.of fun i j => incompleteBetaKernel ξ (v i) (v j)).det := by
  rw [← det_mul_lozengeKernel_eq_det_incompleteBetaKernel hξ h₃ h₁ h₂, ← Matrix.det_smul]
  exact congrArg Matrix.det (Matrix.ext fun i j => by simp)

/-! ### Sine weights and general liquid weights -/

/-- On the open triangle of slopes, the sine weights `(sin πs, sin πt, sin π(1 − s − t))` are
proportional to the sides `(|1 − ξ|, |ξ|, 1)` of the triangle `0, 1, ξ` for `ξ = ξ(s, t)`. -/
theorem sin_eq_mul_norm_complexSlope {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t < 1) :
    0 < Real.sin (π * (1 - s - t)) ∧
      Real.sin (π * s) = Real.sin (π * (1 - s - t)) * ‖1 - complexSlope s t‖ ∧
      Real.sin (π * t) = Real.sin (π * (1 - s - t)) * ‖complexSlope s t‖ := by
  have h : 0 < Real.sin (π * (1 - s - t)) := sin_pi_mul_pos_of_pos_of_lt_one (by linarith)
    (by linarith)
  rw [norm_one_sub_complexSlope hs ht hst, norm_complexSlope hs ht hst,
    mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne']
  exact ⟨h, rfl, rfl⟩

/-- On the open triangle of slopes, the sine weights are liquid. -/
theorem isLiquidWeights_sin {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t < 1) :
    IsLiquidWeights (Real.sin (π * s)) (Real.sin (π * t)) (Real.sin (π * (1 - s - t))) :=
  have h := sin_eq_mul_norm_complexSlope hs ht hst
  isLiquidWeights_of_eq_mul_norm (im_complexSlope_pos hs ht hst) h.1 h.2.1 h.2.2

/-- The comparison at a slope `(s, t)` of the open triangle, for the sine weights `w` and the
complex slope `ξ = ξ(s, t)`:
`w₁ G_w(u − v − e₂) = (−1)^{(u₁−v₁)+(u₂−v₂)} |ξ|^{v₁−u₁} |1−ξ|^{u₂−v₂} K_ξ(v; u)`. -/
theorem sin_mul_lozengeKernel_eq_mul_incompleteBetaKernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : s + t < 1) (u v : ℤ × ℤ) :
    (Real.sin (π * s) : ℂ) * lozengeKernel (Real.sin (π * s)) (Real.sin (π * t))
        (Real.sin (π * (1 - s - t))) (u - v - (0, 1)) =
      (-1) ^ ((u.1 - v.1) + (u.2 - v.2)) * (‖complexSlope s t‖ : ℂ) ^ (v.1 - u.1) *
        (‖1 - complexSlope s t‖ : ℂ) ^ (u.2 - v.2) *
          incompleteBetaKernel (complexSlope s t) v u :=
  have h := sin_eq_mul_norm_complexSlope hs ht hst
  mul_lozengeKernel_eq_mul_incompleteBetaKernel (im_complexSlope_pos hs ht hst) h.1 h.2.1 h.2.2 u v

/-- **Every liquid weight comes from a point of the upper half-plane**: if `θ₁`, `θ₂` are the angles
opposite `w₁`, `w₂` in the triangle with sides `w₁, w₂, w₃`, then `ξ = ξ(θ₁/π, θ₂/π)` lies in the
upper half-plane and `w` is proportional to the sides `(|1 − ξ|, |ξ|, 1)` of the triangle
`0, 1, ξ`. -/
theorem IsLiquidWeights.eq_mul_norm_complexSlope (hw : IsLiquidWeights w₁ w₂ w₃) :
    let ξ := complexSlope (lozengeTriangleAngle w₁ w₂ w₃ / π) (lozengeTriangleAngle w₂ w₁ w₃ / π)
    0 < ξ.im ∧ w₁ = w₃ * ‖1 - ξ‖ ∧ w₂ = w₃ * ‖ξ‖ := by
  obtain ⟨ha, hb, hc⟩ := isLiquidWeights_iff.1 hw
  have p₁ := hw.pos_fst
  have p₂ := hw.pos_snd
  have p₃ := hw.pos_thd
  have m₁ := lozengeTriangleAngle_mem_Ioo p₂ p₃ ha hb hc
  have m₂ := lozengeTriangleAngle_mem_Ioo p₁ p₃ hb ha (by linarith)
  have m₃ := lozengeTriangleAngle_mem_Ioo p₁ p₂ hc (by linarith) (by linarith)
  have hsum := lozengeTriangleAngle_add_add_eq_pi p₁ p₂ p₃
  have h₁₃ := (isLiquidWeights_iff.2 ⟨by linarith, hc, hb⟩ :
    IsLiquidWeights w₁ w₃ w₂).mul_sin_lozengeTriangleAngle
  have h₂₃ := (isLiquidWeights_iff.2 ⟨by linarith, by linarith, ha⟩ :
    IsLiquidWeights w₂ w₃ w₁).mul_sin_lozengeTriangleAngle
  rw [lozengeTriangleAngle_comm w₁ w₂ w₃] at h₁₃
  rw [lozengeTriangleAngle_comm w₂ w₁ w₃, lozengeTriangleAngle_comm w₃ w₁ w₂] at h₂₃
  set θ₁ := lozengeTriangleAngle w₁ w₂ w₃
  set θ₂ := lozengeTriangleAngle w₂ w₁ w₃
  set θ₃ := lozengeTriangleAngle w₃ w₁ w₂
  have hs : 0 < θ₁ / π := div_pos m₁.1 Real.pi_pos
  have ht : 0 < θ₂ / π := div_pos m₂.1 Real.pi_pos
  have hst : θ₁ / π + θ₂ / π < 1 := by
    rw [← add_div, div_lt_one Real.pi_pos]
    linarith [m₃.1]
  have e₁ : π * (θ₁ / π) = θ₁ := mul_div_cancel₀ _ Real.pi_ne_zero
  have e₂ : π * (θ₂ / π) = θ₂ := mul_div_cancel₀ _ Real.pi_ne_zero
  have e₃ : π * (1 - θ₁ / π - θ₂ / π) = θ₃ := by
    rw [mul_sub, mul_sub, e₁, e₂]
    linarith
  have hsin : Real.sin θ₃ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi m₃.1 m₃.2).ne'
  refine ⟨im_complexSlope_pos hs ht hst, ?_, ?_⟩
  · rw [norm_one_sub_complexSlope hs ht hst, e₁, e₃, ← mul_div_assoc, eq_div_iff hsin, h₁₃]
  · rw [norm_complexSlope hs ht hst, e₂, e₃, ← mul_div_assoc, eq_div_iff hsin, h₂₃]

end TauCeti
