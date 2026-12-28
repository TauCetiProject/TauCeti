/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.MeasureTheory.Integral.Circle.Integral

/-!
# Exponential bounds in a sector from the squared resolvent

Let `A` be an operator whose spectrum lies in the open sector `|arg w| < θ` and whose squared
resolvent satisfies `‖(w - A)⁻² x‖ ≤ D / ‖w‖ ^ 2` outside that sector. Then
`‖exp (-z A) x‖ ≤ (e + 1 / π) D` in the complementary sector `|arg z| ≤ π / 2 - θ`. This is the
passage from sectoriality to a bounded analytic semigroup, with an explicit constant.

The vector `x` enters as a finite sum `∑ k, v k` of eigenvectors of `A` with eigenvalues `a k`, so
that `(w - A)⁻² x = ∑ k, (w - a k)⁻² • v k` and `exp (-z A) x = ∑ k, exp (-z a k) • v k`
(`norm_sum_exp_neg_mul_smul_le`). No operator has to be named, and the space need not be complete.

Cauchy's formula for the derivative represents `-z exp (-z a)` by the integral of
`exp (-z w) (w - a)⁻²` over a large circle. The part of the circle outside the sector is deformed
into the two rays `arg w = ± θ` from radius `1 / ‖z‖` outwards and the arc of radius `1 / ‖z‖`
between them. In logarithmic coordinates this is the Cauchy–Goursat theorem for a rectangle. The
arc contributes `e`, the two rays contribute `1 / π`, and the rest of the circle contributes
nothing in the limit.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.28, pp. 128–129.
* G. Pisier, *Holomorphic semigroups and the geometry of Banach spaces*, Ann. of Math. (2) 115
  (1982), 375–392.
-/

public section

open Complex Filter Set
open scoped Real Topology

namespace TauCeti.Semigroups

/-- In logarithmic coordinates the strip `θ ≤ y ≤ 2 π - θ` lies outside the open sector of
half-angle `θ`. -/
private theorem le_abs_arg_exp {θ y : ℝ} (hθ : 0 < θ) (hy : y ∈ Icc θ (2 * π - θ)) (x : ℝ) :
    θ ≤ |(exp (x + y * I)).arg| := by
  rw [exp_add, ← ofReal_exp]
  rcases le_or_gt y π with h | h
  · rw [abs_arg_ofReal_mul_exp_mul_I (Real.exp_pos x) (abs_le.2 ⟨by linarith [hy.1], h⟩)]
    exact hy.1.trans (le_abs_self y)
  · have hper : exp (y * I) = exp ((y - 2 * π : ℝ) * I) := by
      rw [← exp_mul_I_periodic.sub_eq]
      push_cast
      rfl
    rw [hper, abs_arg_ofReal_mul_exp_mul_I (Real.exp_pos x)
      (abs_le.2 ⟨by linarith, by linarith [hy.2]⟩)]
    exact (by linarith [hy.2] : θ ≤ -(y - 2 * π)).trans (neg_le_abs _)

/-- If `|arg z| ≤ π / 2 - θ`, then `z w` lies in the closed right half-plane for `w` in the closed
sector of half-angle `θ`. -/
private theorem re_mul_exp_nonneg {θ y : ℝ} {z : ℂ} (hz : |z.arg| ≤ π / 2 - θ) (hy : |y| ≤ θ)
    (x : ℝ) : 0 ≤ (z * exp (x + y * I)).re := by
  have hsum := abs_le.1 ((abs_add_le z.arg y).trans (add_le_add hz hy))
  rw [exp_add, ← ofReal_exp, mul_left_comm, re_ofReal_mul, re_mul_exp_ofReal_mul_I_eq_norm_mul_cos]
  exact mul_nonneg (Real.exp_pos x).le (mul_nonneg (norm_nonneg z)
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hsum.1], by linarith [hsum.2]⟩))

section Scalar

variable {κ : Type*} [Fintype κ] {a c : κ → ℂ} {θ D : ℝ} {z : ℂ}

/-- The integrand `exp (-z w) ∑ k, (w - a k)⁻² c k` of the contour integral, in the logarithmic
coordinate `w = exp ζ` and including the factor `dw / dζ = w`. -/
private noncomputable def logIntegrand (a c : κ → ℂ) (z ζ : ℂ) : ℂ :=
  exp ζ * (exp (-(z * exp ζ)) * ∑ k, ((exp ζ - a k) ^ 2)⁻¹ * c k)

/-- The integrand is holomorphic away from the eigenvalues. -/
private theorem differentiableAt_logIntegrand {ζ : ℂ} (h : ∀ k, exp ζ ≠ a k) :
    DifferentiableAt ℂ (logIntegrand a c z) ζ := by
  unfold logIntegrand
  have hk (k : κ) : (exp ζ - a k) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 (h k))
  fun_prop (disch := exact hk _)

/-- Cauchy's formula on a circle enclosing all eigenvalues, in the logarithmic coordinate. -/
private theorem integral_logIntegrand {R : ℝ} (hR : ∀ k, ‖a k‖ < R) (hR₀ : 0 < R) (θ : ℝ) :
    I * ∫ y in -θ..2 * π - θ, logIntegrand a c z (Real.log R + y * I) =
      2 * π * I * (-z * ∑ k, exp (-(z * a k)) * c k) := by
  have hk (k : κ) : (∮ w in C(0, R), ((w - a k) ^ 2)⁻¹ * exp (-(z * w))) =
      2 * π * I * (-z * exp (-(z * a k))) := by
    have hd : HasDerivAt (fun w : ℂ ↦ exp (-(z * w))) (-z * exp (-(z * a k))) (a k) := by
      simpa [mul_comm] using ((hasDerivAt_id (a k)).const_mul z).neg.cexp
    have h := two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable isOpen_univ
      (subset_univ (Metric.closedBall 0 R))
      (f := fun w : ℂ ↦ exp (-(z * w))) (by fun_prop) (mem_ball_zero_iff.2 (hR k))
    rw [hd.deriv, inv_smul_eq_iff₀ two_pi_I_ne_zero] at h
    simpa only [smul_eq_mul] using h
  have hint (k : κ) : CircleIntegrable
      (fun w ↦ ((w - a k) ^ 2)⁻¹ * exp (-(z * w)) * c k) 0 R := by
    refine ContinuousOn.circleIntegrable hR₀.le ?_
    refine (ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun w hw ↦ ?_)
      (by fun_prop)).mul continuousOn_const
    refine pow_ne_zero 2 (sub_ne_zero.2 ?_)
    rintro rfl
    exact (hR k).ne (mem_sphere_zero_iff_norm.1 hw)
  calc I * ∫ y in -θ..2 * π - θ, logIntegrand a c z (Real.log R + y * I)
      = ∮ w in C(0, R), ∑ k, ((w - a k) ^ 2)⁻¹ * exp (-(z * w)) * c k := by
        rw [← neg_add_eq_sub, TauCeti.circleIntegral_eq_intervalIntegral_add_two_pi _ 0 R (-θ),
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        have hw : circleMap 0 R y = exp (Real.log R + y * I) := by
          rw [circleMap_zero, exp_add, ← ofReal_exp, Real.exp_log hR₀]
        simp only [logIntegrand, deriv_circleMap, ← hw, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k, 2 * π * I * (-z * exp (-(z * a k))) * c k := by
        rw [circleIntegral.integral_fun_sum fun k _ ↦ hint k]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hk k, mul_comm _ (c k), ← circleIntegral.integral_const_mul]
        simp only [mul_comm (c k)]
    _ = _ := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- A bound `M` for `‖w‖ ^ 2` times the squared resolvent at `w = exp (x + i y)` bounds the
integrand by `M exp (-x)`, up to the size of the exponential factor. -/
private theorem norm_logIntegrand_le {x y M : ℝ}
    (hM : ‖exp (x + y * I)‖ ^ 2 * ‖∑ k, ((exp (x + y * I) - a k) ^ 2)⁻¹ * c k‖ ≤ M) :
    ‖logIntegrand a c z (x + y * I)‖ ≤
      Real.exp (-(z * exp (x + y * I)).re) * (M * Real.exp (-x)) := by
  have hx : ‖exp (x + y * I)‖ = Real.exp x := by simp [norm_exp]
  rw [hx] at hM
  rw [logIntegrand, norm_mul, norm_mul, hx, norm_exp, neg_re, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  calc Real.exp x * ‖∑ k, ((exp (x + y * I) - a k) ^ 2)⁻¹ * c k‖
      = Real.exp x ^ 2 * ‖∑ k, ((exp (x + y * I) - a k) ^ 2)⁻¹ * c k‖ * Real.exp (-x) := by
        rw [Real.exp_neg]
        field_simp
    _ ≤ M * Real.exp (-x) := by gcongr

/-- Along the rays bounding the sector, the integral of the integrand is at most `D ‖z‖`. -/
private theorem norm_integral_ray_le (hz : |z.arg| ≤ π / 2 - θ) (hz₀ : z ≠ 0)
    (hθ : 0 < θ) (hθπ : θ ≤ π / 2)
    (hD : ∀ w : ℂ, θ ≤ |w.arg| → ‖w‖ ^ 2 * ‖∑ k, ((w - a k) ^ 2)⁻¹ * c k‖ ≤ D)
    {y : ℝ} (hy : y = θ ∨ y = 2 * π - θ) {b : ℝ} (hb : Real.log ‖z‖⁻¹ ≤ b) :
    ‖∫ x in Real.log ‖z‖⁻¹..b, logIntegrand a c z (x + y * I)‖ ≤ D * ‖z‖ := by
  have hmem : y ∈ Icc θ (2 * π - θ) := by
    rcases hy with rfl | rfl <;> constructor <;> linarith [Real.pi_pos]
  have hD₀ : 0 ≤ D := (by positivity : (0 : ℝ) ≤ _).trans (hD _ (le_abs_arg_exp hθ hmem 0))
  have hre (x : ℝ) : 0 ≤ (z * exp (x + y * I)).re := by
    rcases hy with rfl | rfl
    · exact re_mul_exp_nonneg hz (abs_of_pos hθ).le x
    · have hper : exp (x + (2 * π - θ : ℝ) * I) = exp (x + (-θ : ℝ) * I) := by
        rw [← exp_periodic (x + (-θ : ℝ) * I)]
        push_cast
        ring_nf
      rw [hper]
      exact re_mul_exp_nonneg hz (by rw [abs_neg, abs_of_pos hθ]) x
  have hbound (x : ℝ) : ‖logIntegrand a c z (x + y * I)‖ ≤ D * Real.exp (-x) := by
    refine (norm_logIntegrand_le (hD _ (le_abs_arg_exp hθ hmem x))).trans ?_
    exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 (hre x)))
  refine (intervalIntegral.norm_integral_le_of_norm_le hb (.of_forall fun x _ ↦ hbound x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg fun x ↦ Real.exp x,
    integral_exp]
  gcongr
  rw [← Real.log_inv, inv_inv, Real.exp_log (norm_pos_iff.2 hz₀)]
  linarith [Real.exp_pos (-b)]

/-- **Contour deformation.** The part of the large circle outside the sector is replaced by the two
rays and the small arc. The remaining integrals are over the part of the large circle inside the
sector, the small arc, and the two rays. -/
private theorem two_pi_I_mul_sum_eq (ha : ∀ k, |(a k).arg| < θ) (hθ : 0 < θ) (hθπ : θ ≤ π / 2)
    {R : ℝ} (hR₀ : 0 < R) (hR : ∀ k, ‖a k‖ < R) (ρ : ℝ) :
    2 * π * I * (-z * ∑ k, exp (-(z * a k)) * c k) =
      I * (∫ y in -θ..θ, logIntegrand a c z (Real.log R + y * I)) +
        I * (∫ y in θ..2 * π - θ, logIntegrand a c z (ρ + y * I)) -
        (∫ x in ρ..Real.log R, logIntegrand a c z (x + θ * I)) +
        ∫ x in ρ..Real.log R, logIntegrand a c z (x + (2 * π - θ : ℝ) * I) := by
  have hθ₂ : θ ≤ 2 * π - θ := by linarith [Real.pi_pos]
  -- Split the large circle into its parts inside and outside the sector.
  have hcont : Continuous fun y : ℝ ↦ logIntegrand a c z (Real.log R + y * I) :=
    continuous_iff_continuousAt.2 fun y ↦ (differentiableAt_logIntegrand fun k h ↦
      (hR k).ne (by rw [← h]; simp [norm_exp, Real.exp_log hR₀])).continuousAt.comp
        (f := fun y : ℝ ↦ (Real.log R + y * I : ℂ)) (by fun_prop)
  have hcircle := integral_logIntegrand (a := a) (c := c) (z := z) hR hR₀ θ
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := θ)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)] at hcircle
  -- Deform the part outside the sector.
  have hrect := integral_boundary_rect_eq_zero_of_differentiableOn (logIntegrand a c z)
    ⟨ρ, θ⟩ ⟨Real.log R, 2 * π - θ⟩ fun ζ hζ ↦ by
      refine (differentiableAt_logIntegrand fun k h ↦ ?_).differentiableWithinAt
      have him : ζ.im ∈ Icc θ (2 * π - θ) := by
        simpa only [uIcc_of_le hθ₂] using (mem_reProdIm.1 hζ).2
      have harg := le_abs_arg_exp hθ him ζ.re
      rw [re_add_im, h] at harg
      exact (ha k).not_ge harg
  dsimp only at hrect
  rw [smul_eq_mul, smul_eq_mul] at hrect
  linear_combination -hcircle + hrect

/-- The part of the circle of radius `R` inside the sector contributes `O(1 / R)`. -/
private theorem norm_integral_large_arc_le (hθ : 0 < θ) (hz : |z.arg| ≤ π / 2 - θ) {R : ℝ}
    (hR₀ : 0 < R) (hR : ∀ k, 2 * ‖a k‖ ≤ R) :
    ‖∫ y in -θ..θ, logIntegrand a c z (Real.log R + y * I)‖ ≤
      4 * (∑ k, ‖c k‖) / R * (2 * θ) := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 4 * (∑ k, ‖c k‖) / R) fun y hy ↦ ?_).trans_eq
    (by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)])
  rw [uIoc_of_le (by linarith)] at hy
  have hnorm : ‖exp (Real.log R + y * I)‖ = R := by simp [norm_exp, Real.exp_log hR₀]
  refine (norm_logIntegrand_le (M := 4 * ∑ k, ‖c k‖) ?_).trans ?_
  · rw [hnorm]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg R)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk : R / 2 ≤ ‖exp (Real.log R + y * I) - a k‖ := by
      have h := norm_sub_norm_le (exp (Real.log R + y * I)) (a k)
      rw [hnorm] at h
      linarith [hR k]
    rw [norm_mul, norm_inv, norm_pow, ← mul_assoc]
    gcongr
    rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos (by linarith) 2)]
    nlinarith [hk]
  · rw [Real.exp_neg (Real.log R), Real.exp_log hR₀, ← div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2
      (re_mul_exp_nonneg hz (abs_le.2 ⟨hy.1.le, hy.2⟩) _)))

/-- The arc of radius `1 / ‖z‖` outside the sector contributes at most `2 π e D ‖z‖`. -/
private theorem norm_integral_small_arc_le (hθ : 0 < θ) (hθπ : θ ≤ π / 2) (hz₀ : z ≠ 0)
    (hD : ∀ w : ℂ, θ ≤ |w.arg| → ‖w‖ ^ 2 * ‖∑ k, ((w - a k) ^ 2)⁻¹ * c k‖ ≤ D) :
    ‖∫ y in θ..2 * π - θ, logIntegrand a c z (Real.log ‖z‖⁻¹ + y * I)‖ ≤
      Real.exp 1 * (D * ‖z‖) * (2 * π) := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz₀
  have hθ₂ : θ ≤ 2 * π - θ := by linarith [Real.pi_pos]
  have hD₀ : 0 ≤ D := (by positivity : (0 : ℝ) ≤ _).trans
    (hD _ (le_abs_arg_exp hθ (left_mem_Icc.2 hθ₂) 0))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.exp 1 * (D * ‖z‖)) fun y hy ↦ ?_).trans ?_
  · rw [uIoc_of_le hθ₂] at hy
    refine (norm_logIntegrand_le (hD _ (le_abs_arg_exp hθ ⟨hy.1.le, hy.2⟩ _))).trans ?_
    rw [← Real.log_inv, inv_inv, Real.exp_log hz']
    gcongr
    refine (neg_le_abs _).trans ((abs_re_le_norm _).trans_eq ?_)
    rw [norm_mul, norm_exp]
    simp [Real.exp_neg, Real.exp_log hz', hz'.ne']
  · gcongr
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- The contour estimate with the circle of radius `R` still present. -/
private theorem two_pi_mul_norm_mul_norm_sum_exp_le (ha : ∀ k, |(a k).arg| < θ) (hθ : 0 < θ)
    (hD : ∀ w : ℂ, θ ≤ |w.arg| → ‖w‖ ^ 2 * ‖∑ k, ((w - a k) ^ 2)⁻¹ * c k‖ ≤ D)
    (hz : |z.arg| ≤ π / 2 - θ) (hz₀ : z ≠ 0) {R : ℝ} (hR₀ : 0 < R) (hR : ∀ k, 2 * ‖a k‖ ≤ R)
    (hzR : ‖z‖⁻¹ ≤ R) :
    2 * π * (‖z‖ * ‖∑ k, exp (-(z * a k)) * c k‖) ≤
      2 * π * (Real.exp 1 * (D * ‖z‖)) + 2 * (D * ‖z‖) + 4 * (∑ k, ‖c k‖) / R * (2 * θ) := by
  have hθπ : θ ≤ π / 2 := by linarith [abs_nonneg z.arg]
  have hlog : Real.log ‖z‖⁻¹ ≤ Real.log R :=
    Real.log_le_log (inv_pos.2 (norm_pos_iff.2 hz₀)) hzR
  have hlarge := norm_integral_large_arc_le (c := c) hθ hz hR₀ hR
  have hsmall := norm_integral_small_arc_le hθ hθπ hz₀ hD
  have hray₁ := norm_integral_ray_le hz hz₀ hθ hθπ hD (.inl rfl) hlog
  have hray₂ := norm_integral_ray_le hz hz₀ hθ hθπ hD (.inr rfl) hlog
  calc 2 * π * (‖z‖ * ‖∑ k, exp (-(z * a k)) * c k‖)
      = ‖2 * π * I * (-z * ∑ k, exp (-(z * a k)) * c k)‖ := by
        simp [abs_of_pos Real.pi_pos]
    _ ≤ ‖∫ y in -θ..θ, logIntegrand a c z (Real.log R + y * I)‖ +
          ‖∫ y in θ..2 * π - θ, logIntegrand a c z (Real.log ‖z‖⁻¹ + y * I)‖ +
          ‖∫ x in Real.log ‖z‖⁻¹..Real.log R, logIntegrand a c z (x + θ * I)‖ +
          ‖∫ x in Real.log ‖z‖⁻¹..Real.log R, logIntegrand a c z (x + (2 * π - θ : ℝ) * I)‖ := by
        rw [two_pi_I_mul_sum_eq ha hθ hθπ hR₀
          (fun k ↦ by linarith [hR k, norm_nonneg (a k)]) (Real.log ‖z‖⁻¹)]
        refine (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
          (add_le_add_left ((norm_add_le _ _).trans_eq ?_) _)) _)
        simp
    _ ≤ _ := by linarith

/-- The exponential bound for scalar coefficients, away from `z = 0`. -/
private theorem norm_sum_exp_neg_mul_mul_le (ha : ∀ k, |(a k).arg| < θ) (hθ : 0 < θ)
    (hD : ∀ w : ℂ, θ ≤ |w.arg| → ‖w‖ ^ 2 * ‖∑ k, ((w - a k) ^ 2)⁻¹ * c k‖ ≤ D)
    (hz : |z.arg| ≤ π / 2 - θ) (hz₀ : z ≠ 0) :
    ‖∑ k, exp (-(z * a k)) * c k‖ ≤ (Real.exp 1 + 1 / π) * D := by
  have hlim : Tendsto (fun R : ℝ ↦ 2 * π * (Real.exp 1 * (D * ‖z‖)) + 2 * (D * ‖z‖) +
      4 * (∑ k, ‖c k‖) / R * (2 * θ)) atTop
      (𝓝 (2 * π * (Real.exp 1 * (D * ‖z‖)) + 2 * (D * ‖z‖) + 0 * (2 * θ))) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.div_atTop tendsto_id).mul_const _)
  have h := ge_of_tendsto hlim <| by
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ‖z‖⁻¹,
      eventually_all.2 fun k ↦ eventually_ge_atTop (2 * ‖a k‖)] with R hR₀ hzR hR
    exact two_pi_mul_norm_mul_norm_sum_exp_le ha hθ hD hz hz₀ hR₀ hR hzR
  have hpos : 0 < 2 * π * ‖z‖ := mul_pos Real.two_pi_pos (norm_pos_iff.2 hz₀)
  refine le_of_mul_le_mul_left ?_ hpos
  calc 2 * π * ‖z‖ * ‖∑ k, exp (-(z * a k)) * c k‖
      ≤ 2 * π * (Real.exp 1 * (D * ‖z‖)) + 2 * (D * ‖z‖) := by linarith
    _ = 2 * π * ‖z‖ * ((Real.exp 1 + 1 / π) * D) := by
      field_simp

end Scalar

/-- **Exponential bounds in a sector from the squared resolvent.** Let `a k` be finitely many
complex numbers in the open sector `|arg w| < θ` and let `v k` be vectors of a complex normed space
such that `‖w‖ ^ 2 * ‖∑ k, (w - a k)⁻² • v k‖ ≤ D` for all `w` outside the sector. Then
`‖∑ k, exp (-z a k) • v k‖ ≤ (e + 1 / π) D` whenever `|arg z| ≤ π / 2 - θ`. For eigenvectors `v k`
of an operator `A` with eigenvalues `a k`, this bounds `exp (-z A)` on `∑ k, v k` by the squared
resolvent of `A`. -/
theorem norm_sum_exp_neg_mul_smul_le {F κ : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [Fintype κ] {a : κ → ℂ} {v : κ → F} {θ D : ℝ} (ha : ∀ k, |(a k).arg| < θ)
    (hD : ∀ w : ℂ, θ ≤ |w.arg| → ‖w‖ ^ 2 * ‖∑ k, ((w - a k) ^ 2)⁻¹ • v k‖ ≤ D) {z : ℂ}
    (hz : |z.arg| ≤ π / 2 - θ) :
    ‖∑ k, exp (-(z * a k)) • v k‖ ≤ (Real.exp 1 + 1 / π) * D := by
  have hθπ : θ ≤ π / 2 := by linarith [abs_nonneg z.arg]
  have hD₀ : 0 ≤ D := (by positivity : (0 : ℝ) ≤ _).trans <| hD (-1) <| by
    rw [arg_neg_one, abs_of_pos Real.pi_pos]
    linarith [Real.pi_pos]
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · rw [Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
    positivity
  have hθ : 0 < θ := (abs_nonneg _).trans_lt (ha k₀)
  -- Away from zero, test the vector-valued sums against the dual.
  have key {z : ℂ} (hz : |z.arg| ≤ π / 2 - θ) (hz₀ : z ≠ 0) :
      ‖∑ k, exp (-(z * a k)) • v k‖ ≤ (Real.exp 1 + 1 / π) * D := by
    refine NormedSpace.norm_le_dual_bound ℂ _ (by positivity) fun f ↦ ?_
    have hf (b : κ → ℂ) : f (∑ k, b k • v k) = ∑ k, b k * f (v k) := by simp
    rw [hf, mul_assoc]
    refine norm_sum_exp_neg_mul_mul_le ha hθ (fun w hw ↦ ?_) hz hz₀
    rw [← hf]
    calc ‖w‖ ^ 2 * ‖f (∑ k, ((w - a k) ^ 2)⁻¹ • v k)‖
        ≤ ‖w‖ ^ 2 * (‖f‖ * ‖∑ k, ((w - a k) ^ 2)⁻¹ • v k‖) := by
          gcongr
          exact f.le_opNorm _
      _ ≤ D * ‖f‖ := by
          rw [mul_left_comm, mul_comm D]
          gcongr
          exact hD w hw
  rcases eq_or_ne z 0 with rfl | hz₀
  · -- At `z = 0` let `z` tend to zero along the positive real axis.
    have hlim : Tendsto (fun t : ℝ ↦ ‖∑ k, exp (-(t * a k)) • v k‖) (𝓝[>] 0)
        (𝓝 ‖∑ k, exp (-(((0 : ℝ) : ℂ) * a k)) • v k‖) :=
      ((by fun_prop : Continuous fun t : ℝ ↦ ‖∑ k, exp (-(t * a k)) • v k‖).tendsto 0).mono_left
        nhdsWithin_le_nhds
    rw [ofReal_zero] at hlim
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine key ?_ (ofReal_ne_zero.2 (ne_of_gt ht))
    rw [arg_ofReal_of_nonneg (le_of_lt ht), abs_zero]
    linarith
  · exact key hz hz₀

end TauCeti.Semigroups
