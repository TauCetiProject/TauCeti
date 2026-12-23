/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.Analysis.Contour.Residue.Basic

/-!
# Basic facts about circular parametrizations

The derivative of `circleMap c R` is continuous (`Complex.continuous_deriv_circleMap`).

The trace of a circular parametrization over `[0,2π]` is the sphere, for arbitrary signed radii.
Consequently the exponential `t ↦ exp (2π i t / L)` and its conjugate cover the unit circle over
`[0, L]` (`Complex.image_exp_two_pi_I_div_Icc`, `Complex.image_exp_neg_two_pi_I_div_Icc`).

Substituting `w = 1/z` in a circle integral reverses the orientation of the circle:
`∮_{|w| = r} -g(1/w)/w² dw = -∮_{|z| = 1/r} g(z) dz`
(`TauCeti.Contour.circleIntegral_neg_inv_sq_smul_comp_inv`).
This substitution also identifies the `(-1)`-st circle Laurent coefficient of an exterior
holomorphic function with the residue at the origin of `w ↦ g(1/w) / w²`
(`TauCeti.Contour.circleLaurentCoeff_neg_one_eq_residue`).
-/

public section

open Set Metric
open scoped Real

namespace Complex

/-- The derivative of the circle parametrisation `circleMap c R` is continuous. -/
theorem continuous_deriv_circleMap (c : ℂ) (R : ℝ) : Continuous (deriv (circleMap c R)) := by
  rw [funext (deriv_circleMap c R)]
  fun_prop

/-- The full circular trace over `[0,2π]` is exactly the circle. -/
theorem image_circleMap_uIcc (c : ℂ) (R : ℝ) :
    circleMap c R '' uIcc 0 (2 * Real.pi) = sphere c |R| := by
  rw [uIcc_of_le Real.two_pi_pos.le]
  simpa only [zero_add, range_circleMap] using
    (periodic_circleMap c R).image_Icc (a := 0) Real.two_pi_pos

/-- One turn of a unit circular exponential, rescaled to the interval `[0, L]` of positive length
`L`, covers the unit circle, including both endpoints. -/
theorem image_exp_two_pi_I_div_Icc {L : ℝ} (hL : 0 < L) :
    (fun t : ℝ ↦ exp (2 * π * I * t / L)) '' Icc 0 L = sphere (0 : ℂ) 1 := by
  -- Rescaling a full length interval gives a full angular period, including both endpoints.
  have hangle : (fun t : ℝ ↦ 2 * π * t / L) '' Icc 0 L = uIcc 0 (2 * π) := by
    rw [← uIcc_of_le hL.le]
    have hscale : (fun t : ℝ ↦ 2 * π * t / L) = fun t ↦ t * (2 * π / L) := by
      funext t
      ring
    rw [hscale, image_mul_const_uIcc]
    congr 1
    · simp
    · field_simp
  calc
    _ = circleMap 0 1 '' ((fun t : ℝ ↦ 2 * π * t / L) '' Icc 0 L) := by
      rw [image_image]
      congr 1
      funext t
      simp only [circleMap, ofReal_one, one_mul, zero_add, ofReal_div, ofReal_mul,
        ofReal_ofNat]
      congr 1
      ring
    _ = sphere (0 : ℂ) 1 := by rw [hangle, image_circleMap_uIcc]; simp

/-- The conjugate circular exponential `t ↦ exp (-(2π i t / L))` also covers the unit circle over
`[0, L]`. -/
theorem image_exp_neg_two_pi_I_div_Icc {L : ℝ} (hL : 0 < L) :
    (fun t : ℝ ↦ exp (-(2 * π * I * t / L))) '' Icc 0 L = sphere (0 : ℂ) 1 := by
  calc
    _ = conjLIE '' ((fun t : ℝ ↦ exp (2 * π * I * t / L)) '' Icc 0 L) := by
      rw [image_image]
      congr 1
      funext t
      simp [conjLIE_apply, ← exp_conj, map_ofNat, neg_div]
    _ = sphere (0 : ℂ) 1 := by
      rw [image_exp_two_pi_I_div_Icc hL, conjLIE.image_sphere]
      simp

end Complex

namespace TauCeti.Contour

open Complex Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Inversion of a circle integral.** Substituting `w = 1/z` turns the circle `|w| = r` into the
circle `|z| = 1/r` traversed in the opposite direction, and `dw = -dz / z²`. So if
`h(w) = -g(1/w) / w²`, then `∮_{|w| = r} h(w) dw = -∮_{|z| = 1/r} g(z) dz`. -/
theorem circleIntegral_neg_inv_sq_smul_comp_inv (g : ℂ → E) (r : ℝ) :
    (∮ w in C(0, r), (-(w ^ 2)⁻¹) • g w⁻¹) = -∮ z in C(0, r⁻¹), g z := by
  set F : ℝ → E := fun θ ↦ (circleMap 0 r⁻¹ θ * I) • g (circleMap 0 r⁻¹ θ) with hF
  have hpt : ∀ θ : ℝ, (circleMap 0 r θ * I) • ((-(circleMap 0 r θ ^ 2)⁻¹) •
      g (circleMap 0 r θ)⁻¹) = -F (-θ) := by
    intro θ
    simp only [hF]
    rw [← circleMap_zero_inv, smul_smul, ← neg_smul]
    congr 1
    rcases eq_or_ne (circleMap 0 r θ) 0 with h | h
    · simp [h]
    · field_simp
  have hper : Periodic F (2 * π) := fun θ ↦ by
    simp only [hF, periodic_circleMap 0 r⁻¹ θ]
  simp only [circleIntegral, deriv_circleMap, hpt, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_neg, neg_zero]
  congr 1
  simpa using hper.intervalIntegral_add_eq (-(2 * π)) 0

/-- **The `(-1)`-st Laurent coefficient as a residue.** If `g` is holomorphic outside the closed
unit disc, then for every radius `R > 1` the coefficient of `z⁻¹` at radius `R` is the residue at
`0` of `w ↦ g (w⁻¹) / w²`. This is the substitution `w = 1 / z` in the circle integral defining the
coefficient. -/
theorem circleLaurentCoeff_neg_one_eq_residue {g : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hg : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖}) :
    circleLaurentCoeff g 0 R (-1) =
      residue (fun w : ℂ => (w ^ 2)⁻¹ • g w⁻¹) 0 := by
  have hRpos : 0 < R := by linarith
  let r : ℝ := (2 * R)⁻¹
  have hrpos : 0 < r := by dsimp only [r]; positivity
  have hrinv : r⁻¹ = 2 * R := by
    dsimp only [r]
    field_simp [hRpos.ne']
  have hr_lt_one : r < 1 := by
    dsimp only [r]
    exact inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < 2 * R)
  -- On the punctured small disc, `w ↦ g (w⁻¹) / w²` is holomorphic.
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => (w ^ 2)⁻¹ • g w⁻¹)
      (Metric.closedBall (0 : ℂ) r \ {0}) := by
    intro w hw
    have hwne : w ≠ 0 := hw.2
    have hwnorm : ‖w‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw.1
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hwne
    have hwinv : 1 < ‖w⁻¹‖ := by
      rw [norm_inv]
      exact (one_lt_inv₀ hwpos).2 (hwnorm.trans_lt hr_lt_one)
    have hgat : DifferentiableAt ℂ g w⁻¹ :=
      hg.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hwinv)
    have hinvat : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) w := differentiableAt_inv hwne
    have hcomp : DifferentiableAt ℂ (fun z : ℂ => g z⁻¹) w := hgat.comp w hinvat
    have hsq : DifferentiableAt ℂ (fun z : ℂ => (z ^ 2)⁻¹) w :=
      (differentiableAt_id.pow 2).inv (pow_ne_zero 2 hwne)
    exact (hsq.smul hcomp).differentiableWithinAt
  have hres := residue_eq_circleIntegral (f := fun w : ℂ => (w ^ 2)⁻¹ • g w⁻¹)
    (z₀ := 0) (r := r) hrpos hdiff
  -- Substituting `w = 1 / z` turns the small circle into the circle of radius `2 * R`.
  have hbase := circleIntegral_neg_inv_sq_smul_comp_inv g r
  have hneg : (∮ w in C(0, r), -(w ^ 2)⁻¹ • g w⁻¹) =
      -(∮ w in C(0, r), (w ^ 2)⁻¹ • g w⁻¹) := by
    have hfun : (fun w : ℂ => -(w ^ 2)⁻¹ • g w⁻¹) =
        fun w : ℂ => (-1 : ℂ) • ((w ^ 2)⁻¹ • g w⁻¹) := by
      funext w
      simp only [smul_eq_mul]
      ring
    rw [hfun, circleIntegral.integral_smul]
    simp
  rw [hneg, hrinv] at hbase
  have hbase' : (∮ w in C(0, r), (w ^ 2)⁻¹ • g w⁻¹) =
      ∮ z in C(0, 2 * R), g z := neg_inj.mp hbase
  have hcoeff : circleLaurentCoeff g 0 (2 * R) (-1) =
      (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, 2 * R), g z := by
    rw [circleLaurentCoeff_def]
    simp
  -- The coefficient at radius `2 * R` equals the one at radius `R`.
  have hann : Metric.eball (0 : ℂ) ⊤ \ Metric.closedBall 0 1 = {z : ℂ | 1 < ‖z‖} := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Metric.mem_eball, Metric.mem_closedBall,
      dist_zero_right, edist_dist, ENNReal.ofReal_lt_top, true_and, not_le]
  have hrad : circleLaurentCoeff g 0 R (-1) = circleLaurentCoeff g 0 (2 * R) (-1) := by
    refine circleLaurentCoeff_eq_of_differentiable_on_open_annulus_off_countable
      (c := 0) (f := g) (r := 1) (ρ₁ := R) (ρ₂ := 2 * R) (R := ⊤) zero_le_one hR
      (by linarith) ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top countable_empty ?_ ?_ (-1)
    · rw [hann]
      exact hg.continuousOn
    · intro z hz
      rw [hann] at hz
      exact hg.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz.1)
  calc
    circleLaurentCoeff g 0 R (-1) = circleLaurentCoeff g 0 (2 * R) (-1) := hrad
    _ = (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, 2 * R), g z := hcoeff
    _ = (2 * π * I : ℂ)⁻¹ • ∮ w in C(0, r), (w ^ 2)⁻¹ • g w⁻¹ := by rw [hbase']
    _ = residue (fun w : ℂ => (w ^ 2)⁻¹ • g w⁻¹) 0 := hres.symm

end TauCeti.Contour
