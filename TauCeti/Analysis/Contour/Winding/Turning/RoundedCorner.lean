/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Angle
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Integral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth rounding of a corner between two rays

The primitive of a symmetric smooth transition gives a smooth replacement
for two oriented linear rays meeting at the origin. The curve agrees with
the rays outside the rounding interval. Its tangent traverses their connecting
segment monotonically. For complex rays the integral of the absolute angular
velocity is exactly the angle between the rays.
-/

public noncomputable section

open Function MeasureTheory Set
open scoped Real

namespace TauCeti

private theorem smoothTransitionIntegral_one_half : smoothTransitionIntegral 1 = 1 / 2 := by
  have hreflect :
      (∫ x in (0 : ℝ)..1, Real.smoothTransition (1 - x)) =
        ∫ x in (0 : ℝ)..1, Real.smoothTransition x := by
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) Real.smoothTransition 1)
  simp_rw [Real.smoothTransition.one_sub] at hreflect
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (Real.smoothTransition.continuous.intervalIntegrable _ _)] at hreflect
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hreflect
  rw [smoothTransitionIntegral_def]
  linarith

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth corner model for the incoming ray of velocity `v` and the outgoing ray of
velocity `w`, with rounding interval `[-δ, δ]`. -/
def roundedCorner (v w : E) (δ t : ℝ) : E :=
  t • v + (2 * δ * smoothTransitionIntegral ((t + δ) / (2 * δ))) • (w - v)

@[fun_prop]
theorem contDiff_roundedCorner (v w : E) (δ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (roundedCorner v w δ) := by
  unfold roundedCorner
  have h : ContDiff ℝ n (fun t : ℝ ↦ smoothTransitionIntegral ((t + δ) / (2 * δ))) :=
    contDiff_smoothTransitionIntegral.comp (by fun_prop)
  fun_prop

theorem roundedCorner_of_le_left (v w : E) {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ -δ) :
    roundedCorner v w δ t = t • v := by
  rw [roundedCorner, smoothTransitionIntegral_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), mul_zero, zero_smul, add_zero]

theorem roundedCorner_of_right_le (v w : E) {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) :
    roundedCorner v w δ t = t • w := by
  have hd : 0 < 2 * δ := by positivity
  have hcoeff : 2 * δ * (((t + δ) / (2 * δ)) - 1 + 1 / 2) = t := by
    field_simp [hd.ne']
    ring
  rw [roundedCorner, smoothTransitionIntegral_of_one_le ((le_div_iff₀ hd).2 (by linarith)),
    smoothTransitionIntegral_one_half, hcoeff, smul_sub, add_sub_cancel]

/-- Rounding with a scaled parameter is the dilation of the unit-window model. -/
theorem roundedCorner_rescale (v w : E) {δ : ℝ} (hδ : δ ≠ 0) (s : ℝ) :
    roundedCorner v w δ (δ * s) = δ • roundedCorner v w 1 s := by
  have harg : (δ * s + δ) / (2 * δ) = (s + 1) / (2 * 1) := by
    field_simp [hδ]
  simp only [roundedCorner, harg, smul_add, smul_smul, mul_one]
  rw [← mul_assoc δ 2, mul_comm δ 2]

/-- The velocity of the rounding is the convex interpolation between the two ray velocities. -/
theorem hasDerivAt_roundedCorner (v w : E) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (roundedCorner v w δ)
      ((1 - Real.smoothTransition ((t + δ) / (2 * δ))) • v +
        Real.smoothTransition ((t + δ) / (2 * δ)) • w) t := by
  have hd : 2 * δ ≠ 0 := by positivity
  have harg : HasDerivAt (fun s : ℝ ↦ (s + δ) / (2 * δ)) (1 / (2 * δ)) t :=
    ((hasDerivAt_id t).add_const δ).div_const _
  have hG := (hasDerivAt_smoothTransitionIntegral ((t + δ) / (2 * δ))).scomp t harg
  have hG' := (hG.const_mul (2 * δ)).smul_const (w - v)
  have heq : 2 * δ * ((1 / (2 * δ)) * Real.smoothTransition ((t + δ) / (2 * δ))) =
      Real.smoothTransition ((t + δ) / (2 * δ)) := by
    field_simp [hd]
  convert ((hasDerivAt_id t).smul_const v).add hG' using 1
  · rfl
  · rw [one_smul, smul_eq_mul, heq, smul_sub, sub_smul, one_smul]
    abel

/-- The modification stays within the maximum distance of the two join points from the
vertex. -/
theorem norm_roundedCorner_le (v w : E) {δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Icc (-δ) δ) :
    ‖roundedCorner v w δ t‖ ≤ δ * max ‖v‖ ‖w‖ := by
  let u := (t + δ) / (2 * δ)
  let k := 2 * δ * smoothTransitionIntegral u
  have hd : 0 < 2 * δ := by positivity
  have hu₀ : 0 ≤ u := div_nonneg (by linarith [ht.1]) hd.le
  have hu₁ : u ≤ 1 := (div_le_iff₀ hd).2 (by linarith [ht.2])
  have hu : 2 * δ * u = t + δ := by
    dsimp [u]
    field_simp [hd.ne']
  have hk₀ : 0 ≤ k := mul_nonneg hd.le (smoothTransitionIntegral_nonneg _)
  have hk₁ : t ≤ k := by
    have hsplit : (1 : ℝ) / 2 =
        smoothTransitionIntegral u + ∫ x in u..1, Real.smoothTransition x := by
      rw [← smoothTransitionIntegral_one_half, smoothTransitionIntegral_def,
        smoothTransitionIntegral_def, intervalIntegral.integral_add_adjacent_intervals
          (Real.smoothTransition.continuous.intervalIntegrable _ _)
          (Real.smoothTransition.continuous.intervalIntegrable _ _)]
    have hupper : (∫ x in u..1, Real.smoothTransition x) ≤ 1 - u := by
      calc
        _ ≤ ∫ _ in u..1, (1 : ℝ) := intervalIntegral.integral_mono_on hu₁
          (Real.smoothTransition.continuous.intervalIntegrable _ _) intervalIntegrable_const
          fun x _ ↦ Real.smoothTransition.le_one x
        _ = _ := by simp
    have hlower : u - 1 / 2 ≤ smoothTransitionIntegral u := by linarith
    have h := mul_le_mul_of_nonneg_left hlower hd.le
    rw [mul_sub, hu] at h
    change t + δ - 2 * δ * (1 / 2) ≤ k at h
    linarith
  have hG := convexOn_smoothTransitionIntegral.2 (mem_univ (0 : ℝ))
    (mem_univ (1 : ℝ)) (sub_nonneg.mpr hu₁) hu₀ (sub_add_cancel 1 u)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add,
    smoothTransitionIntegral_of_nonpos le_rfl, smoothTransitionIntegral_one_half] at hG
  have hk₂ : 2 * k - t ≤ δ := by
    have h := mul_le_mul_of_nonneg_left hG hd.le
    rw [← mul_assoc, hu] at h
    change k ≤ (t + δ) * (1 / 2) at h
    linarith
  calc
    ‖roundedCorner v w δ t‖ = ‖(t - k) • v + k • w‖ := by
      change ‖t • v + k • (w - v)‖ = _
      rw [smul_sub, sub_smul]
      congr 1
      abel
    _ ≤ (k - t) * ‖v‖ + k * ‖w‖ := by
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hk₁),
        abs_of_nonneg hk₀, neg_sub] using norm_add_le ((t - k) • v) (k • w)
    _ ≤ (k - t) * max ‖v‖ ‖w‖ + k * max ‖v‖ ‖w‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hk₁))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hk₀)
    _ = (2 * k - t) * max ‖v‖ ‖w‖ := by ring
    _ ≤ δ * max ‖v‖ ‖w‖ := mul_le_mul_of_nonneg_right hk₂
      ((norm_nonneg v).trans (le_max_left _ _))

/-- A nonreversing corner has an injective rounding with nowhere zero velocity. -/
theorem roundedCorner_injective_and_deriv_ne_zero {v w : E} (hvw : ¬ SameRay ℝ v (-w))
    {δ : ℝ} (hδ : 0 < δ) :
    Injective (roundedCorner v w δ) ∧ ∀ t, deriv (roundedCorner v w δ) t ≠ 0 := by
  obtain ⟨L, hv, hw⟩ := exists_strongDual_pos_of_not_sameRay_neg hvw
  have hpos (t : ℝ) : 0 < L (deriv (roundedCorner v w δ) t) := by
    rw [(hasDerivAt_roundedCorner v w hδ t).deriv, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
    have hn := Real.smoothTransition.nonneg ((t + δ) / (2 * δ))
    have hle := Real.smoothTransition.le_one ((t + δ) / (2 * δ))
    rcases hn.eq_or_lt with hz | hp
    · simp [← hz, hv]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hle) hv.le) (mul_pos hp hw)
  refine ⟨?_, fun t ht ↦ (hpos t).ne' (by simp [ht])⟩
  have hmono : StrictMono (L ∘ roundedCorner v w δ) := strictMono_of_deriv_pos fun t ↦ by
    have hc := (L.hasFDerivAt
      (x := roundedCorner v w δ t)).comp_hasDerivAt t (hasDerivAt_roundedCorner v w hδ t)
    rw [hc.deriv]
    simpa only [(hasDerivAt_roundedCorner v w hδ t).deriv] using hpos t
  exact hmono.injective.of_comp

end NormedSpace

private theorem div_mem_slitPlane_of_not_sameRay_neg {v w : ℂ}
    (hvw : ¬ SameRay ℝ v (-w)) : w / v ∈ Complex.slitPlane := by
  have hv : v ≠ 0 := fun h ↦ hvw (h ▸ SameRay.zero_left (-w))
  by_contra hn
  change ¬ (0 < (w / v).re ∨ (w / v).im ≠ 0) at hn
  push Not at hn
  have hq : (w / v).re = (w / v : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hn.2]
  have hw : w = (w / v).re • v := by
    rw [Complex.real_smul, hq, div_mul_cancel₀ _ hv]
  apply hvw
  have hs := SameRay.sameRay_nonneg_smul_right (R := ℝ) v (neg_nonneg.mpr hn.1)
  rwa [neg_smul, ← hw] at hs

/-- The angle of the incoming and outgoing velocities of a nonreversing complex corner is
strictly below `π`. -/
theorem angle_lt_pi_of_not_sameRay_neg {v w : ℂ} (hvw : ¬ SameRay ℝ v (-w)) :
    InnerProductGeometry.angle v w < π := by
  have hv : v ≠ 0 := fun h ↦ hvw (h ▸ SameRay.zero_left (-w))
  have hw : w ≠ 0 := fun h ↦ hvw (by simpa only [h, neg_zero] using SameRay.zero_right v)
  rw [InnerProductGeometry.angle_comm, Complex.angle_eq_abs_arg hw hv]
  exact Complex.abs_arg_lt_pi_of_mem_slitPlane (div_mem_slitPlane_of_not_sameRay_neg hvw)

/-- The absolute angular velocity of the rounding integrates to the unsigned angle at the
corner. The rays need nonzero velocities pointing in nonopposite directions. -/
theorem integral_abs_roundedCorner_angularVelocity {v w : ℂ} (hvw : ¬ SameRay ℝ v (-w))
    {δ : ℝ} (hδ : 0 < δ) :
    (∫ t in -δ..δ, |(deriv (deriv (roundedCorner v w δ)) t /
      deriv (roundedCorner v w δ) t).im|) = InnerProductGeometry.angle v w := by
  have hv : v ≠ 0 := fun h ↦ hvw (h ▸ SameRay.zero_left (-w))
  have hw : w ≠ 0 := fun h ↦ hvw (by simpa only [h, neg_zero] using SameRay.zero_right v)
  let q := w / v
  have hq : q ∈ Complex.slitPlane := div_mem_slitPlane_of_not_sameRay_neg hvw
  let θ (t : ℝ) := Real.smoothTransition ((t + δ) / (2 * δ))
  have hθ : ContDiff ℝ 1 θ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hθ' (t : ℝ) : 0 ≤ deriv θ t := by
    have harg : HasDerivAt (fun s : ℝ ↦ (s + δ) / (2 * δ)) (1 / (2 * δ)) t :=
      ((hasDerivAt_id t).add_const δ).div_const _
    have hψ : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
    have hs := (hψ.differentiable (by simp) ((t + δ) / (2 * δ))).hasDerivAt.scomp t harg
    change 0 ≤ deriv (Real.smoothTransition ∘ fun s : ℝ ↦ (s + δ) / (2 * δ)) t
    rw [hs.deriv, smul_eq_mul]
    exact mul_nonneg (by positivity) (Real.smoothTransition.deriv_nonneg _)
  let z (t : ℝ) : ℂ := 1 + (θ t : ℂ) * (q - 1)
  have hzRe (t : ℝ) : (z t).re = (1 - θ t) + θ t * q.re := by
    simp [z, Complex.mul_re]
    ring
  have hzIm (t : ℝ) : (z t).im = θ t * q.im := by
    simp [z, Complex.mul_im]
  have hz (t : ℝ) : z t ∈ Complex.slitPlane := by
    rcases (Real.smoothTransition.nonneg ((t + δ) / (2 * δ))).eq_or_lt with he | hp
    · have hzero : θ t = 0 := he.symm
      simpa only [z, hzero, Complex.ofReal_zero, zero_mul, add_zero] using
        Complex.one_mem_slitPlane
    · rcases hq with hRe | hIm
      · exact Or.inl (by
          rw [hzRe]
          exact add_pos_of_nonneg_of_pos
            (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (mul_pos hp hRe))
      · exact Or.inr (by rw [hzIm]; exact mul_ne_zero hp.ne' hIm)
  have hz' (t : ℝ) :
      HasDerivAt z (((deriv θ t : ℝ) : ℂ) * (q - 1)) t := by
    have hc := (Complex.ofRealCLM.hasFDerivAt (x := θ t)).comp_hasDerivAt t
      (hθ.differentiable (by simp) t).hasDerivAt
    simpa only [z, Function.comp_apply, Complex.ofRealCLM_apply] using
      (hc.mul_const (q - 1)).const_add 1
  have hvel : deriv (roundedCorner v w δ) = fun t ↦ v * z t := by
    funext t
    rw [(hasDerivAt_roundedCorner v w hδ t).deriv]
    change (1 - θ t) • v + θ t • w = v * z t
    have hqv : v * q = w := by dsimp [q]; field_simp
    simp only [z, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, mul_add, mul_one]
    rw [mul_left_comm v, mul_sub v, hqv, mul_one]
    ring
  have hratio (t : ℝ) :
      deriv (deriv (roundedCorner v w δ)) t / deriv (roundedCorner v w δ) t =
        (((deriv θ t : ℝ) : ℂ) * (q - 1)) / z t := by
    rw [hvel, ((hz' t).const_mul v).deriv, mul_div_mul_left _ _ hv]
  let density (t : ℝ) := ((((deriv θ t : ℝ) : ℂ) * (q - 1)) / z t).im
  have hdensity (t : ℝ) : density t = (deriv θ t * q.im) / Complex.normSq (z t) := by
    change (((deriv θ t : ℝ) : ℂ) * (q - 1) / z t).im = _
    rw [Complex.div_im, hzRe, hzIm]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have harg (t : ℝ) : HasDerivAt (fun s ↦ (z s).arg) (density t) t := by
    have hlog := (hz' t).clog_real (hz t)
    have hc := (Complex.imCLM.hasFDerivAt (x := Complex.log (z t))).comp_hasDerivAt t hlog
    change HasDerivAt (fun s ↦ Complex.imCLM (Complex.log (z s))) _ t at hc
    simpa only [Complex.imCLM_apply, Complex.log_im, density] using hc
  have hdensity_cont : Continuous density := by
    have hzc : Continuous z := by dsimp [z]; fun_prop
    have hnum : Continuous (fun t ↦ deriv θ t * q.im) :=
      hθ.continuous_deriv_one.mul continuous_const
    have hden : Continuous (fun t ↦ Complex.normSq (z t)) :=
      Complex.continuous_normSq.comp hzc
    rw [funext hdensity]
    exact hnum.div hden (fun t ↦ (Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero (hz t))).ne')
  have hzleft : z (-δ) = 1 := by
    simp [z, θ]
  have hzright : z δ = q := by
    have he : (δ + δ) / (2 * δ) = 1 := by
      field_simp [hδ.ne']
      ring
    simp [z, θ, he]
  have hturn : (∫ t in -δ..δ, density t) = q.arg := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ harg t)
      (hdensity_cont.intervalIntegrable _ _), hzleft, hzright, Complex.arg_one, sub_zero]
  have hnorm (t : ℝ) : 0 ≤ Complex.normSq (z t) := Complex.normSq_nonneg _
  rw [InnerProductGeometry.angle_comm, Complex.angle_eq_abs_arg hw hv, ← hturn]
  simp_rw [hratio]
  change (∫ t in -δ..δ, |density t|) = |∫ t in -δ..δ, density t|
  rcases le_total 0 q.im with hpos | hneg
  · have hp (t : ℝ) : 0 ≤ density t := by
      rw [hdensity]
      exact div_nonneg (mul_nonneg (hθ' t) hpos) (hnorm t)
    simp_rw [abs_of_nonneg (hp _)]
    exact (abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ hp t)).symm
  · have hn (t : ℝ) : density t ≤ 0 := by
      rw [hdensity]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hθ' t) hneg) (hnorm t)
    have hi : (∫ t in -δ..δ, density t) ≤ 0 := by
      have ha : 0 ≤ ∫ t in -δ..δ, -density t :=
        intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ neg_nonneg.mpr (hn t)
      rwa [intervalIntegral.integral_neg, neg_nonneg] at ha
    simp_rw [abs_of_nonpos (hn _), intervalIntegral.integral_neg, abs_of_nonpos hi]

end TauCeti
