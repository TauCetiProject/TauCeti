/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Integral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.LocallyConvex.Separation

/-!
# Smooth rounding of a corner between two rays

`TauCeti.roundedCorner` uses `TauCeti.smoothTransitionIntegral` as its rounding profile.
For positive half-width it agrees with the oriented rays outside the rounding interval,
and its velocity interpolates monotonically between their velocities. If the velocities
are nonzero and do not point in opposite directions, the rounding is regular and injective.
The injectivity proof uses `TauCeti.exists_strongDual_pos_of_not_sameRay_neg` to find
a strictly increasing linear projection.
-/

public noncomputable section

open Function Set

namespace TauCeti

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth corner model for the incoming ray of velocity `v` and the outgoing ray of
velocity `w`, with rounding interval `[-δ, δ]` when `0 < δ`. -/
def roundedCorner (v w : E) (δ t : ℝ) : E :=
  t • v + (2 * δ * smoothTransitionIntegral ((t + δ) / (2 * δ))) • (w - v)

/-- The defining equation of the rounded corner, valid at every parameter. -/
theorem roundedCorner_def (v w : E) (δ t : ℝ) :
    roundedCorner v w δ t =
      t • v + (2 * δ * smoothTransitionIntegral ((t + δ) / (2 * δ))) • (w - v) := (rfl)

/-- The rounding is smooth for every scale, including zero and negative scales. -/
@[fun_prop]
theorem contDiff_roundedCorner (v w : E) (δ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (roundedCorner v w δ) := by
  unfold roundedCorner
  have h : ContDiff ℝ n (fun t : ℝ ↦ smoothTransitionIntegral ((t + δ) / (2 * δ))) :=
    contDiff_smoothTransitionIntegral.comp (by fun_prop)
  fun_prop

/-- For positive half-width, the rounding agrees with the incoming ray up to its join point. -/
theorem roundedCorner_of_le_left (v w : E) {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ -δ) :
    roundedCorner v w δ t = t • v := by
  rw [roundedCorner, smoothTransitionIntegral_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), mul_zero, zero_smul, add_zero]

/-- For positive half-width, the rounding agrees with the outgoing ray from its join point. -/
theorem roundedCorner_of_right_le (v w : E) {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) :
    roundedCorner v w δ t = t • w := by
  have hd : 0 < 2 * δ := by positivity
  have hcoeff : 2 * δ * (((t + δ) / (2 * δ)) - 1 + 1 / 2) = t := by
    field_simp [hd.ne']
    ring
  rw [roundedCorner, smoothTransitionIntegral_of_one_le ((le_div_iff₀ hd).2 (by linarith)),
    smoothTransitionIntegral_one, hcoeff, smul_sub, add_sub_cancel]

/-- Rounding with a scaled parameter is the dilation of the unit-window model. -/
theorem roundedCorner_rescale (v w : E) {δ : ℝ} (hδ : δ ≠ 0) (s : ℝ) :
    roundedCorner v w δ (δ * s) = δ • roundedCorner v w 1 s := by
  have harg : (δ * s + δ) / (2 * δ) = (s + 1) / (2 * 1) := by
    field_simp [hδ]
  simp only [roundedCorner, harg, smul_add, smul_smul, mul_one]
  rw [← mul_assoc δ 2, mul_comm δ 2]

/-- The velocity of the rounding is the convex interpolation between the two ray velocities. -/
theorem hasDerivAt_roundedCorner (v w : E) {δ : ℝ} (hδ : δ ≠ 0) (t : ℝ) :
    HasDerivAt (roundedCorner v w δ)
      ((1 - Real.smoothTransition ((t + δ) / (2 * δ))) • v +
        Real.smoothTransition ((t + δ) / (2 * δ)) • w) t := by
  have hd : 2 * δ ≠ 0 := mul_ne_zero two_ne_zero hδ
  have harg : HasDerivAt (fun s : ℝ ↦ (s + δ) / (2 * δ)) (1 / (2 * δ)) t :=
    ((hasDerivAt_id t).add_const δ).div_const _
  have hG := (hasDerivAt_smoothTransitionIntegral ((t + δ) / (2 * δ))).scomp t harg
  have hG' := (hG.const_mul (2 * δ)).smul_const (w - v)
  have heq : 2 * δ * ((1 / (2 * δ)) * Real.smoothTransition ((t + δ) / (2 * δ))) =
      Real.smoothTransition ((t + δ) / (2 * δ)) := by
    field_simp [hd]
  convert ((hasDerivAt_id t).smul_const v).add hG' using 1
  · funext s
    simp only [roundedCorner_def, Pi.add_apply, Function.comp_apply, id_eq]
  · rw [one_smul, smul_eq_mul, heq, smul_sub, sub_smul, one_smul]
    abel

/-- The velocity of the rounding at any nonzero scale. -/
@[simp]
theorem deriv_roundedCorner (v w : E) {δ : ℝ} (hδ : δ ≠ 0) (t : ℝ) :
    deriv (roundedCorner v w δ) t =
      (1 - Real.smoothTransition ((t + δ) / (2 * δ))) • v +
        Real.smoothTransition ((t + δ) / (2 * δ)) • w :=
  (hasDerivAt_roundedCorner v w hδ t).deriv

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
    have hbound := image_sub_le_mul_sub_of_deriv_le differentiable_smoothTransitionIntegral
      (fun x ↦ by simpa only [deriv_smoothTransitionIntegral] using
        Real.smoothTransition.le_one x) hu₁
    rw [smoothTransitionIntegral_one, one_mul] at hbound
    have hlower : u - 1 / 2 ≤ smoothTransitionIntegral u := by linarith
    have h := mul_le_mul_of_nonneg_left hlower hd.le
    rw [mul_sub, hu] at h
    have h : t + δ - 2 * δ * (1 / 2) ≤ k := by simpa only [k] using h
    linarith only [h]
  have hG := convexOn_smoothTransitionIntegral.2 (mem_univ (0 : ℝ))
    (mem_univ (1 : ℝ)) (sub_nonneg.mpr hu₁) hu₀ (sub_add_cancel 1 u)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add,
    smoothTransitionIntegral_of_nonpos le_rfl, smoothTransitionIntegral_one] at hG
  have hk₂ : 2 * k - t ≤ δ := by
    have h := mul_le_mul_of_nonneg_left hG hd.le
    rw [← mul_assoc, hu] at h
    have h : k ≤ (t + δ) * (1 / 2) := by simpa only [k] using h
    linarith only [h]
  calc
    ‖roundedCorner v w δ t‖ = ‖(t - k) • v + k • w‖ := by
      simp only [roundedCorner_def, k, u, smul_sub, sub_smul]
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

/-- At any nonzero scale, a nonreversing corner has an injective rounding with nowhere zero
velocity. -/
theorem roundedCorner_injective_and_deriv_ne_zero {v w : E} (hvw : ¬ SameRay ℝ v (-w))
    {δ : ℝ} (hδ : δ ≠ 0) :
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

end TauCeti
