/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ConcaveTruncation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.LocallyConvex.Separation

/-!
# Smooth rounding of a corner between two rays

`TauCeti.smoothRoundedCorner` uses `TauCeti.concaveTruncation` as its incoming coefficient.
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
def smoothRoundedCorner (v w : E) (δ t : ℝ) : E :=
  concaveTruncation (-δ) δ t • v + (t - concaveTruncation (-δ) δ t) • w

/-- Unfolding lemma for `TauCeti.smoothRoundedCorner`. -/
theorem smoothRoundedCorner_def (v w : E) (δ t : ℝ) :
    smoothRoundedCorner v w δ t =
      concaveTruncation (-δ) δ t • v + (t - concaveTruncation (-δ) δ t) • w :=
  (rfl)

/-- The rounded corner expressed in terms of the primitive of the transition. -/
theorem smoothRoundedCorner_eq_add_smoothTransitionIntegral_smul (v w : E) (δ t : ℝ) :
    smoothRoundedCorner v w δ t =
      t • v + (2 * δ * smoothTransitionIntegral ((t + δ) / (2 * δ))) • (w - v) := by
  rw [smoothRoundedCorner, concaveTruncation_eq_sub_smoothTransitionIntegral, sub_neg_eq_add,
    sub_neg_eq_add, ← two_mul, sub_sub_cancel, sub_smul, smul_sub]
  abel

/-- The rounding is smooth for every scale, including zero and negative scales. -/
@[fun_prop]
theorem contDiff_smoothRoundedCorner (v w : E) (δ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (smoothRoundedCorner v w δ) := by
  unfold smoothRoundedCorner
  fun_prop

/-- For nonnegative half-width, the rounding agrees with the incoming ray up to its join point. -/
@[simp]
theorem smoothRoundedCorner_of_le_left (v w : E) {δ t : ℝ} (hδ : 0 ≤ δ) (ht : t ≤ -δ) :
    smoothRoundedCorner v w δ t = t • v := by
  rw [smoothRoundedCorner, concaveTruncation_of_le_left (by linarith) ht, sub_self,
    zero_smul, add_zero]

/-- For positive half-width, the rounding agrees with the outgoing ray from its join point. -/
@[simp]
theorem smoothRoundedCorner_of_right_le (v w : E) {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) :
    smoothRoundedCorner v w δ t = t • w := by
  rw [smoothRoundedCorner, concaveTruncation_of_right_le (by linarith) ht, concaveTruncation_right]
  simp

/-- Rounding with a scaled parameter is the dilation of the unit-window model. -/
theorem smoothRoundedCorner_rescale (v w : E) {δ : ℝ} (s : ℝ) :
    smoothRoundedCorner v w δ (δ * s) = δ • smoothRoundedCorner v w 1 s := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp [smoothRoundedCorner_eq_add_smoothTransitionIntegral_smul]
  have harg : (δ * s + δ) / (2 * δ) = (s + 1) / (2 * 1) := by
    field_simp [hδ]
  simp only [smoothRoundedCorner_eq_add_smoothTransitionIntegral_smul, harg, smul_add, smul_smul,
    mul_one]
  rw [← mul_assoc δ 2, mul_comm δ 2]

/-- The velocity of the rounding is the convex interpolation between the two ray velocities. -/
theorem hasDerivAt_smoothRoundedCorner (v w : E) {δ : ℝ} (t : ℝ) :
    HasDerivAt (smoothRoundedCorner v w δ)
      ((1 - Real.smoothTransition ((t + δ) / (2 * δ))) • v +
        Real.smoothTransition ((t + δ) / (2 * δ)) • w) t := by
  have h := hasDerivAt_concaveTruncation (-δ) δ t
  unfold smoothRoundedCorner
  simpa only [sub_neg_eq_add, ← two_mul, sub_sub_cancel] using
    (h.smul_const v).fun_add (((hasDerivAt_id' t).fun_sub h).smul_const w)

/-- The velocity of the rounding at any scale. -/
@[simp]
theorem deriv_smoothRoundedCorner (v w : E) {δ : ℝ} (t : ℝ) :
    deriv (smoothRoundedCorner v w δ) t =
      (1 - Real.smoothTransition ((t + δ) / (2 * δ))) • v +
        Real.smoothTransition ((t + δ) / (2 * δ)) • w :=
  (hasDerivAt_smoothRoundedCorner v w t).deriv

/-- The modification stays within the maximum distance of the two join points from the
vertex. -/
theorem norm_smoothRoundedCorner_le (v w : E) {δ t : ℝ} (ht : t ∈ Icc (-δ) δ) :
    ‖smoothRoundedCorner v w δ t‖ ≤ δ * max ‖v‖ ‖w‖ := by
  rcases (neg_le_self_iff.mp (ht.1.trans ht.2)).eq_or_lt with rfl | hδ
  · obtain rfl : t = 0 := by simpa using ht
    simp
  let u := (t + δ) / (2 * δ)
  let k := 2 * δ * smoothTransitionIntegral u
  have hd : 0 < 2 * δ := by positivity
  have hu₀ : 0 ≤ u := div_nonneg (by linarith [ht.1]) hd.le
  have hu₁ : u ≤ 1 := (div_le_iff₀ hd).2 (by linarith [ht.2])
  have hu : 2 * δ * u = t + δ := by
    dsimp [u]
    field_simp [hd.ne']
  have hk₀ : 0 ≤ k := mul_nonneg hd.le (smoothTransitionIntegral_nonneg _)
  have hc : concaveTruncation (-δ) δ t = t - k := by
    rw [concaveTruncation_eq_sub_smoothTransitionIntegral, sub_neg_eq_add, sub_neg_eq_add,
      ← two_mul]
  have hk₁ : t ≤ k := by
    have h := monotone_concaveTruncation (-δ) δ ht.2
    rw [hc, concaveTruncation_right, neg_add_cancel, zero_div] at h
    linarith
  have hk₂ : 2 * k - t ≤ δ := by
    have h : k ≤ 2 * δ * (u / 2) :=
      mul_le_mul_of_nonneg_left (smoothTransitionIntegral_le_div_two ⟨hu₀, hu₁⟩) hd.le
    rw [← mul_div_assoc, hu] at h
    linarith only [h]
  calc
    ‖smoothRoundedCorner v w δ t‖ = ‖(t - k) • v + k • w‖ := by
      rw [smoothRoundedCorner, hc, sub_sub_cancel]
    _ ≤ (k - t) * ‖v‖ + k * ‖w‖ := by
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hk₁),
        abs_of_nonneg hk₀, neg_sub] using norm_add_le ((t - k) • v) (k • w)
    _ ≤ (k - t) * max ‖v‖ ‖w‖ + k * max ‖v‖ ‖w‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hk₁))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hk₀)
    _ = (2 * k - t) * max ‖v‖ ‖w‖ := by ring
    _ ≤ δ * max ‖v‖ ‖w‖ := mul_le_mul_of_nonneg_right hk₂
      ((norm_nonneg v).trans (le_max_left _ _))

/-- At any scale, a nonreversing corner has an injective rounding with nowhere zero
velocity. -/
theorem smoothRoundedCorner_injective_and_deriv_ne_zero {v w : E} (hvw : ¬ SameRay ℝ v (-w))
    {δ : ℝ} :
    Injective (smoothRoundedCorner v w δ) ∧ ∀ t, deriv (smoothRoundedCorner v w δ) t ≠ 0 := by
  obtain ⟨L, hv, hw⟩ := exists_strongDual_pos_of_not_sameRay_neg hvw
  have hpos (t : ℝ) : 0 < L (deriv (smoothRoundedCorner v w δ) t) := by
    rw [deriv_smoothRoundedCorner, map_add, map_smul, map_smul]
    exact convex_Ioi (0 : ℝ) hv hw (sub_nonneg.mpr (Real.smoothTransition.le_one _))
      (Real.smoothTransition.nonneg _) (sub_add_cancel _ _)
  refine ⟨?_, fun t ht ↦ (hpos t).ne' (by simp [ht])⟩
  have hmono : StrictMono (L ∘ smoothRoundedCorner v w δ) := strictMono_of_hasDerivAt_pos
    (fun t ↦ L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_smoothRoundedCorner v w t))
    fun t ↦ by simpa only [deriv_smoothRoundedCorner] using hpos t
  exact hmono.injective.of_comp

end NormedSpace

end TauCeti
