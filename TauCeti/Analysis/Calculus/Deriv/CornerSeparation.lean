/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ayush Khaitan, Riccardo Brasca
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.Ray
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation of arcs at a corner

A corner with initial velocities on distinct rays has a quantitative separation estimate for
its two outgoing arcs. The estimate follows from compactness of the normalized nonnegative
coefficients and the first-order approximations of the arcs.
-/

public section

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem pos_of_not_sameRay {v₁ v₂ : E} (h : ¬ SameRay ℝ v₁ v₂) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < ‖t • v₁ - (1 - t) • v₂‖ := by
  refine norm_pos_iff.2 fun h0 ↦ h ?_
  rw [sub_eq_zero] at h0
  rcases eq_or_lt_of_le ht.1 with h1 | h1
  · rw [← h1, zero_smul, sub_zero, one_smul] at h0
    rw [← h0]
    exact SameRay.zero_right _
  · have hv : v₁ = ((1 - t) / t) • v₂ := by
      rw [div_eq_inv_mul, mul_smul, ← h0, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
    rw [hv]
    exact SameRay.sameRay_nonneg_smul_left _ (div_nonneg (by linarith [ht.2]) h1.le)

/-- The difference of nonnegative multiples of vectors on distinct rays has norm bounded
below by a positive constant times the sum of the coefficients. -/
theorem exists_mul_add_le_norm_sub_of_not_sameRay {v₁ v₂ : E} (h : ¬ SameRay ℝ v₁ v₂) :
    ∃ m > 0, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → m * (a + b) ≤ ‖a • v₁ - b • v₂‖ := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (f := fun t : ℝ ↦ ‖t • v₁ - (1 - t) • v₂‖) (by fun_prop)
  refine ⟨_, pos_of_not_sameRay h ht₀, fun a b ha hb ↦ ?_⟩
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab | hab
  · rw [← hab, mul_zero]
    exact norm_nonneg _
  have ht : a / (a + b) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha hab.le, (div_le_one hab).2 (by linarith)⟩
  have h1 : 1 - a / (a + b) = b / (a + b) := by
    field_simp
    ring
  have heq : a • v₁ - b • v₂ = (a + b) • ((a / (a + b)) • v₁ - (1 - a / (a + b)) • v₂) := by
    rw [h1, smul_sub, smul_smul, smul_smul, mul_div_cancel₀ _ hab.ne',
      mul_div_cancel₀ _ hab.ne']
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hab]
  exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (hmin ht) hab.le)

/-- Near a common starting point, the sum of the displacements along two arcs is bounded by
a constant times the distance between their endpoints if their initial velocities are on
distinct rays. The arcs are translated to have the same starting point, and only the right
derivatives at zero are needed. -/
theorem HasDerivWithinAt.exists_transversal_of_not_sameRay {γ₁ γ₂ : ℝ → E} {v₁ v₂ : E}
    (h₁ : HasDerivWithinAt γ₁ v₁ (Ici 0) 0) (h₂ : HasDerivWithinAt γ₂ v₂ (Ici 0) 0)
    (hns : ¬ SameRay ℝ v₁ v₂) :
    ∃ δ > 0, ∃ C > 0, ∀ s ∈ Icc 0 δ, ∀ t ∈ Icc 0 δ,
      ‖γ₁ s - γ₁ 0‖ + ‖γ₂ t - γ₂ 0‖ ≤ C * ‖(γ₁ s - γ₁ 0) - (γ₂ t - γ₂ 0)‖ := by
  obtain ⟨m, hm, hmv⟩ := exists_mul_add_le_norm_sub_of_not_sameRay hns
  have h₁b : ∀ᶠ s in 𝓝 0, s ∈ Ici 0 → ‖γ₁ s - γ₁ 0 - s • v₁‖ ≤ (m / 2) * |s| :=
    eventually_nhdsWithin_iff.mp <| by
      simpa only [sub_zero, Real.norm_eq_abs] using h₁.isLittleO.bound (half_pos hm)
  have h₂b : ∀ᶠ t in 𝓝 0, t ∈ Ici 0 → ‖γ₂ t - γ₂ 0 - t • v₂‖ ≤ (m / 2) * |t| :=
    eventually_nhdsWithin_iff.mp <| by
      simpa only [sub_zero, Real.norm_eq_abs] using h₂.isLittleO.bound (half_pos hm)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (h₁b.and h₂b)
  let C₀ := ‖v₁‖ + ‖v₂‖ + m
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨r / 2, half_pos hr, 2 * C₀ / m, by positivity, fun s hs t ht ↦ ?_⟩
  have hs' : s ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2]
  have ht' : t ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  have e₁ := (hball hs').1 hs.1
  have e₂ := (hball ht').2 ht.1
  rw [abs_of_nonneg hs.1] at e₁
  rw [abs_of_nonneg ht.1] at e₂
  have hv := hmv s t hs.1 ht.1
  have hsplit : (γ₁ s - γ₁ 0) - (γ₂ t - γ₂ 0) = (s • v₁ - t • v₂) +
      ((γ₁ s - γ₁ 0 - s • v₁) - (γ₂ t - γ₂ 0 - t • v₂)) := by
    abel
  have hlow : m / 2 * (s + t) ≤ ‖(γ₁ s - γ₁ 0) - (γ₂ t - γ₂ 0)‖ := by
    rw [hsplit]
    have h := norm_sub_norm_le (s • v₁ - t • v₂)
      (-((γ₁ s - γ₁ 0 - s • v₁) - (γ₂ t - γ₂ 0 - t • v₂)))
    rw [sub_neg_eq_add, norm_neg] at h
    have he := norm_sub_le (γ₁ s - γ₁ 0 - s • v₁) (γ₂ t - γ₂ 0 - t • v₂)
    linarith
  have hup₁ : ‖γ₁ s - γ₁ 0‖ ≤ C₀ * s := by
    have h := norm_le_insert' (γ₁ s - γ₁ 0) (s • v₁)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at h
    nlinarith [norm_nonneg v₂, hs.1]
  have hup₂ : ‖γ₂ t - γ₂ 0‖ ≤ C₀ * t := by
    have h := norm_le_insert' (γ₂ t - γ₂ 0) (t • v₂)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
    nlinarith [norm_nonneg v₁, ht.1]
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  nlinarith
