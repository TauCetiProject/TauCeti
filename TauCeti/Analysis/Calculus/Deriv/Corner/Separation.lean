/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ayush Khaitan, Riccardo Brasca
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Normed.Module.Ray
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Separation of arcs at a corner

For two outgoing arcs with initial velocities on distinct rays, the sum of the lengths of
short secants from their starting points is bounded by a constant times the distance between
their endpoints, after translating both starting points to a common origin. In particular,
the two arcs cannot meet again near the corner away from their starting points. The bound
also controls perturbation errors measured relative to those secant lengths when rounding
a corner while preserving embeddedness.

Adapted from Ayush Khaitan's Meeks–Yau corner formalization.
-/

public section

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_arc_bounds {γ : ℝ → E} {v : E} {x ε : ℝ}
    (h : HasDerivWithinAt γ v (Ici x) x) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc x (x + δ),
      ‖γ s - γ x - (s - x) • v‖ ≤ ε * (s - x) ∧
      ‖γ s - γ x‖ ≤ (‖v‖ + ε) * (s - x) := by
  obtain ⟨u, hu, hb⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (h.isLittleO.bound hε)
  refine ⟨u - x, sub_pos.2 hu, fun s hs ↦ ?_⟩
  have hsx : 0 ≤ s - x := sub_nonneg.2 hs.1
  have he : ‖γ s - γ x - (s - x) • v‖ ≤ ε * ‖s - x‖ :=
    hb ⟨hs.1, by simpa using hs.2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg hsx] at he
  refine ⟨he, ?_⟩
  have hn := norm_le_insert' (γ s - γ x) ((s - x) • v)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsx] at hn
  nlinarith

/-- Near their starting parameters, the sum of the displacements along two arcs is bounded by
a constant times the distance between their endpoints if their initial velocities are on
distinct rays. The arcs are translated to have the same starting point, and only the right
derivatives at the starting parameters are needed. -/
theorem HasDerivWithinAt.exists_norm_add_norm_le_mul_norm_sub_of_not_sameRay
    {γ₁ γ₂ : ℝ → E} {v₁ v₂ : E} {x₁ x₂ : ℝ}
    (h₁ : HasDerivWithinAt γ₁ v₁ (Ici x₁) x₁) (h₂ : HasDerivWithinAt γ₂ v₂ (Ici x₂) x₂)
    (hns : ¬ SameRay ℝ v₁ v₂) :
    ∃ δ > 0, ∃ C > 0, ∀ s ∈ Icc x₁ (x₁ + δ), ∀ t ∈ Icc x₂ (x₂ + δ),
      ‖γ₁ s - γ₁ x₁‖ + ‖γ₂ t - γ₂ x₂‖ ≤
        C * ‖(γ₁ s - γ₁ x₁) - (γ₂ t - γ₂ x₂)‖ := by
  obtain ⟨m, hm, hmv⟩ := TauCeti.exists_mul_add_le_norm_sub_of_not_sameRay hns
  obtain ⟨δ₁, hδ₁, hb₁⟩ := exists_arc_bounds h₁ (half_pos hm)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := exists_arc_bounds h₂ (half_pos hm)
  let C₀ := ‖v₁‖ + ‖v₂‖ + m
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, 2 * C₀ / m, by positivity, fun s hs t ht ↦ ?_⟩
  obtain ⟨e₁, u₁⟩ := hb₁ s ⟨hs.1, by linarith [hs.2, min_le_left δ₁ δ₂]⟩
  obtain ⟨e₂, u₂⟩ := hb₂ t ⟨ht.1, by linarith [ht.2, min_le_right δ₁ δ₂]⟩
  have hv := hmv (s - x₁) (t - x₂) (sub_nonneg.2 hs.1) (sub_nonneg.2 ht.1)
  have hlow : m / 2 * ((s - x₁) + (t - x₂)) ≤
      ‖(γ₁ s - γ₁ x₁) - (γ₂ t - γ₂ x₂)‖ := by
    have hd := dist_triangle4_left (γ₁ s - γ₁ x₁) (γ₂ t - γ₂ x₂)
      ((s - x₁) • v₁) ((t - x₂) • v₂)
    simp only [dist_eq_norm] at hd
    linarith
  have hup : ‖γ₁ s - γ₁ x₁‖ + ‖γ₂ t - γ₂ x₂‖ ≤ C₀ * ((s - x₁) + (t - x₂)) := by
    dsimp only [C₀]
    nlinarith [norm_nonneg v₁, norm_nonneg v₂, sub_nonneg.2 hs.1, sub_nonneg.2 ht.1]
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  nlinarith
