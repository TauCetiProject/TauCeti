/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Tangent balls from a quadratic bound

A set whose displacement along a unit vector is locally bounded by the squared distance
times a constant misses balls of prescribed radius on both sides of the base point.
-/

public section

open Metric
open scoped RealInnerProductSpace

namespace TauCeti

/-- If the component of `x - y` along `n` is quadratically small for nearby points `y` of `s`,
then the open ball of radius `R` centered at `x + (σ * R) • n` misses `s` for either sign `σ`,
provided `2 R ≤ r` and `2 R L ≤ 1`. -/
theorem disjoint_ball_of_abs_inner_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {s : Set F} {x n : F} (hn : ‖n‖ = 1) {r L R σ : ℝ}
    (hL : ∀ y ∈ s ∩ ball x r, |⟪n, x - y⟫| ≤ L * ‖x - y‖ ^ 2) (hRr : 2 * R ≤ r)
    (hRL : 2 * R * L ≤ 1) (hσ : |σ| = 1) :
    Disjoint (ball (x + (σ * R) • n) R) s := by
  rw [Set.disjoint_left]
  intro z hz hzs
  have hR : 0 < R := pos_of_mem_ball hz
  have hnR : ‖(σ * R) • n‖ = R := by
    simp [norm_smul, hn, hσ, abs_of_pos hR]
  have hlt : ‖x - z + (σ * R) • n‖ < R := by
    rw [mem_ball, dist_eq_norm] at hz
    rwa [← norm_neg, show -(x - z + (σ * R) • n) = z - (x + (σ * R) • n) by abel]
  have hzx : ‖x - z‖ < r := by
    have h := norm_sub_le (x - z + (σ * R) • n) ((σ * R) • n)
    rw [add_sub_cancel_right, hnR] at h
    linarith
  have hb := hL z ⟨hzs, by rwa [mem_ball, dist_eq_norm, norm_sub_rev]⟩
  -- Expanding `‖(x - z) + σ R n‖² < R²` gives `‖x - z‖² < -2 σ R ⟪n, x - z⟫ ≤ 2 R L ‖x - z‖²`.
  have hexp : ‖x - z + (σ * R) • n‖ ^ 2 = ‖x - z‖ ^ 2 + 2 * (σ * R) * ⟪n, x - z⟫ + R ^ 2 := by
    rw [norm_add_sq_real, hnR, inner_smul_right, real_inner_comm]
    ring
  have hsq : ‖x - z + (σ * R) • n‖ ^ 2 < R ^ 2 := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
  have hσa : -(σ * ⟪n, x - z⟫) ≤ |⟪n, x - z⟫| := by
    simpa only [abs_mul, hσ, one_mul] using neg_le_abs (σ * ⟪n, x - z⟫)
  nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 2 * R)]

end TauCeti
