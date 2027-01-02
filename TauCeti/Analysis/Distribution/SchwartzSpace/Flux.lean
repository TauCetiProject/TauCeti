/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Decay of the flux of a Schwartz vector field

A Schwartz seminorm controls the normal integral against any finite angular measure.
One extra power of the radius gives decay, including for the area-weighted flux.
The bound is uniform for centres staying a fixed fraction of the radius away from the
boundary of the ball of admissible centres. No continuity in the radius is needed.
-/

public section

open MeasureTheory Metric Set Filter Topology Module
open scoped RealInnerProductSpace

namespace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  (V : 𝓢(E, E)) (ν : Measure (sphere (0 : E) 1)) [IsFiniteMeasure ν]

/-- If `‖z‖ + δ * ‖r‖ ≤ ‖r‖` with `δ > 0`, the absolute value of the integral of
`r ^ k * ⟪V (z + r • u), u⟫` is bounded by `δ⁻¹ ^ k` times the Schwartz seminorm
of order `(k, 0)` and the mass of the finite angular measure `ν`. -/
theorem norm_pow_mul_integral_sphere_inner_le_of_add_le (k : ℕ) {r : ℝ} {z : E}
    {δ : ℝ} (hδ : 0 < δ) (hz : ‖z‖ + δ * ‖r‖ ≤ ‖r‖) :
    ‖r ^ k * ∫ u : sphere (0 : E) 1, ⟪V (z + r • (u : E)), u⟫ ∂ν‖ ≤
      (δ⁻¹ ^ k * SchwartzMap.seminorm ℝ k 0 V) * ν.real univ := by
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with u
  have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  have hd : ‖r‖ ≤ δ⁻¹ * ‖z + r • (u : E)‖ := by
    rw [le_inv_mul_iff₀ hδ]
    have h := norm_sub_le_norm_add (r • (u : E)) z
    rw [norm_smul, hu, mul_one, add_comm] at h
    linarith
  rw [norm_mul, norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hd k) (norm_inner_le_norm _ _)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [hu, mul_one, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (V.norm_pow_mul_le_seminorm ℝ k _) (by positivity)

/-- For a sphere centred at zero, the absolute value of the integral of
`r ^ k * ⟪V (r • u), u⟫` is at most the Schwartz seminorm of order `(k, 0)`
times the mass of `ν`. -/
theorem norm_pow_mul_integral_sphere_inner_le (k : ℕ) (r : ℝ) :
    ‖r ^ k * ∫ u : sphere (0 : E) 1, ⟪V (r • (u : E)), u⟫ ∂ν‖ ≤
      SchwartzMap.seminorm ℝ k 0 V * ν.real univ := by
  simpa using V.norm_pow_mul_integral_sphere_inner_le_of_add_le ν k
    (z := 0) (r := r) one_pos (by simp)

/-- Rapid decay on expanding spheres with moving centre `z r`, provided
`‖z r‖ ≤ (1 - δ) r` eventually for a fixed `δ > 0`. -/
theorem tendsto_pow_mul_integral_sphere_inner_of_eventually_add_le (k : ℕ) {z : ℝ → E}
    {δ : ℝ} (hδ : 0 < δ) (hz : ∀ᶠ r in atTop, ‖z r‖ + δ * r ≤ r) :
    Tendsto (fun r : ℝ ↦ r ^ k * ∫ u : sphere (0 : E) 1, ⟪V (z r + r • (u : E)), u⟫ ∂ν)
      atTop (𝓝 0) := by
  let C := (δ⁻¹ ^ (k + 1) * SchwartzMap.seminorm ℝ (k + 1) 0 V) * ν.real univ
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0, hz] with r hr h
  rw [id_eq, le_div_iff₀ hr]
  have h' : ‖z r‖ + δ * ‖r‖ ≤ ‖r‖ := by rwa [Real.norm_of_nonneg hr.le]
  simpa only [C, pow_succ, norm_mul, Real.norm_of_nonneg hr.le, mul_right_comm]
    using V.norm_pow_mul_integral_sphere_inner_le_of_add_le ν (k + 1) hδ h'

/-- The integral of `r ^ k * ⟪V (r • u), u⟫` tends to zero as `r` tends to infinity
for every natural number `k`. Taking `k = dim E - 1` includes the surface area factor. -/
theorem tendsto_pow_mul_integral_sphere_inner (k : ℕ) :
    Tendsto (fun r : ℝ ↦ r ^ k * ∫ u : sphere (0 : E) 1, ⟪V (r • (u : E)), u⟫ ∂ν)
      atTop (𝓝 0) := by
  simpa using V.tendsto_pow_mul_integral_sphere_inner_of_eventually_add_le ν k
    (z := fun _ ↦ 0) one_pos (by simp)

end SchwartzMap
