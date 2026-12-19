/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.BilliardMap

/-!
# The derivative of the exit parameter on the circle: checks

Checks for `TauCeti.ConvexTable.hasDerivAt_exitParam` on the circle `TauCeti.ConvexTable.circle R`
of radius `R`, whose billiard lift is `F(s, δ) = (s + 2Rδ, δ)`: the chord leaving at the angle
`δ` has length `L = 2R sin δ`, so the formula `∂s₁/∂δ = L / sin δ₁` gives
`2R sin δ / sin δ = 2R`, the derivative of `s + 2Rδ`.
-/

public section

noncomputable section

open Set TauCeti ConvexTable

namespace TauCeti.Examples.ConvexTableBilliardMap

variable (R : ℝ) [Fact (0 < 2 * Real.pi * R)]

/-- On the circle, `L / sin δ₁ = 2R sin δ / sin δ = 2R`. -/
theorem chord_div_sin_circle (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    ‖circle R ((circle R).billiardLift (s, δ)).1 - circle R s‖ /
        Real.sin ((circle R).billiardLift (s, δ)).2 = 2 * R := by
  have hR : 0 < R := Real.pos_of_fact_two_pi_mul_pos
  have hsin := Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2
  have hn := StrictConvexBilliardTable.norm_circle_sub (hR := hR) s (s + 2 * R * δ)
  rw [StrictConvexBilliardTable.circle_apply, StrictConvexBilliardTable.circle_apply] at hn
  rw [billiardLift_circle R s hδ, circle_apply, circle_apply, hn,
    show (s + 2 * R * δ - s) / (2 * R) = δ by field_simp; ring, abs_of_pos hsin]
  field_simp

/-- On the circle, `∂s₁/∂δ = 2R`, by the general formula `∂s₁/∂δ = L / sin δ₁`. -/
example (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt ((circle R).exitParam s) (2 * R) δ := by
  simpa only [chord_div_sin_circle R s hδ] using (circle R).hasDerivAt_exitParam (s := s) hδ

end TauCeti.Examples.ConvexTableBilliardMap
