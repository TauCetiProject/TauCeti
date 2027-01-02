/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Directions of increase of a strictly differentiable function

A real function with a nonzero strict derivative at a point `x` increases along a fixed direction,
with at least unit speed, on a whole neighbourhood of `x`.

## Main results

* `HasStrictFDerivAt.exists_forall_add_le_apply_add_smul`: there is a vector `w` such that
  `φ a + τ ≤ φ (a + τ w)` whenever `a` and `a + τ w`, `τ ≥ 0`, are close to `x`.
-/

public section

open Metric

/-- **Directions of increase.** Let `φ` have the nonzero strict derivative `φ'` at `x`. Then there
is a direction `w` such that near `x` the function `φ` increases with speed at least `1` along
`w`. -/
theorem HasStrictFDerivAt.exists_forall_add_le_apply_add_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {x : E} (hφ : HasStrictFDerivAt φ φ' x)
    (h₀ : φ' ≠ 0) :
    ∃ w : E, ∃ r > 0, ∀ a ∈ ball x r, ∀ τ ≥ 0, a + τ • w ∈ ball x r →
      φ a + τ ≤ φ (a + τ • w) := by
  obtain ⟨u, hu⟩ := ContinuousLinearMap.exists_ne_zero h₀
  obtain ⟨w, hw⟩ : ∃ w, φ' w = 2 :=
    ⟨(2 * (φ' u)⁻¹) • u, by rw [map_smul, smul_eq_mul, inv_mul_cancel_right₀ hu]⟩
  have hε : 0 < (‖w‖ + 1)⁻¹ := by positivity
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hφ.isLittleO.def hε)
  refine ⟨w, r, hr, fun a ha τ hτ hb ↦ ?_⟩
  have h := (abs_le.1 (hball (a + τ • w, a) (ball_prod_same x x r ▸ ⟨hb, ha⟩))).1
  have hle : (‖w‖ + 1)⁻¹ * (τ * ‖w‖) ≤ τ := by
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith
  simp only [add_sub_cancel_left, map_smul, hw, norm_smul, Real.norm_of_nonneg hτ,
    smul_eq_mul] at h
  linarith
