/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! # Circle integration on continuous boundary functions

`TauCeti.circleIntegralCLM c R` integrates continuous functions on `sphere c |R|` with respect
to `dz`. Its operator norm is at most the circumference `2 * π * |R|`, so uniformly convergent
series of boundary functions can be integrated term by term.

The angular parametrization uses the signed radius `R` as in Mathlib's `circleIntegral`.
For `R = 0` the operator is zero. For any radius, `TauCeti.circleIntegralCLM_eq_circleIntegral`
identifies the result with the circle integral of any function on `ℂ` that agrees with the
boundary data. No continuity away from the circle is required.
-/

public section

open Complex MeasureTheory Metric
open scoped Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem intervalIntegrable_boundary (c : ℂ) (R : ℝ)
    (f : C(sphere c |R|, E)) :
    IntervalIntegrable (fun θ => deriv (circleMap c R) θ •
      f ⟨circleMap c R θ, circleMap_mem_sphere' c R θ⟩) volume 0 (2 * π) := by
  apply Continuous.intervalIntegrable
  simp only [deriv_circleMap]
  fun_prop

/-- Circle integration as a continuous complex linear map on continuous boundary functions.
For an incomplete codomain, this is the zero map, as Mathlib defines its integral to be zero. -/
noncomputable def circleIntegralCLM (c : ℂ) (R : ℝ) : C(sphere c |R|, E) →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ θ in 0..2 * π, deriv (circleMap c R) θ •
        f ⟨circleMap c R θ, circleMap_mem_sphere' c R θ⟩
      map_add' := fun f g => by
        simp only [add_apply, smul_add]
        exact intervalIntegral.integral_add (intervalIntegrable_boundary c R f)
          (intervalIntegrable_boundary c R g)
      map_smul' := fun a f => by
        simp only [smul_apply, RingHom.id_apply, smul_comm _ a]
        exact intervalIntegral.integral_smul a _ }
    (2 * π * |R|) fun f => by
      calc
        _ ≤ |R| * ‖f‖ * |2 * π - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => by
            simp only [norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero,
              norm_I, mul_one]
            exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (abs_nonneg R)
        _ = _ := by rw [sub_zero, abs_of_pos Real.two_pi_pos]; ac_rfl

/-- The boundary integral is the usual integral in the angular parametrization. -/
theorem circleIntegralCLM_apply (c : ℂ) (R : ℝ) (f : C(sphere c |R|, E)) :
    circleIntegralCLM c R f = ∫ θ in 0..2 * π, deriv (circleMap c R) θ •
      f ⟨circleMap c R θ, circleMap_mem_sphere' c R θ⟩ := (rfl)

/-- Any ambient function agreeing with the boundary data has the same circle integral. -/
theorem circleIntegralCLM_eq_circleIntegral (c : ℂ) (R : ℝ)
    (f : C(sphere c |R|, E)) (g : ℂ → E) (hg : ∀ z, f z = g z) :
    circleIntegralCLM c R f = ∮ z in C(c, R), g z := by
  simp only [circleIntegralCLM_apply, hg, circleIntegral]

/-- The operator norm of circle integration is at most the circumference. -/
theorem norm_circleIntegralCLM_le (c : ℂ) (R : ℝ) :
    ‖circleIntegralCLM (E := E) c R‖ ≤ 2 * π * |R| := by
  apply LinearMap.mkContinuous_norm_le
  positivity

/-- Circle integration on a circle of radius zero is the zero operator. -/
@[simp]
theorem circleIntegralCLM_zero_radius (c : ℂ) : circleIntegralCLM (E := E) c 0 = 0 :=
  norm_le_zero_iff.1 (by simpa using norm_circleIntegralCLM_le (E := E) c 0)

end TauCeti
