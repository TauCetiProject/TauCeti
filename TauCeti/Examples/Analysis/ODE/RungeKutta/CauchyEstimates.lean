/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.CauchyEstimates
public import TauCeti.Analysis.ODE.RungeKutta.ExplicitEuler
public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Euler

/-!
# Checks for the Cauchy estimates of Runge–Kutta methods

These examples test `TauCeti.ButcherTableau.exists_rk_taylorCoeff_bound`.

* The explicit Euler method has `κ = 0` and `μ = 1`: its coefficients are `d 1 = f` and `d j = 0`
  for `j ≥ 2`, and there is no restriction on the step.
* The implicit Euler method has `κ = μ = 1`. For the field `f u = u` on the ball of radius `2`
  about `0`, with `R = 1` and `M = 2`, the condition on the step is `|h| 4 < 1`.
* The condition on the step cannot be dropped: at `h = 1` the stage equation `g = y + h g` of the
  implicit Euler method has no solution for `y ≠ 0`.
* The hypothesis `0 ≤ κ` cannot be dropped: it is not implied by the bounds on the row sums when
  there is no stage, and the bounds on the coefficients then fail for `κ = -1`.
* The hypothesis `0 < R` cannot be dropped: for `R = 0` the condition on the step is empty, but a
  nonzero step moves the stage of the implicit Euler method away from `y`.
-/

public section

open Metric

namespace TauCeti.Examples.ButcherTableau

open TauCeti TauCeti.ButcherTableau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- For the explicit Euler method `d 1 = f` and `d j = 0` for `j ≥ 2`, for every step. -/
example [CompleteSpace E] {f : E → E} {y₀ : E} {R M : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball y₀ (2 * R))) (hfM : ∀ y ∈ ball y₀ (2 * R), ‖f y‖ ≤ M) :
    ∃ d : ℕ → E → E, (∀ y ∈ closedBall y₀ R, d 1 y = f y) ∧
      (∀ j, 2 ≤ j → ∀ y ∈ closedBall y₀ R, d j y = 0) ∧
      ∀ y ∈ closedBall y₀ R, ∀ h : ℂ, HasSum (fun j : ℕ ↦ h ^ (j + 1) • d (j + 1) y) (h • f y) := by
  obtain ⟨d, -, hd, hd₁, hstep⟩ := exists_rk_taylorCoeff_bound explicitEuler (κ := 0) (μ := 1)
    hR le_rfl (by simp) (by simp) hf hfM
  refine ⟨d, fun y hy ↦ by simpa using hd₁ y hy, fun j hj y hy ↦ ?_, fun y hy h ↦ ?_⟩
  · have h := hd j (by omega) y hy
    rwa [mul_zero, zero_mul, zero_div, zero_pow (by omega), mul_zero, norm_le_zero_iff] at h
  · simpa using (hstep y hy h (by simp)).2 (fun _ ↦ y)
      fun i ↦ ⟨by simpa using (half_pos hR).le, by simp⟩

/-- For the implicit Euler method on `f u = u`, with `R = 1` and `M = 2`, the stage equation has
exactly one solution within `1 / 2` of `y` when `‖y‖ ≤ 1` and `‖h‖ < 1 / 4`. -/
example {y h : ℂ} (hy : ‖y‖ ≤ 1) (hh : ‖h‖ < 1 / 4) :
    ∃! g : Fin 1 → ℂ, ∀ i, ‖g i - y‖ ≤ 1 / 2 ∧ g i = y + h * g i := by
  obtain ⟨d, -, -, -, hstep⟩ := exists_rk_taylorCoeff_bound implicitEuler (f := fun u : ℂ ↦ u)
    (y₀ := 0) (R := 1) (M := 2) one_pos zero_le_one implicitEuler_sum_abs_A_le
    (by simp : ∑ i, |implicitEuler.b i| ≤ 1) differentiableOn_id
    fun u hu ↦ by simpa using (mem_ball_zero_iff.mp hu).le
  simpa [Fin.forall_fin_one] using
    (hstep y (by simpa using hy) h (by norm_num; linarith)).1

/-- At `h = 1` the stage equation `g = y + h g` of the implicit Euler method on `f u = u` has no
solution for `y ≠ 0`, so the condition on the step cannot be dropped. -/
example {y : ℂ} (hy : y ≠ 0) :
    ¬ ∃ g : Fin 1 → ℂ, ∀ i, g i = y + (1 : ℂ) • ∑ j, (implicitEuler.A i j : ℂ) • g j := by
  rintro ⟨g, hg⟩
  simpa [hy] using hg 0

/-- Without `0 ≤ κ` the bound on the coefficients can fail: a tableau without stages satisfies the
bounds on the row sums for `κ = -1`, and then the bound on `d 2` is negative. -/
example (T : ButcherTableau 0) : (∀ i, ∑ j, |T.A i j| ≤ (-1 : ℝ)) ∧
    ¬ ∃ d : ℕ → ℂ → ℂ, ∀ j, 1 ≤ j → ∀ y ∈ closedBall (0 : ℂ) 1,
      ‖d j y‖ ≤ 1 * 1 * (2 * (-1 : ℝ) * 1 / 1) ^ (j - 1) := by
  refine ⟨fun i ↦ i.elim0, fun ⟨d, hd⟩ ↦ ?_⟩
  have h := (norm_nonneg _).trans (hd 2 one_le_two 0 (mem_closedBall_self zero_le_one))
  norm_num at h

/-- For `R = 0` the condition on the step always holds, but at `h = 1` the stage of the implicit
Euler method on `f u = 1` is not at distance `0` from the point `0`. -/
example : ‖(1 : ℂ)‖ * (2 * 1 * 1 / (0 : ℝ)) < 1 ∧ ¬ ∃ g : Fin 1 → ℂ, ∀ i,
    ‖g i - 0‖ ≤ (0 : ℝ) / 2 ∧ g i = 0 + (1 : ℂ) • ∑ j, (implicitEuler.A i j : ℂ) • (1 : ℂ) := by
  refine ⟨by simp, fun ⟨g, hg⟩ ↦ ?_⟩
  have h := hg 0
  rw [zero_div, sub_zero, norm_le_zero_iff] at h
  simpa [h.1] using h.2

end TauCeti.Examples.ButcherTableau
