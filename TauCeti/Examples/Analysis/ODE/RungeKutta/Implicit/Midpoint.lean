/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Implicit.Midpoint

/-!
# Checks for the implicit midpoint method on one-sided Lipschitz fields

These examples test `TauCeti.implicitMidpoint_norm_sub_le` on the scalar field `f r u = μ u`, whose
one-sided Lipschitz constant is `μ`.

* The step from `y` is `(1 + h μ / 2) / (1 - h μ / 2) y`, so the bound is attained.
* The bound is false for negative constants: `f r u = -6 u` satisfies the condition with constant
  `-1`, and the step `h = 1` multiplies by `-1/2`, while the bound would have the factor `1/3`.
* It is false for negative steps: `f r u = -u` is dissipative, and the step `h = -1` multiplies by
  `3`, while the bound for a dissipative field has the factor `1`.
-/

public section

namespace TauCeti.Examples.ImplicitMidpoint

open scoped InnerProductSpace

variable {h μ t y y' : ℝ} {k : Fin 1 → ℝ}

/-- The field `u ↦ μ u` satisfies the one-sided Lipschitz condition with any constant `ν ≥ μ`. -/
theorem inner_mul_sub_mul_le {ν : ℝ} (hν : μ ≤ ν) (u v : ℝ) :
    ⟪μ * u - μ * v, u - v⟫_ℝ ≤ ν * ‖u - v‖ ^ 2 := by
  rw [Real.inner_apply, Real.norm_eq_abs, sq_abs, ← mul_sub, mul_assoc, ← sq]
  gcongr

/-- For `μ ≤ 0` the field `u ↦ μ u` is dissipative: it satisfies the one-sided Lipschitz condition
with constant `0`, for which the factor of the bound is `1`. -/
theorem inner_mul_sub_mul_nonpos (hμ : μ ≤ 0) (u v : ℝ) : ⟪μ * u - μ * v, u - v⟫_ℝ ≤ 0 := by
  simpa using inner_mul_sub_mul_le hμ u v

/-- For `h μ ≠ 2` the field `f r u = μ u` has the stage `μ y / (1 - h μ / 2)`. -/
theorem isStage_mul (hhμ : h * μ ≠ 2) (t y : ℝ) :
    implicitMidpoint.IsStage (fun _ u ↦ μ * u) t y h fun _ ↦ μ * y / (1 - h * μ / 2) := by
  have hne : 1 - h * μ / 2 ≠ 0 := fun h0 ↦ hhμ (by linarith)
  rw [implicitMidpoint_isStage_iff, smul_eq_mul, div_eq_iff hne, mul_assoc, add_mul, mul_assoc,
    div_mul_cancel₀ _ hne]
  ring

/-- The implicit midpoint step for `f r u = μ u` multiplies by `(1 + h μ / 2) / (1 - h μ / 2)`. -/
theorem step_mul (hhμ : h * μ ≠ 2) (hk : implicitMidpoint.IsStage (fun _ u ↦ μ * u) t y h k) :
    y + h • ∑ i, implicitMidpoint.b i • k i = (1 + h * μ / 2) / (1 - h * μ / 2) * y := by
  have hk₀ : k 0 = μ * (y + h / 2 * k 0) := implicitMidpoint_isStage_iff.1 hk
  have hne : 1 - h * μ / 2 ≠ 0 := fun h0 ↦ hhμ (by linarith)
  simp only [Fin.sum_univ_one, implicitMidpoint_b, Matrix.cons_val_fin_one, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hne]
  linear_combination h * hk₀

/-- **The bound is attained**: for `f r u = μ u` with `μ ≥ 0`, `h ≥ 0` and `h μ < 2`, equality
holds in `TauCeti.implicitMidpoint_norm_sub_le`. -/
theorem norm_step_mul_sub_eq (hh : 0 ≤ h) (hμ : 0 ≤ μ) (hhμ : h * μ < 2) (t y y' : ℝ) :
    ∃ k k' : Fin 1 → ℝ, implicitMidpoint.IsStage (fun _ u ↦ μ * u) t y h k ∧
      implicitMidpoint.IsStage (fun _ u ↦ μ * u) t y' h k' ∧
      ‖(y + h • ∑ i, implicitMidpoint.b i • k i) - (y' + h • ∑ i, implicitMidpoint.b i • k' i)‖ =
        (1 + h * μ / 2) / (1 - h * μ / 2) * ‖y - y'‖ := by
  have hk := isStage_mul hhμ.ne t y
  have hk' := isStage_mul hhμ.ne t y'
  refine ⟨_, _, hk, hk', ?_⟩
  rw [step_mul hhμ.ne hk, step_mul hhμ.ne hk', ← mul_sub, norm_mul, Real.norm_of_nonneg]
  have := mul_nonneg hh hμ
  exact div_nonneg (by linarith) (by linarith)

/-- **The constant must not be negative**: `f r u = -6 u` satisfies the one-sided Lipschitz
condition with constant `μ = -1`, but for `h = 1` two different steps differ by more than
`(1 + h μ / 2) / (1 - h μ / 2)` times the distance of the initial values. -/
theorem lt_norm_step_sub_of_neg (t : ℝ) (hy : y ≠ y') :
    ∃ k k' : Fin 1 → ℝ, implicitMidpoint.IsStage (fun _ u ↦ -6 * u) t y 1 k ∧
      implicitMidpoint.IsStage (fun _ u ↦ -6 * u) t y' 1 k' ∧
      (1 + 1 * (-1) / 2) / (1 - 1 * (-1) / 2) * ‖y - y'‖ <
        ‖(y + (1 : ℝ) • ∑ i, implicitMidpoint.b i • k i) -
          (y' + (1 : ℝ) • ∑ i, implicitMidpoint.b i • k' i)‖ := by
  have hk := isStage_mul (h := 1) (μ := -6) (by norm_num) t y
  have hk' := isStage_mul (h := 1) (μ := -6) (by norm_num) t y'
  refine ⟨_, _, hk, hk', ?_⟩
  rw [step_mul (by norm_num) hk, step_mul (by norm_num) hk', ← mul_sub, norm_mul]
  refine mul_lt_mul_of_pos_right ?_ (norm_pos_iff.2 (sub_ne_zero.2 hy))
  norm_num

/-- **The step must not be negative**: for the dissipative field `f r u = -u` and `h = -1` the
implicit midpoint step expands distances by the factor `3`. -/
theorem norm_step_neg_sub_eq (t y y' : ℝ) :
    ∃ k k' : Fin 1 → ℝ, implicitMidpoint.IsStage (fun _ u ↦ -1 * u) t y (-1) k ∧
      implicitMidpoint.IsStage (fun _ u ↦ -1 * u) t y' (-1) k' ∧
      ‖(y + (-1 : ℝ) • ∑ i, implicitMidpoint.b i • k i) -
          (y' + (-1 : ℝ) • ∑ i, implicitMidpoint.b i • k' i)‖ = 3 * ‖y - y'‖ := by
  have hk := isStage_mul (h := -1) (μ := -1) (by norm_num) t y
  have hk' := isStage_mul (h := -1) (μ := -1) (by norm_num) t y'
  refine ⟨_, _, hk, hk', ?_⟩
  rw [step_mul (by norm_num) hk, step_mul (by norm_num) hk', ← mul_sub, norm_mul]
  norm_num

end TauCeti.Examples.ImplicitMidpoint
