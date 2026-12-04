/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.MeasureTheory.Function.ConditionalExpectation.Linfty.TwoPoint
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Adjoints of other projections onto the constants

On `{0, 1}` with masses `1` and `3` and the trivial σ-algebra, the conditional expectation on `L∞`
is the adjoint of the `L¹` conditional expectation, and its values are constants, the
measurable classes. This is a property of the conditional expectation, not of adjoints of
projections onto the constants: the projection `P g = g 0 • 1` of `L¹` onto the constants has,
for the pairing `∫ φ g`, the adjoint `P⋆ φ = (φ 0 + 3 φ 1) • 1_{{0}}`
(`TauCeti.Examples.integral_mul_projectionZero`), which sends `1` to `(4, 0)`, not a constant
(`TauCeti.Examples.projectionZeroAdjoint_one`), while the conditional expectation of `1` is `1`
(`TauCeti.Examples.condExpLinftyCLM_one_three_bot_one`).

A constant density `c > 0` does not change the conditional expectation: for the masses `c`, `3c`
the expectation of `(a, b)` is again `(a + 3b)/4`
(`TauCeti.Examples.condExpLinftyCLM_const_mul_bot`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.Examples

/-- The projection `g ↦ g 0 • 1` onto the constants. -/
def projectionZero (g : Fin 2 → ℝ) : Fin 2 → ℝ := fun _ ↦ g 0

/-- Its adjoint for the pairing `∫ φ g` against the masses `1`, `3`:
`φ ↦ (φ 0 + 3 φ 1) • 1_{{0}}`. -/
def projectionZeroAdjoint (φ : Fin 2 → ℝ) : Fin 2 → ℝ := ![φ 0 + 3 * φ 1, 0]

/-- **The adjoint identity** `∫ φ (P g) = ∫ (P⋆ φ) g` for the masses `1`, `3`. -/
theorem integral_mul_projectionZero (φ g : Fin 2 → ℝ) :
    ∫ x, φ x * projectionZero g x ∂twoPointMeasure 1 3 =
      ∫ x, projectionZeroAdjoint φ x * g x ∂twoPointMeasure 1 3 := by
  simp only [integral_twoPointMeasure, projectionZero, projectionZeroAdjoint]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

/-- The adjoint of the projection sends `1` to `(4, 0)`. -/
theorem projectionZeroAdjoint_one : projectionZeroAdjoint (fun _ ↦ 1) = ![4, 0] := by
  ext i
  fin_cases i <;> norm_num [projectionZeroAdjoint]

/-- `P⋆ 1` is not a constant, so it is not measurable for the trivial σ-algebra. -/
theorem projectionZeroAdjoint_one_ne_const (c : ℝ) :
    projectionZeroAdjoint (fun _ ↦ 1) ≠ fun _ ↦ c := by
  intro h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  rw [projectionZeroAdjoint_one] at h₀ h₁
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
  linarith

/-- The conditional expectation of `1` for the masses `1`, `3` and the trivial σ-algebra is `1`. -/
theorem condExpLinftyCLM_one_three_bot_one :
    (condExpLinftyCLM ℝ ℝ bot_le (twoPointMeasure 1 3)
        ((MemLp.of_discrete (f := ![1, 1])).toLp _) : Fin 2 → ℝ)
      =ᵐ[twoPointMeasure 1 3] fun _ ↦ 1 := by
  refine (condExpLinftyCLM_one_three_bot 1 1).mono fun _ h ↦ ?_
  rw [h]
  norm_num

/-- **A constant density does not change the expectation**: for the masses `c`, `3c` with
`c > 0` and the trivial σ-algebra, the expectation of `(a, b)` is `(a + 3b)/4`. -/
theorem condExpLinftyCLM_const_mul_bot {c : ℝ≥0} (hc : 0 < c) (a b : ℝ) :
    (condExpLinftyCLM ℝ ℝ bot_le (twoPointMeasure c (3 * c))
        ((MemLp.of_discrete (f := ![a, b])).toLp _) : Fin 2 → ℝ)
      =ᵐ[twoPointMeasure c (3 * c)] fun _ ↦ (a + 3 * b) / 4 := by
  refine (condExpLinftyCLM_twoPoint_bot c (3 * c) a b).mono fun _ h ↦ ?_
  have hc' : (c : ℝ) ≠ 0 := by positivity
  rw [h]
  push_cast
  field_simp
  ring

end TauCeti.Examples
