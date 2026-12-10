/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Analysis.ODE.LinearMultistep.GStability
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Checks for G-stability of one-leg methods

These examples test `TauCeti.LinearMultistepMethod.IsGStableWith` on standard methods.

* The trapezoidal rule `α = (-1, 1)`, `β = (1/2, 1/2)` is G-stable with `G = (1)`: the two sides
  of the scalar inequality are both `y 1 ^ 2 - y 0 ^ 2`. Its one-leg method is the implicit
  midpoint method.
* The two-step backward differentiation formula `α = (1/2, -2, 3/2)`, `β = (0, 0, 1)` is G-stable
  with `G = (1/2, -1; -1, 5/2)`: the right side minus the left side of the scalar inequality is
  `(y 0 - 2 y 1 + y 2) ^ 2 / 2`, and the quadratic form of `G` is
  `((x 0 - 2 x 1) ^ 2 + x 1 ^ 2) / 2`.
* The explicit Euler method `α = (-1, 1)`, `β = (1, 0)` is not G-stable with any matrix `G`: at
  `y = (0, 1)` the scalar inequality reads `G 0 0 ≤ 0`, while `G 0 0 > 0` for a positive definite
  `G`.

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Section 5, Further Exercises 29 and 30.
-/

public section

namespace TauCeti.Examples.LinearMultistepMethod

open TauCeti TauCeti.LinearMultistepMethod Matrix

/-! ### The trapezoidal rule -/

/-- The trapezoidal rule `y (n + 1) - y n = h (f n + f (n + 1)) / 2`. -/
noncomputable def trapezoid : LinearMultistepMethod 1 := ⟨![-1, 1], ![1 / 2, 1 / 2]⟩

/-- The trapezoidal rule is G-stable with `G = (1)`. -/
theorem trapezoid_isGStableWith_one : trapezoid.IsGStableWith 1 := by
  refine ⟨PosDef.one, fun y ↦ le_of_eq ?_⟩
  simp [trapezoid, Fin.sum_univ_succ]
  ring

/-! ### The two-step backward differentiation formula -/

/-- The two-step backward differentiation formula
`(3 y (n + 2) - 4 y (n + 1) + y n) / 2 = h f (n + 2)`. -/
noncomputable def bdf2 : LinearMultistepMethod 2 := ⟨![1 / 2, -2, 3 / 2], ![0, 0, 1]⟩

/-- The matrix `G = (1/2, -1; -1, 5/2)` of the two-step backward differentiation formula. -/
noncomputable def bdf2G : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, -1; -1, 5 / 2]

/-- The matrix `G = (1/2, -1; -1, 5/2)` is positive definite. -/
theorem posDef_bdf2G : bdf2G.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [bdf2G]
  · have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    simp only [bdf2G, star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Pi.star_apply]
    rcases hx' with h | h
    · nlinarith [sq_nonneg (5 * x 1 - 2 * x 0), sq_pos_of_ne_zero h]
    · nlinarith [sq_nonneg (x 0 - 2 * x 1), sq_pos_of_ne_zero h]

/-- The two-step backward differentiation formula is G-stable with `G = (1/2, -1; -1, 5/2)`. -/
theorem bdf2_isGStableWith : bdf2.IsGStableWith bdf2G := by
  refine ⟨posDef_bdf2G, fun y ↦ ?_⟩
  simp [bdf2, bdf2G, Fin.sum_univ_succ]
  nlinarith [sq_nonneg (y 0 - 2 * y 1 + y 2)]

/-! ### The explicit Euler method -/

/-- The explicit Euler method `y (n + 1) - y n = h f n`. -/
noncomputable def explicitEuler : LinearMultistepMethod 1 := ⟨![-1, 1], ![1, 0]⟩

/-- The explicit Euler method is not G-stable with any matrix `G`. -/
theorem not_explicitEuler_isGStableWith (G : Matrix (Fin 1) (Fin 1) ℝ) :
    ¬ explicitEuler.IsGStableWith G := by
  intro hG
  have h := hG.sum_mul_sub_le ![0, 1]
  simp [explicitEuler, Fin.sum_univ_succ] at h
  have hpos : 0 < G 0 0 := hG.posDef.diag_pos
  linarith

end TauCeti.Examples.LinearMultistepMethod
