/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Analysis.ODE.LinearMultistep.BDF
public import TauCeti.Analysis.ODE.LinearMultistep.GStability
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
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
* G-stability with `k ≥ 1` steps implies A-stability
  (`TauCeti.LinearMultistepMethod.isAStable_of_isGStableWith`), so the trapezoidal rule and the
  two-step backward differentiation formula are A-stable. The explicit Euler method is not
  A-stable: at `μ = -2` the stability polynomial `ρ - μ σ = X + 1` has the root `-1` on the unit
  circle. The hypothesis `k ≥ 1` is needed: the
  method with `k = 0` and `α = β = 0` is G-stable with the empty matrix, while its leading
  coefficient `α 0 - μ β 0` vanishes for every `μ`, so it is not A-stable.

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

/-- The coefficients `α` of the trapezoidal rule. -/
@[simp]
theorem trapezoid_α : trapezoid.α = ![-1, 1] := (rfl)

/-- The coefficients `β` of the trapezoidal rule. -/
@[simp]
theorem trapezoid_β : trapezoid.β = ![1 / 2, 1 / 2] := (rfl)

/-- The trapezoidal rule satisfies the order conditions up to `2`. -/
theorem trapezoid_orderConditions_two : trapezoid.OrderConditions 2 := by
  refine trapezoid.orderConditions_iff.2 fun q hq ↦ ?_
  interval_cases q <;> norm_num [trapezoid, Fin.sum_univ_succ]

/-- The trapezoidal rule is G-stable with `G = (1)`. -/
theorem trapezoid_isGStableWith_one : trapezoid.IsGStableWith 1 := by
  refine ⟨PosDef.one, fun y ↦ le_of_eq ?_⟩
  simp [trapezoid, Fin.sum_univ_succ]
  ring

/-! ### The two-step backward differentiation formula -/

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
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      rcases hx' with h | h <;> positivity
    simp [bdf2G, dotProduct, mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (9 * x 0 - 20 * x 1)]

/-- The two-step backward differentiation formula is G-stable with `G = (1/2, -1; -1, 5/2)`. -/
theorem bdf_two_isGStableWith : (bdf 2).IsGStableWith bdf2G := by
  rw [bdf_two]
  refine ⟨posDef_bdf2G, fun y ↦ ?_⟩
  simp [bdf2G, Fin.sum_univ_succ]
  nlinarith [sq_nonneg (y 0 - 2 * y 1 + y 2)]

/-! ### The explicit Euler method -/

/-- The explicit Euler method `y (n + 1) - y n = h f n`. -/
noncomputable def explicitEuler : LinearMultistepMethod 1 := ⟨![-1, 1], ![1, 0]⟩

/-- The coefficients `α` of the explicit Euler method. -/
@[simp]
theorem explicitEuler_α : explicitEuler.α = ![-1, 1] := (rfl)

/-- The coefficients `β` of the explicit Euler method. -/
@[simp]
theorem explicitEuler_β : explicitEuler.β = ![1, 0] := (rfl)

/-- The explicit Euler method is not G-stable with any matrix `G`. -/
theorem not_explicitEuler_isGStableWith (G : Matrix (Fin 1) (Fin 1) ℝ) :
    ¬ explicitEuler.IsGStableWith G := by
  intro hG
  have h := hG.sum_mul_sub_le ![0, 1]
  simp [explicitEuler, Fin.sum_univ_succ] at h
  have hpos : 0 < G 0 0 := hG.posDef.diag_pos
  linarith

/-! ### A-stability from G-stability -/

/-- The trapezoidal rule is A-stable, since it is G-stable with `G = (1)`. -/
theorem trapezoid_isAStable : trapezoid.IsAStable :=
  isAStable_of_isGStableWith one_pos trapezoid_isGStableWith_one

-- The two-step backward differentiation formula is A-stable, since it is G-stable with
-- `G = (1/2, -1; -1, 5/2)`. Without G-stability this is `TauCeti.isAStable_bdf_two`.
example : (bdf 2).IsAStable :=
  isAStable_of_isGStableWith two_pos bdf_two_isGStableWith

/-- The explicit Euler method is not A-stable: at `μ = -2` the root `-1` of `ρ - μ σ` lies on the
unit circle. -/
theorem not_explicitEuler_isAStable : ¬ explicitEuler.IsAStable := fun h ↦ by
  have hroot := ((mem_stabilityRegion_iff _).mp ((isAStable_iff _).mp h (-2) (by norm_num))).2 (-1)
  norm_num [aeval_rho, aeval_sigma, explicitEuler, Fin.sum_univ_succ] at hroot

/-- The method with no steps and vanishing coefficients. -/
def zeroMethod : LinearMultistepMethod 0 := ⟨0, 0⟩

/-- The method with no steps and vanishing coefficients is G-stable with the empty matrix. -/
theorem zeroMethod_isGStableWith (G : Matrix (Fin 0) (Fin 0) ℝ) : zeroMethod.IsGStableWith G :=
  ⟨PosDef.of_dotProduct_mulVec_pos (Subsingleton.elim _ _) fun x hx ↦
    absurd (Subsingleton.elim x 0) hx, fun y ↦ by simp [zeroMethod]⟩

/-- The method with no steps and vanishing coefficients is not A-stable: its leading coefficient
`α 0 - μ β 0` vanishes at `μ = -1`. -/
theorem not_zeroMethod_isAStable : ¬ zeroMethod.IsAStable := fun h ↦
  ((mem_stabilityRegion_iff _).mp ((isAStable_iff _).mp h (-1) (by simp))).1 (by simp [zeroMethod])

end TauCeti.Examples.LinearMultistepMethod
