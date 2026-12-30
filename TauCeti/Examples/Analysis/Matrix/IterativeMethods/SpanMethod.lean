/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.SpanMethod
public import TauCeti.Analysis.Optimization.HeavyBall
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Optimization.SpanMethod.Momentum
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# First-order methods on a quadratic function with spectrum `{1, 9}`

For `A = diag(1, 9)` and `b = (1, 1)`, minimize `f y = ⟪A y, y⟫ / 2 - ⟪b, y⟫` from the origin. The
minimizer is `(1, 1/9)`, and the squared energy norm of the initial error is `10/9`.

* The first conjugate gradient iterate is `(1/5, 1/5)`, with squared energy error `32/45`. So it
  reduces the energy norm of the error by the factor `4/5`, which is `1/T_1(5/4)`, the Chebyshev
  factor of the interval `[1, 9]`.
* Hence no span method reduces the energy norm of the error by more than this factor in one step.
* The first step of the heavy-ball method with Polyak's step size `4/(√9 + √1)² = 1/4` goes to
  `(1/4, 1/4)`. Its squared energy error is `53/72`, larger than `32/45`, and its squared Euclidean
  error is `377/656` times the initial one.
-/

public section

open Matrix WithLp
open scoped ComplexOrder Gradient InnerProductSpace

namespace TauCeti.Examples.SpanMethod

/-- The quadratic function `y ↦ ⟪A y, y⟫ / 2 - ⟪b, y⟫` for `A = diag(1, 9)` and `b = (1, 1)`. -/
noncomputable def quadratic (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪toEuclideanCLM (𝕜 := ℝ) (diagonal ![1, 9]) y, y⟫_ℝ / 2 - ⟪toLp 2 ![1, 1], y⟫_ℝ

/-- The defining formula of the quadratic function. -/
theorem quadratic_apply (y : EuclideanSpace ℝ (Fin 2)) : quadratic y =
    ⟪toEuclideanCLM (𝕜 := ℝ) (diagonal ![1, 9]) y, y⟫_ℝ / 2 - ⟪toLp 2 ![1, 1], y⟫_ℝ :=
  (rfl)

/-- The gradient of the quadratic function is `A y - b`. -/
theorem gradient_quadratic (y : EuclideanSpace ℝ (Fin 2)) :
    ∇ quadratic y = toEuclideanCLM (𝕜 := ℝ) (diagonal ![1, 9]) y - toLp 2 ![1, 1] := by
  rw [funext quadratic_apply,
    LinearMap.IsSymmetric.gradient_inner_apply_self_div_two_sub_inner
      (isSymmetric_toEuclideanCLM_diagonal _)]

/-- `diag(1, 9)` is positive definite. -/
theorem posDef_diagonal : (diagonal ![(1 : ℝ), 9]).PosDef :=
  posDef_diagonal_iff.2 fun i ↦ by fin_cases i <;> norm_num

/-- The solution of `diag(1, 9) x = (1, 1)` is `(1, 1/9)`. -/
theorem inv_mulVec : (diagonal ![(1 : ℝ), 9])⁻¹ *ᵥ ![1, 1] = ![1, 1 / 9] := by
  have h : diagonal ![(1 : ℝ), 9] *ᵥ ![1, 1 / 9] = ![1, 1] := by
    ext i
    fin_cases i <;> norm_num [mulVec_diagonal]
  rw [← h, nonsing_inv_mulVec_mulVec ((isUnit_iff_isUnit_det _).1 posDef_diagonal.isUnit)]

/-- The energy norm of `diag(1, 9)` is `√(u₀² + 9 u₁²)`. -/
theorem energyNorm_eq (u v : ℝ) :
    energyNorm (diagonal ![(1 : ℝ), 9]) ![u, v] = √(u ^ 2 + 9 * v ^ 2) := by
  rw [energyNorm_def]
  congr 1
  simp [dotProduct, Fin.sum_univ_two, mulVec_diagonal]
  ring

/-- The first conjugate gradient iterate is `(1/5, 1/5)`. -/
theorem isCGIterate_one : IsCGIterate (diagonal ![(1 : ℝ), 9]) ![1, 1] 0 1 ![1 / 5, 1 / 5] := by
  rw [isCGIterate_iff posDef_diagonal, mulVec_zero, sub_zero, sub_zero, krylov_one]
  refine ⟨Submodule.mem_span_singleton.2 ⟨1 / 5, by simp⟩, fun v hv ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  simp [dotProduct, Fin.sum_univ_two, mulVec_diagonal]
  ring

/-- The squared energy norm of the error of the origin is `10/9`. -/
theorem energyNorm_zero_sub :
    energyNorm (diagonal ![(1 : ℝ), 9]) (0 - ![(1 : ℝ), 1 / 9]) = √(10 / 9) := by
  rw [zero_sub, energyNorm_neg, energyNorm_eq]
  norm_num

/-- The squared energy norm of the error of the first conjugate gradient iterate is `32/45`. -/
theorem energyNorm_one_sub :
    energyNorm (diagonal ![(1 : ℝ), 9]) (![1 / 5, 1 / 5] - ![1, 1 / 9]) = √(32 / 45) := by
  rw [show ![(1 : ℝ) / 5, 1 / 5] - ![1, 1 / 9] = ![-(4 / 5), 4 / 45] by
    ext i; fin_cases i <;> norm_num, energyNorm_eq]
  norm_num

/-- No span method started at the origin reduces the energy norm of the error by more than the
factor `4/5` in its first step. -/
theorem four_fifths_mul_energyNorm_le {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsSpanFirstOrder quadratic x) (hx0 : x 0 = 0) :
    4 / 5 * energyNorm (diagonal ![1, 9]) (0 - ![(1 : ℝ), 1 / 9]) ≤
      energyNorm (diagonal ![1, 9]) (ofLp (x 1) - ![1, 1 / 9]) := by
  have h := (isCGIterate_one.isLeast_energyNorm_sub_isSpanFirstOrder posDef_diagonal
    gradient_quadratic).2 ⟨x, hx, by simp [hx0], rfl⟩
  rw [inv_mulVec, energyNorm_one_sub] at h
  refine le_of_eq_of_le ?_ h
  rw [energyNorm_zero_sub, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5),
    ← Real.sqrt_mul (sq_nonneg _)]
  norm_num

/-- The first heavy-ball iterate with Polyak's parameters `α = 1/4`, `β = 1/4` for the interval
`[1, 9]` is `(1/4, 1/4)`. -/
theorem heavyBall_one_eq : heavyBall quadratic (1 / 4) (1 / 4) 0 1 = toLp 2 ![1 / 4, 1 / 4] := by
  rw [heavyBall_one, gradientStep_def, gradient_quadratic]
  ext i
  fin_cases i <;> simp

/-- The first heavy-ball step from the origin multiplies the squared Euclidean norm of the error by
`377/656`. -/
theorem norm_heavyBall_one_sub_sq :
    ‖heavyBall quadratic (1 / 4) (1 / 4) 0 1 - toLp 2 ![1, 1 / 9]‖ ^ 2 =
      377 / 656 * ‖(0 : EuclideanSpace ℝ (Fin 2)) - toLp 2 ![1, 1 / 9]‖ ^ 2 := by
  rw [heavyBall_one_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_two]
  norm_num

/-- The squared energy norm of the error of the first heavy-ball iterate is `53/72`. -/
theorem energyNorm_heavyBall_one_sub :
    energyNorm (diagonal ![(1 : ℝ), 9])
      (ofLp (heavyBall quadratic (1 / 4) (1 / 4) 0 1) - ![1, 1 / 9]) = √(53 / 72) := by
  rw [heavyBall_one_eq, show ofLp (toLp 2 ![(1 : ℝ) / 4, 1 / 4]) - ![1, 1 / 9] =
    ![-(3 / 4), 5 / 36] by ext i; fin_cases i <;> norm_num, energyNorm_eq]
  norm_num

/-- The heavy-ball method obeys the bound for span methods in its first step, for all
parameters. -/
theorem four_fifths_mul_energyNorm_le_heavyBall (α β : ℝ) :
    4 / 5 * energyNorm (diagonal ![1, 9]) (0 - ![(1 : ℝ), 1 / 9]) ≤
      energyNorm (diagonal ![1, 9]) (ofLp (heavyBall quadratic α β 0 1) - ![1, 1 / 9]) :=
  four_fifths_mul_energyNorm_le (isSpanFirstOrder_heavyBall quadratic α β 0)
    (heavyBall_zero _ _ _ _)

end TauCeti.Examples.SpanMethod
