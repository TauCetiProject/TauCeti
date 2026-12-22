/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Embedded
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# The Bogacki-Shampine 3(2) embedded pair

`ButcherTableau.bogackiShampine` is the explicit four-stage tableau with nodes
`(0, 1/2, 3/4, 1)` and weights `(2/9, 1/3, 4/9, 0)`. `bogackiShampinePair` uses its stages
with the lower weights `(7/24, 1/4, 1/3, 1/8)`.

## Main statements

* `bogackiShampinePair_highOutput_sub_lowOutput`: the difference of the two outputs, with the
  weight differences `(-5/72, 1/12, 1/9, -1/8)`.
* `bogackiShampinePair_stages_three`: the fourth stage evaluates the field at the end of the
  step and at the higher output.

## References

* P. Bogacki and L. F. Shampine, *A 3(2) pair of Runge-Kutta formulas*, Applied Mathematics
  Letters 2 (1989), 321-325.
-/

public section

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace ButcherTableau

/-- The Bogacki-Shampine four-stage explicit Runge-Kutta tableau with weights
`(2/9, 1/3, 4/9, 0)`. -/
noncomputable def bogackiShampine : ButcherTableau 4 :=
  { A := !![0, 0, 0, 0; 1 / 2, 0, 0, 0; 0, 3 / 4, 0, 0; 2 / 9, 1 / 3, 4 / 9, 0],
    b := ![2 / 9, 1 / 3, 4 / 9, 0], c := ![0, 1 / 2, 3 / 4, 1] }

/-- The stage matrix of the `bogackiShampine` tableau. -/
@[simp]
theorem bogackiShampine_A :
    bogackiShampine.A = !![0, 0, 0, 0; 1 / 2, 0, 0, 0; 0, 3 / 4, 0, 0; 2 / 9, 1 / 3, 4 / 9, 0] :=
  (rfl)

/-- The weights of the `bogackiShampine` tableau. -/
@[simp]
theorem bogackiShampine_b : bogackiShampine.b = ![2 / 9, 1 / 3, 4 / 9, 0] := (rfl)

/-- The stage nodes of the `bogackiShampine` tableau. -/
@[simp]
theorem bogackiShampine_c : bogackiShampine.c = ![0, 1 / 2, 3 / 4, 1] := (rfl)

/-- The last row of the stage matrix of the `bogackiShampine` tableau is its weight vector. -/
theorem bogackiShampine_A_three : bogackiShampine.A 3 = bogackiShampine.b := by
  funext j
  fin_cases j <;> simp

/-- The `bogackiShampine` tableau is explicit. -/
theorem bogackiShampine_isExplicit : bogackiShampine.IsExplicit :=
  isExplicit_iff.mpr (by simp [Fin.forall_fin_succ])

end ButcherTableau

/-- The Bogacki-Shampine 3(2) embedded pair: the `bogackiShampine` stages with weights
`(2/9, 1/3, 4/9, 0)` for the higher output and weights `(7/24, 1/4, 1/3, 1/8)` for the lower
output. -/
noncomputable def bogackiShampinePair : EmbeddedPair 4 where
  supplier := ButcherTableau.bogackiShampine
  isExplicit := ButcherTableau.bogackiShampine_isExplicit
  lowerWeights := ![7 / 24, 1 / 4, 1 / 3, 1 / 8]

/-- The tableau supplying the higher weights and shared stages of `bogackiShampinePair` is
`bogackiShampine`. -/
@[simp]
theorem bogackiShampinePair_supplier :
    bogackiShampinePair.supplier = ButcherTableau.bogackiShampine := (rfl)

/-- The lower weights of `bogackiShampinePair`. -/
@[simp]
theorem bogackiShampinePair_lowerWeights :
    bogackiShampinePair.lowerWeights = ![7 / 24, 1 / 4, 1 / 3, 1 / 8] := (rfl)

/-- For `bogackiShampinePair`, the higher output minus the lower output is the step size times
the stage sum with the weights `(-5/72, 1/12, 1/9, -1/8)`. -/
theorem bogackiShampinePair_highOutput_sub_lowOutput (f : ℝ → E → E) (t : ℝ) (u : E)
    (h : ℝ) :
    bogackiShampinePair.highOutput f t u h - bogackiShampinePair.lowOutput f t u h =
      h • ((-5 / 72 : ℝ) • bogackiShampinePair.supplier.stages f t u h 0 +
        (1 / 12 : ℝ) • bogackiShampinePair.supplier.stages f t u h 1 +
        (1 / 9 : ℝ) • bogackiShampinePair.supplier.stages f t u h 2 +
        (-1 / 8 : ℝ) • bogackiShampinePair.supplier.stages f t u h 3) := by
  simp only [EmbeddedPair.highOutput_sub_lowOutput, Fin.sum_univ_four,
    bogackiShampinePair_supplier, ButcherTableau.bogackiShampine_b,
    bogackiShampinePair_lowerWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  module

/-- The fourth stage of `bogackiShampinePair` evaluates the field at the end `t + h` of the step
and at the higher output. -/
theorem bogackiShampinePair_stages_three (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    bogackiShampinePair.supplier.stages f t u h 3 =
      f (t + h) (bogackiShampinePair.highOutput f t u h) := by
  rw [ButcherTableau.stages_apply_of_isExplicit bogackiShampinePair.isExplicit,
    ← bogackiShampinePair.isExplicit.sum_eq_sum_Iio, bogackiShampinePair_supplier,
    ButcherTableau.bogackiShampine_A_three, EmbeddedPair.highOutput_eq,
    ButcherTableau.increment_def]
  congr 1
  simp

end TauCeti
