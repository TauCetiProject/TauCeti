/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Normed.Operator.Mul

/-!
# Plane rotations as matrix exponentials

The rotation `!![cos θ, sin θ; -sin θ, cos θ]` of `SL(2, ℝ)`
(`Matrix.SpecialLinearGroup.rotation`) is the exponential of `θ • !![0, 1; -1, 0]`.
-/

public section

open scoped Matrix.Norms.Operator

namespace Matrix.SpecialLinearGroup

/-- **Plane rotations are exponentials**: `exp (θ • !![0, 1; -1, 0])` is the rotation
`!![cos θ, sin θ; -sin θ, cos θ]`. -/
theorem exp_smul_eq_coe_rotation (θ : ℝ) :
    NormedSpace.exp (θ • !![0, 1; -1, 0]) = (rotation θ : Matrix (Fin 2) (Fin 2) ℝ) := by
  -- Left multiplication by `!![0, 1; -1, 0]` rotates the pair `1`, `!![0, 1; -1, 0]`.
  have h := ContinuousLinearMap.exp_apply_eq_cos_smul_add_sin_smul
    (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ) (θ • !![0, 1; -1, 0]))
    (x := 1) (y := !![0, 1; -1, 0]) (a := θ) (by simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  rw [TauCeti.exp_mulLeft_apply, mul_one] at h
  refine h.trans ?_
  rw [coe_rotation]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end Matrix.SpecialLinearGroup
