/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.StressForm

/-!
# The energy–momentum tensor: checks

* A scalar field on Minkowski space with `∂ₜu = 2`, `|∇ₓu| = 3`, `m = 1` and `u = 4` has energy
  density `T(∂ₜ, ∂ₜ) = (4 + 9 + 16)/2 = 29/2`.
* On `ℝ^{1,1} = ℝ × ℝ`, the future null `X = (1, 1)`, the past null `Y = -X` and `u = x`, so
  `w = grad u = (0, 1)`, give `T(X, Y) = -1 < 0` with `s = 0`: the dominant energy condition
  needs both vectors in the closure of one time cone.
-/

public section

open LinearMap.BilinForm TauCeti

namespace TauCeti.Examples.StressForm

/-- The energy density of a scalar field with `∂ₜu = 2`, `|∇ₓu| = 3`, `m = 1` and `u = 4` is
`29/2`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w : ℝ × E) (h₁ : w.1 = -2)
    (h₂ : ‖w.2‖ = 3) : (minkowskiForm E).stressForm w 4 (1, 0) (1, 0) = 29 / 2 := by
  rw [stressForm_minkowskiForm_one_zero, h₁, h₂]
  norm_num

/-- `X = (1, 1)` is future null and `Y = -X` is past null on `ℝ^{1,1}`. -/
example : (minkowskiForm ℝ).IsNull ((1, 1) : ℝ × ℝ) ∧ (minkowskiForm ℝ).IsNull (-(1, 1) : ℝ × ℝ) ∧
    minkowskiForm ℝ (1, 0) (1, 1) < 0 ∧ 0 < minkowskiForm ℝ (1, 0) (-(1, 1)) := by
  simp [isNull_iff]

/-- For `X = (1, 1)` future null and `Y = -X` past null, `T(X, Y) = -1 < 0`: the dominant energy
condition fails for causal vectors in opposite time cones. -/
example : (minkowskiForm ℝ).stressForm (0, 1) 0 (1, 1) (-(1, 1)) = -1 := by
  simp

end TauCeti.Examples.StressForm
