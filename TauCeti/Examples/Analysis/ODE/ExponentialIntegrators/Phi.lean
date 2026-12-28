/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ExponentialIntegrators.Phi
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Values of the phi-functions

At the real argument `1`, `phi 2` takes the value `exp 1 - 2`, between `0.718` and `0.719`.
For a square-zero element `X` of a complete real normed algebra, the series for `phi 1 X`
and `phi 2 X` truncate to `1 + X / 2` and `1 / 2 + X / 6`, respectively.
Here division by a positive integer denotes multiplication by its real reciprocal.
-/

public section

namespace TauCeti.Examples.ExponentialIntegrators

open TauCeti.ExponentialIntegrators

/-- At one the second phi-function subtracts both the constant and the linear term of `exp`. -/
theorem phi_two_one : phi 2 (1 : ℝ) = Real.exp 1 - 2 := by
  rw [phi_two_eq_div one_ne_zero]
  ring

/-- The first three decimal places of `phi 2 1`. -/
theorem phi_two_one_mem_Ioo : phi 2 (1 : ℝ) ∈ Set.Ioo 0.718 0.719 := by
  rw [phi_two_one]
  constructor
  · linarith [Real.exp_one_gt_d9]
  · linarith [Real.exp_one_lt_d9]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {X : A}

example (hX : X ^ 2 = 0) : phi 1 X = 1 + (2 : ℝ)⁻¹ • X := by
  norm_num [phi_of_sq_eq_zero 1 hX, Nat.factorial]

example (hX : X ^ 2 = 0) : phi 2 X = (2 : ℝ)⁻¹ • (1 : A) + (6 : ℝ)⁻¹ • X := by
  norm_num [phi_of_sq_eq_zero 2 hX, Nat.factorial]

end TauCeti.Examples.ExponentialIntegrators
