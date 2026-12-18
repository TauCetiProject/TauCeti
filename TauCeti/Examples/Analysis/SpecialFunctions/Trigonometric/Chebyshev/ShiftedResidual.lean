/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ShiftedResidual

/-!
# Checks for the Chebyshev residual polynomial

These checks pin down the normalisation of `TauCeti.chebyshevResidual`.

* On `[1, 3]` with `k = 1`, `μ = 2`, `T_1(2) = 2` and the residual polynomial is `1 - t/2`.
* On `[1, 3]` with `k = 2`, `T_2(2) = 7` and the residual polynomial is `(2 (2 - t)^2 - 1)/7`. It
  takes the values `1, 1/7, -1/7, 1/7` at `t = 0, 1, 2, 3`.
* For `k = 0` the bound `1/T_0(μ)` is `1`.
* For `α = β` and odd `k` the residual polynomial is `0`.
-/

public section

open Polynomial

namespace TauCeti

/-- On `[1, 3]` with `k = 1` the residual polynomial is `1 - t/2`. -/
example (t : ℝ) : (chebyshevResidual 1 3 1).eval t = 1 - t / 2 := by
  norm_num [Chebyshev.T_one]
  ring

/-- `T_2(2) = 7`. -/
example : (Chebyshev.T ℝ 2).eval 2 = 7 := by
  norm_num [Chebyshev.T_two]

/-- On `[1, 3]` with `k = 2` the residual polynomial is `(2 (2 - t)^2 - 1)/7`. -/
example (t : ℝ) : (chebyshevResidual 1 3 2).eval t = (2 * (2 - t) ^ 2 - 1) / 7 := by
  norm_num [Chebyshev.T_two]
  ring

/-- On `[1, 3]` with `k = 2` the residual polynomial takes the values `1, 1/7, -1/7, 1/7` at
`t = 0, 1, 2, 3`. -/
example : (chebyshevResidual 1 3 2).eval 0 = 1 ∧ (chebyshevResidual 1 3 2).eval 1 = 1 / 7 ∧
    (chebyshevResidual 1 3 2).eval 2 = -1 / 7 ∧ (chebyshevResidual 1 3 2).eval 3 = 1 / 7 := by
  norm_num [Chebyshev.T_two]

/-- For `k = 0` the bound `1/T_0(μ)` is `1`. -/
example (α β : ℝ) : ((Chebyshev.T ℝ (0 : ℕ)).eval ((β + α) / (β - α)))⁻¹ = 1 := by
  simp

/-- For `α = β` and `k = 1` the residual polynomial is `0`. -/
example (α t : ℝ) : (chebyshevResidual α α 1).eval t = 0 := by
  simp [Chebyshev.T_one]

end TauCeti
