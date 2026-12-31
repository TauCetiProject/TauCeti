/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Analysis.PDE.Kinetic.Langevin.QuadraticPotential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Worked example: values of the friction rate

For the potential `|x|² / 2` on the line at inverse temperature `1`, the generator of the Langevin
dynamics with friction `α` acts on the span of the coordinates `x` and `ω` by the matrix
`!![0, -1; 1, -α]`, with characteristic polynomial `λ² + α λ + 1`. This file evaluates the friction
rate `TauCeti.frictionRate 1 α` at `α = 1`, at the critical friction `α = 2`, where the bound
`TauCeti.frictionRate_le` is an equality, and at `α = 5 / 2` and `α = 10 / 3`.
-/

public section

open Polynomial

namespace TauCeti.Examples.FrictionRate

/-- The characteristic polynomial of the Langevin generator on the span of `x` and `ω`. -/
theorem charpoly_eq (α : ℝ) : (!![0, -1; 1, -α] : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
    X ^ 2 + C α * X + 1 := by
  rw [Matrix.charpoly_fin_two]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]

/-- Below the critical friction the rate is half the friction. -/
example : frictionRate 1 1 = 1 / 2 := frictionRate_of_sq_le (by norm_num)

/-- At the critical friction `α = 2` the rate is `1`, and the bound `frictionRate_le` is
attained. -/
theorem frictionRate_one_two : frictionRate 1 2 = 1 ∧ 5 / 2 * (1 * 2 / (1 + 2 ^ 2)) = (1 : ℝ) :=
  ⟨(frictionRate_of_sq_le (by norm_num)).trans (by norm_num), by norm_num⟩

/-- The friction `α = 5 / 2`, above the critical one, gives the rate `1 / 2`, the same as
`α = 1`. -/
theorem frictionRate_one_five_halves : frictionRate 1 (5 / 2) = 1 / 2 := by
  rw [frictionRate_def, show (5 / 2 : ℝ) ^ 2 / 4 - 1 = (3 / 4) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- The friction `α = 10 / 3` gives the rate `1 / 3`. -/
theorem frictionRate_one_ten_thirds : frictionRate 1 (10 / 3) = 1 / 3 := by
  rw [frictionRate_def, show (10 / 3 : ℝ) ^ 2 / 4 - 1 = (4 / 3) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

end TauCeti.Examples.FrictionRate
