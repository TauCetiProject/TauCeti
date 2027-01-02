/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.ReflectingPath
import TauCeti.Probability.MarkovChain.Examples.LazyCycle.KemenyConstant
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Example: the cycle of length `6` folded onto a path

The symmetric walk on the cycle of length `6` lumps by `x ↦ min x (6 - x)` onto the walk on the path
`0 — 1 — 2 — 3` with reflection at both ends. The transition matrix of the path is computed, the
quotient of the two characteristic polynomials is `X² - 1/4`, and Kemeny's constant drops from
`35 / 6` to `19 / 6`. The drop `8 / 3` is larger than the value `(6 - 4) / 2 = 1` guaranteed by
`ProbabilityTheory.Kernel.IsLumping.trace_fundamentalMatrix_add_le`.
-/

open MeasureTheory Polynomial ProbabilityTheory TauCeti.Probability unitInterval

/-- The fold of the cycle of length `6` lumps the symmetric walk onto the walk on the path. -/
example : (cycleStep 6 half).IsLumping (ZMod.cycleFold 3) (pathStep 3) :=
  -- `2 * 3` reduces to `6`, so `ZMod (2 * 3)` is `ZMod 6` by definition.
  isLumping_cycleStep_pathStep 3

/-- The transition matrix of the walk on the path `0 — 1 — 2 — 3`. -/
example : (pathStep 3).transitionMatrix =
    !![0, 1, 0, 0; 1 / 2, 0, 1 / 2, 0; 0, 1 / 2, 0, 1 / 2; 0, 0, 1, 0] := by
  have h₀ : pathStep 3 0 = Measure.dirac 1 := pathStep_apply_zero 3
  have h₁ : pathStep 3 1 = bernoulliMeasure 2 0 half := by
    rw [pathStep_apply_of_ne (by decide) (by decide), show (1 + 1 : Fin 4) = 2 by decide,
      show (1 - 1 : Fin 4) = 0 by decide]
  have h₂ : pathStep 3 2 = bernoulliMeasure 3 1 half := by
    rw [pathStep_apply_of_ne (by decide) (by decide), show (2 + 1 : Fin 4) = 3 by decide,
      show (2 - 1 : Fin 4) = 1 by decide]
  have h₃ : pathStep 3 3 = Measure.dirac 2 := by
    rw [show (3 : Fin 4) = Fin.last 3 by decide, pathStep_apply_last,
      show Fin.last 3 - 1 = 2 by decide]
  ext x y
  fin_cases x <;> fin_cases y <;>
    norm_num [Kernel.transitionMatrix_apply, h₀, h₁, h₂, h₃, measureReal_bernoulliMeasure_singleton]

/-- The quotient of the characteristic polynomials of the cycle and of the path is `X² - 1/4`. -/
example : (cycleStep 6 half).transitionMatrix.charpoly =
    (pathStep 3).transitionMatrix.charpoly * (X ^ 2 - C (1 / 4)) := by
  have h₁ : Real.cos (Real.pi * (1 : ℕ) / (3 : ℕ)) = 1 / 2 := by simp
  have h₂ : Real.cos (Real.pi * (2 : ℕ) / (3 : ℕ)) = -(1 / 2) := by
    rw [show Real.pi * (2 : ℕ) / (3 : ℕ) = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hIoo : Finset.Ioo 0 3 = {1, 2} := by decide
  -- The lemma is about `cycleStep (2 * 3) half`. Here `2 * 3` reduces to `6`, so `ZMod (2 * 3)` is
  -- `ZMod 6` by definition.
  rw [show (cycleStep 6 half).transitionMatrix.charpoly = _ from
    charpoly_transitionMatrix_cycleStep_eq_pathStep_mul 3, hIoo,
    Finset.prod_pair (by decide), h₁, h₂, show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num]
  simp only [C_neg, C_mul]
  ring

/-- Kemeny's constant of the symmetric walk on the cycle of length `6` is `35 / 6`. -/
example (π : Measure (ZMod 6)) [IsProbabilityMeasure π] :
    ((cycleStep 6 half).fundamentalMatrix π).trace = 35 / 6 := by
  rw [trace_fundamentalMatrix_cycleStep coe_half]
  norm_num

/-- Kemeny's constant of the walk on the path `0 — 1 — 2 — 3` is `19 / 6`. -/
example (π : Measure (Fin 4)) [IsProbabilityMeasure π] :
    ((pathStep 3).fundamentalMatrix π).trace = 19 / 6 := by
  rw [trace_fundamentalMatrix_pathStep]
  norm_num
