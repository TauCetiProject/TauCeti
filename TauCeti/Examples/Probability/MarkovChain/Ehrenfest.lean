/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Probability.MarkovChain.Examples.Ehrenfest

/-!
# Examples: the square and the cube lumped onto Ehrenfest chains

The lazy walk on the square `{0, 1}²` lumps by the number of ones onto the lazy Ehrenfest chain on
`{0, 1, 2}`, whose transition matrix has the rows `(1/2, 1/2, 0)`, `(1/4, 1/2, 1/4)` and
`(0, 1/2, 1/2)`. So the number of ones along the walk started at `(0, 0)` has the path law of the
lazy Ehrenfest chain started at `0`.

The walk on the cube `{0, 1}³` that flips a uniform coordinate has the eigenvalues `1`, `1/3`,
`-1/3` and `-1`, with multiplicities `1`, `3`, `3` and `1`. It lumps onto the Ehrenfest chain on
`{0, 1, 2, 3}`, which has each of these eigenvalues once, so the lumping divides the characteristic
polynomial by `(X² - 1/9)²`. Kemeny's constant drops from `29/4` to `11/4`, by `9/2`, which is more
than the decrease of `(8 - 4)/2 = 2` that every lumping of `8` states onto `4` blocks guarantees
(`ProbabilityTheory.Kernel.IsLumping.trace_fundamentalMatrix_add_le`).
-/

open MeasureTheory Polynomial ProbabilityTheory TauCeti.Probability

namespace TauCeti.Examples.Ehrenfest

/-! ### The square -/

-- The transition matrix of the lazy Ehrenfest chain with two balls.
example : (ehrenfestChain 2).lazyKernel.transitionMatrix =
    !![1 / 2, 1 / 2, 0; 1 / 4, 1 / 2, 1 / 4; 0, 1 / 2, 1 / 2] := by
  rw [Kernel.transitionMatrix_lazyKernel]
  ext k l
  rw [Matrix.smul_apply, Matrix.add_apply, transitionMatrix_ehrenfestChain_apply]
  fin_cases k <;> fin_cases l <;> norm_num [Matrix.one_apply, Fin.ext_iff, Fin.val_sub, Fin.val_add]

-- The number of ones along the lazy walk on the square started at `(0, 0)` is the lazy Ehrenfest
-- chain started at `0`.
example : (markovChainLaw (Measure.dirac fun _ ↦ false) (hypercubeWalk 2)).map
      (fun ω k ↦ countTrue (ω k)) =
    markovChainLaw (Measure.dirac 0) (ehrenfestChain 2).lazyKernel := by
  have h₀ : countTrue (fun _ : Fin 2 ↦ false) = 0 := Fin.ext (by simp [oneMax_def])
  rw [(isLumping_hypercubeWalk_lazyKernel_ehrenfestChain 2).map_markovChainLaw .of_discrete,
    Measure.map_dirac' .of_discrete, h₀]

/-! ### The cube -/

-- Lumping the walk on the cube divides the characteristic polynomial by `(X² - 1/9)²`.
example : (hypercubeStep 3).transitionMatrix.charpoly =
    (ehrenfestChain 3).transitionMatrix.charpoly * (X ^ 2 - C (1 / 9 : ℝ)) ^ 2 := by
  -- The factors of the eigenvalues `1/3` and `-1/3` multiply to `X² - 1/9`.
  have h : X ^ 2 - C (1 / 9 : ℝ) =
      (X - C (1 - 2 * (1 : ℕ) / (3 : ℕ) : ℝ)) * (X - C (1 - 2 * (2 : ℕ) / (3 : ℕ) : ℝ)) := by
    have h₁ : (1 - 2 * (1 : ℕ) / (3 : ℕ) : ℝ) = 1 / 3 := by norm_num
    have h₂ : (1 - 2 * (2 : ℕ) / (3 : ℕ) : ℝ) = -(1 / 3) := by norm_num
    have h₃ : (1 / 9 : ℝ) = 1 / 3 * (1 / 3) := by norm_num
    rw [h₁, h₂, h₃, C_neg (R := ℝ), C_mul (R := ℝ)]
    ring
  rw [charpoly_transitionMatrix_hypercubeStep, charpoly_transitionMatrix_ehrenfestChain, h]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, Nat.choose_succ_self_right]
  ring

-- Kemeny's constants of the walk on the cube and of the Ehrenfest chain with three balls.
example (π : Measure (Fin 3 → Bool)) [IsProbabilityMeasure π] :
    ((hypercubeStep 3).fundamentalMatrix π).trace = 29 / 4 := by
  rw [trace_fundamentalMatrix_hypercubeStep]
  norm_num [Finset.sum_range_succ, Nat.choose]

example (π : Measure (Fin 4)) [IsProbabilityMeasure π] :
    ((ehrenfestChain 3).fundamentalMatrix π).trace = 11 / 4 := by
  rw [trace_fundamentalMatrix_ehrenfestChain]
  norm_num [harmonic_succ]

end TauCeti.Examples.Ehrenfest
