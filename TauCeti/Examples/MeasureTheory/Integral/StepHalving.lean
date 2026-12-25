/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.MeasureTheory.Integral.IntervalIntegral.MidpointRule
import TauCeti.MeasureTheory.Integral.IntervalIntegral.SimpsonRule
import TauCeti.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule.Basic

/-!
# Step halving on small meshes

For one through four panels the step-halving and Richardson identities can be checked
directly as linear combinations of the values of an arbitrary function. The mesh with
no panels gives zero for all three rules.
-/

open TauCeti

variable (F : ℝ → ℝ) (a b : ℝ)

example : trapezoidal_integral F 0 a b = 0 ∧ midpointRule F 0 a b = 0 ∧
    simpsonRule F 0 a b = 0 := by
  simp

example : ∀ n ∈ [1, 2, 3, 4],
    trapezoidal_integral F (2 * n) a b =
        (trapezoidal_integral F n a b + midpointRule F n a b) / 2 ∧
      (4 * trapezoidal_integral F (2 * n) a b - trapezoidal_integral F n a b) / 3 =
        simpsonRule F n a b := by
  intro n hn
  fin_cases hn <;> constructor <;>
    norm_num only [trapezoidal_integral, midpointRule_def, simpsonRule_def,
      Finset.sum_range_succ] <;>
    grind only
