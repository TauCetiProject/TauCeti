/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.LebesgueConstant
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Roots
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
import TauCeti.Analysis.Polynomial.LebesgueConstant.Chebyshev

/-!
# Small Lebesgue constants of Chebyshev points

On `[-1, 1]` the Lebesgue constants for two and three Chebyshev points are `√2` and `5 / 3`.
For four through seven points we give rational enclosures of width `0.002`. The values use
the cosecant sum in `TauCeti.lebesgueConstant_chebyshevRoot_eq_sum_one_div_sin`.
For the four enclosures we evaluate this sum by dyadic interval arithmetic.
-/

public section

namespace TauCeti.Examples.Chebyshev

open Finset Real

/-- The Lebesgue constant for two Chebyshev points on `[-1, 1]`. -/
theorem lebesgueConstant_chebyshevRoot_two :
    lebesgueConstant (-1) 1 (range 2) (chebyshevRoot 2) = √2 := by
  have h : 3 * π / 4 = π - π / 4 := by ring
  norm_num [lebesgueConstant_chebyshevRoot_eq_sum_one_div_sin, sum_range_succ,
    h, sin_pi_sub, sin_pi_div_four]

/-- The Lebesgue constant for three Chebyshev points on `[-1, 1]`. -/
theorem lebesgueConstant_chebyshevRoot_three :
    lebesgueConstant (-1) 1 (range 3) (chebyshevRoot 3) = 5 / 3 := by
  have h : 5 * π / 6 = π - π / 6 := by ring
  have h' : 3 * π / 6 = π / 2 := by ring
  norm_num [lebesgueConstant_chebyshevRoot_eq_sum_one_div_sin, sum_range_succ,
    h, h', sin_pi_sub, sin_pi_div_six]

/-- For each row `(n, l, u)`, the Lebesgue constant of the `n` Chebyshev points on
`[-1, 1]` lies in `[l, u]`. -/
theorem lebesgueConstant_chebyshevRoot_mem_Icc {n : ℕ} {l u : ℝ}
    (h : (n, l, u) ∈ [(4, 1.847, 1.849), (5, 1.988, 1.990),
      (6, 2.104, 2.106), (7, 2.202, 2.204)]) :
    lebesgueConstant (-1) 1 (range n) (chebyshevRoot n) ∈ Set.Icc l u := by
  rw [lebesgueConstant_chebyshevRoot_eq_sum_one_div_sin]
  fin_cases h
  all_goals
    simp only [chebyshevRootAngle_def, sum_range_succ, sum_range_zero]
    dyadic_interval +kernel [prec := 30]

end TauCeti.Examples.Chebyshev
