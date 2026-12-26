/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Recoupling.SumRule
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Checks for the Racah sum rule

A negative control for `TauCeti.SU2.sum_sixJ_racah` (DLMF 34.5.15), showing that its factor
`2j + 1`, written `x + 1` for `x = 2j`, is needed. Recall that `sixJ a b c d e f` is
`{j₁ j₂ j₃; l₁ l₂ l₃}` with `(a, b, c, d, e, f) = 2(j₁, j₂, j₃, l₁, l₂, l₃)`.

* At `(a, b, c, d, e, f) = (0, 1, 0, 1, 1, 0)` the right side is `{0 ½ ½; ½ 0 0} = -1/√2`, while the
  sum without the factor `2j + 1`, written `x + 1` for `x = 2j`, is `-1/(2√2)`.
-/

public section

open Finset TauCeti.SU2

/-- Negative control: at `(a, b, c, d, e, f) = (0, 1, 0, 1, 1, 0)` the Racah sum rule holds, with
both sides `{0 ½ ½; ½ 0 0} = -1/√2`, but the same sum without the factor `2j + 1`, written
`x + 1` for `x = 2j`, is `-1/(2√2)`. -/
example : sixJ 0 1 1 1 0 0 = -1 / Real.sqrt 2 ∧
    ∑ x ∈ range (0 + 1 + 1), (-1) ^ ((x + 1 + 0) / 2) * ((x + 1 : ℕ) : ℝ) * sixJ 0 1 x 0 1 1 *
      sixJ 0 1 x 1 0 0 = -1 / Real.sqrt 2 ∧
    ∑ x ∈ range (0 + 1 + 1), (-1) ^ ((x + 1 + 0) / 2) * sixJ 0 1 x 0 1 1 * sixJ 0 1 x 1 0 0 =
      -1 / (2 * Real.sqrt 2) := by
  -- Only `x = 1` contributes, since `(0 ½ 0)` is not admissible; `{0 ½ ½; 0 ½ ½} = -1/2`.
  have h₀ : sixJ 0 1 0 0 1 1 = 0 := sixJ_eq_zero_of_not_isTriad (by decide)
  have h₁ : sixJ 0 1 1 0 1 1 = -1 / 2 := by
    rw [sixJ_zero (by decide)]
    norm_num
  have h₂ : sixJ 0 1 1 1 0 0 = -1 / Real.sqrt 2 := by
    rw [sixJ_swap_rows, sixJ_zero (by decide)]
    norm_num [neg_div]
  refine ⟨h₂, ?_, ?_⟩
  · exact (sum_sixJ_racah 0 1 0 1 1 0).trans h₂
  · simp only [sum_range_succ, sum_range_zero, h₀, h₁, h₂]
    field_simp
    norm_num
