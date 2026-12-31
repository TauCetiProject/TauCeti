/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.KrikunFormula.Recursion

/-!
# First values of the solution of Krikun's recursion

The values for `p = 0` inner vertices and perimeters `2`, `3`, `4` and `5` are the Catalan numbers
`1`, `1`, `2` and `5`; the first is the initial term of the recursion, which stands for the single
edge. For `p = 1` the values are `3` at perimeter `2` and `1` at perimeter `1`. Perimeter `1` with
`p = 0` is the excluded case of Krikun's formula, which fails there.
-/

public section

namespace TauCeti.Examples.KrikunFormula

open Nat

/-- The initial term, one edge and perimeter `2`, computed from the recursion. -/
example : krikunCount 1 2 = 1 := by
  simp [krikunCount_succ_succ]

/-- The values for `p = 0` and perimeters `3`, `4` and `5`. -/
example : krikunCount 3 3 = 1 ∧ krikunCount 5 4 = 2 ∧ krikunCount 7 5 = 5 :=
  ⟨(krikunCount_two_mul_add_one 1).trans catalan_one,
    (krikunCount_two_mul_add_one 2).trans catalan_two,
    (krikunCount_two_mul_add_one 3).trans catalan_three⟩

/-- The value for `p = 1` and perimeter `2`, from Krikun's formula. -/
example : krikunCount 4 2 = 3 := by
  have h := factorial_mul_doubleFactorial_mul_krikunCount (m := 2) (p := 1) (by omega)
  norm_num [doubleFactorial, choose] at h
  omega

/-- The value for `p = 1` and perimeter `1`, from Krikun's formula. -/
example : krikunCount 2 1 = 1 := by
  have h := factorial_mul_doubleFactorial_mul_krikunCount (m := 1) (p := 1) (by omega)
  norm_num [doubleFactorial] at h
  omega

/-- In the excluded case `m = 1`, `p = 0`, Krikun's formula fails: its sides are `0` and `2`. -/
example : 4 * 0! * (2 * 1 + 0 - 1)‼ * krikunCount (2 * 1 + 3 * 0 - 3) 1 = 0 ∧
    4 ^ 0 * (2 * 1 + 3 * 0 - 5)‼ * 1 * (2 * 1).choose 1 = 2 := by
  simp

/-- For perimeter `2`, the solution of the recursion vanishes at `2` and `3` edges, which are not of
the form `2 * 2 + 3 * p - 3`. -/
example : krikunCount 2 2 = 0 ∧ krikunCount 3 2 = 0 := by
  constructor <;> by_contra h <;>
    obtain ⟨-, p, hp⟩ := krikunCount_pos_iff.1 (pos_of_ne_zero h) <;> omega

end TauCeti.Examples.KrikunFormula
