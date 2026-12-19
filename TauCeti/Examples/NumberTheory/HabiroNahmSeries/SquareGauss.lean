/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HabiroNahmSeries.SquareGauss

/-!
# Examples for the square Gauss family

The values of `a'_m` for `m = 1, 2, 3, 4`, the sign of the printed formula `½ (1 + i^m)²` at
`m = 4`, and the gluing equation at `p = 3`, which needs the conjugation of `ℤ[i]`.
-/

public section

namespace TauCeti.Examples

example : squareGaussTaylor 1 = ⟨0, 1⟩ := squareGaussTaylor_of_mod_four_eq_one rfl

example : squareGaussTaylor 2 = 0 := squareGaussTaylor_of_mod_four_eq_two rfl

example : squareGaussTaylor 3 = ⟨0, -1⟩ := squareGaussTaylor_of_mod_four_eq_three rfl

/-- The formula `½ (1 + i^m)²` has the wrong sign at `m = 4`. -/
theorem two_mul_squareGaussTaylor_four_ne :
    2 * squareGaussTaylor 4 ≠ (1 + (⟨0, 1⟩ : GaussianInt) ^ 4) ^ 2 := by
  rw [squareGaussTaylor_of_four_dvd dvd_rfl]
  intro h
  simpa [pow_succ] using congrArg Zsqrtd.re h

/-- The step from `m = 1` to `m = 3` needs the conjugation: the two values are different. -/
theorem squareGaussTaylor_three_mul_one_ne :
    squareGaussTaylor (3 * 1) ≠ squareGaussTaylor 1 := by
  rw [squareGaussTaylor_mul_of_mod_four_eq_three rfl, squareGaussTaylor_of_mod_four_eq_one rfl]
  intro h
  simpa using congrArg Zsqrtd.im h

end TauCeti.Examples
