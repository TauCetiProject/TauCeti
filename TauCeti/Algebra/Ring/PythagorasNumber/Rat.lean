/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import TauCeti.Algebra.Ring.PythagorasNumber.Basic
import Mathlib.NumberTheory.SumFourSquares
import TauCeti.Data.Int.SumSquares
import TauCeti.RingTheory.Localization.SumsOfSquares

/-!
# The Pythagoras number of the rationals

Four squares suffice by Lagrange's theorem. Clearing denominators in a representation of
`7` by three squares gives `7 d² = a² + b² + c²` with `d ≠ 0`. Reduction modulo eight forces
all four integers to be even. Halving them gives a solution with smaller nonzero `|d|`,
contradicting infinite descent.
-/

public section

namespace TauCeti

/-- The Pythagoras number of `ℚ` is `4`: every sum of squares is a sum of four squares by Lagrange's
theorem, and `7` is not a sum of three squares. -/
@[simp]
theorem pythagorasNumber_rat : pythagorasNumber ℚ = 4 := by
  refine le_antisymm ?_ ?_
  · refine pythagorasNumber_le_iff.2 fun x hx ↦ ?_
    obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares (x.num.toNat * x.den)
    have hnum : ((x.num.toNat : ℤ) : ℚ) = x.num := by
      rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 hx.nonneg)]
    have hden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 x.den_ne_zero
    refine ⟨![a / x.den, b / x.den, c / x.den, d / x.den], ?_⟩
    simp only [Fin.sum_univ_four, Matrix.cons_val, div_pow, ← add_div]
    rw [eq_div_iff (pow_ne_zero 2 hden)]
    have h' : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℚ) = x.num * x.den := by
      rw [← hnum]
      exact_mod_cast h
    rw [h', sq, ← mul_assoc, Rat.mul_den_eq_num]
  · by_contra! hlt
    have hle : pythagorasNumber ℚ ≤ (3 : ℕ) := by
      rw [← ENat.lt_add_one_iff (ENat.natCast_ne_top 3)]
      exact hlt.trans_eq (by norm_num)
    obtain ⟨d, hd, r, hr⟩ := (IsLocalization.exists_algebraMap_eq_sum_sq_iff (nonZeroDivisors ℤ)
      (p := 7)).1 (pythagorasNumber_le_iff.1 hle _ (by simpa using IsSumSq.natCast (R := ℚ) 7))
    rw [Fin.sum_univ_three] at hr
    exact nonZeroDivisors.ne_zero hd (Int.eq_zero_of_seven_mul_sq_eq hr)

end TauCeti
