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
import TauCeti.RingTheory.Localization.IsSumSq

/-!
# The Pythagoras number of the rationals

The Pythagoras number of `ℚ` is `4` (`TauCeti.pythagorasNumber_rat`). Four squares suffice by
Lagrange's theorem (`Rat.exists_sum_four_sq_eq_of_nonneg`). After clearing denominators,
`Int.eq_zero_of_mul_sq_eq_sum_three_sq` rules out a representation of `7` by three rational squares.
-/

public section

namespace Rat

/-- **Lagrange's four-square theorem for nonnegative rationals.** Every nonnegative rational
number is a sum of four rational squares. -/
theorem exists_sum_four_sq_eq_of_nonneg {q : ℚ} (hq : 0 ≤ q) :
    ∃ u : Fin 4 → ℚ, ∑ i, u i ^ 2 = q := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares (q.num.toNat * q.den)
  have hnum : ((q.num.toNat : ℤ) : ℚ) = q.num := by
    rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)]
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  refine ⟨![a / q.den, b / q.den, c / q.den, d / q.den], ?_⟩
  simp only [Fin.sum_univ_four, Matrix.cons_val, div_pow, ← add_div]
  rw [div_eq_iff (pow_ne_zero 2 hden)]
  have h' : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℚ) = q.num * q.den := by
    rw [← hnum]
    exact_mod_cast h
  rw [h', sq, ← mul_assoc, Rat.mul_den_eq_num]

end Rat

namespace TauCeti

/-- The Pythagoras number of `ℚ` is `4`: every sum of squares is a sum of four squares by Lagrange's
theorem, and `7` is not a sum of three squares. -/
@[simp]
theorem pythagorasNumber_rat : pythagorasNumber ℚ = 4 := by
  refine le_antisymm ?_ ?_
  · refine pythagorasNumber_le_iff.2 fun x hx ↦ ?_
    obtain ⟨u, hu⟩ := Rat.exists_sum_four_sq_eq_of_nonneg hx.nonneg
    exact ⟨u, hu.symm⟩
  · by_contra! hlt
    have hle : pythagorasNumber ℚ ≤ (3 : ℕ) := by
      rw [← ENat.lt_add_one_iff (ENat.natCast_ne_top 3)]
      exact hlt.trans_eq (by norm_num)
    obtain ⟨d, hd, r, hr⟩ := (IsLocalization.exists_algebraMap_eq_sum_sq_iff (nonZeroDivisors ℤ)
      (p := 7)).1 (pythagorasNumber_le_iff.1 hle _ (by simpa using IsSumSq.natCast (R := ℚ) 7))
    rw [Fin.sum_univ_three] at hr
    exact nonZeroDivisors.ne_zero hd (Int.eq_zero_of_mul_sq_eq_sum_three_sq (by decide) hr)

end TauCeti
