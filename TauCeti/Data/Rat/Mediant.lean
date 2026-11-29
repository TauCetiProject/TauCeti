/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The mediant of two rational numbers

The *mediant* of two rational numbers `x = a / b` and `y = c / d`, written in lowest terms with
positive denominators, is `(a + c) / (b + d)`. It is defined through the reduced forms
(`Rat.num`, `Rat.den`), which is the convention of the Farey sequences and of the Stern–Brocot
tree; it is not a function of the two fractions as formal quotients, and it is not the arithmetic
mean.

The mediant lies strictly between two distinct rationals. If `b c - a d = 1`, then `a + c` and
`b + d` are coprime, so they are the numerator and the denominator of the mediant.

## Main definitions

* `Rat.mediant x y`: the rational number `(x.num + y.num) / (x.den + y.den)`.

## Main results

* `Rat.lt_mediant_iff`, `Rat.mediant_lt_iff`: `x < mediant x y ↔ x < y` and
  `mediant x y < y ↔ x < y`.
* `Rat.mediant_self`, `Rat.mediant_comm`: `mediant x x = x` and symmetry.
* `Rat.num_mediant_of_coprime`, `Rat.den_mediant_of_coprime`: if `x.num + y.num` and
  `x.den + y.den` are coprime, they are the numerator and the denominator of the mediant.
* `Rat.num_mediant`, `Rat.den_mediant`: the same when `y.num * x.den - x.num * y.den = 1`, which
  forces the coprimality (`Rat.coprime_natAbs_num_add_num_den_add_den`).

## References

* A. Hatcher, *Topology of Numbers*, Section 1.1.
-/

public section

namespace Rat

variable {x y : ℚ}

/-- The mediant `(a + c) / (b + d)` of two rational numbers `x = a / b` and `y = c / d` in lowest
terms. -/
def mediant (x y : ℚ) : ℚ :=
  Rat.divInt (x.num + y.num) (x.den + y.den : ℕ)

/-- The mediant as a quotient of rational numbers. -/
theorem mediant_def (x y : ℚ) :
    mediant x y = (x.num + y.num : ℚ) / (x.den + y.den : ℚ) := by
  rw [mediant, Rat.divInt_eq_div]
  push_cast
  rfl

/-- The mediant is symmetric. -/
theorem mediant_comm (x y : ℚ) : mediant x y = mediant y x := by
  rw [mediant_def, mediant_def, add_comm (x.num : ℚ), add_comm (x.den : ℚ)]

/-- The mediant of a rational number with itself is that number. -/
@[simp]
theorem mediant_self (x : ℚ) : mediant x x = x := by
  rw [mediant_def, ← two_mul, ← two_mul, mul_div_mul_left _ _ two_ne_zero, Rat.num_div_den]

/-- The sum of the denominators of two rational numbers is positive. -/
private theorem den_add_den_pos (x y : ℚ) : (0 : ℚ) < (x.den : ℚ) + y.den :=
  add_pos (Nat.cast_pos.2 x.den_pos) (Nat.cast_pos.2 y.den_pos)

/-- The difference between the mediant and its first argument is a positive multiple of the
difference of the arguments. -/
theorem mediant_sub_left (x y : ℚ) :
    mediant x y - x = (y.den : ℚ) / (x.den + y.den) * (y - x) := by
  have hxy : (x.den : ℚ) + y.den ≠ 0 := (den_add_den_pos x y).ne'
  rw [mediant_def, ← Rat.mul_den_eq_num x, ← Rat.mul_den_eq_num y]
  field_simp
  ring

/-- The difference between the second argument and the mediant is a positive multiple of the
difference of the arguments. -/
theorem sub_mediant_right (x y : ℚ) :
    y - mediant x y = (x.den : ℚ) / (x.den + y.den) * (y - x) := by
  have h := mediant_sub_left x y
  have hxy : (x.den : ℚ) + y.den ≠ 0 := (den_add_den_pos x y).ne'
  have hsplit : (x.den : ℚ) / (x.den + y.den) = 1 - (y.den : ℚ) / (x.den + y.den) := by
    field_simp
    ring
  rw [hsplit]
  linarith

/-- The mediant is greater than its first argument exactly when the second argument is. -/
@[simp]
theorem lt_mediant_iff : x < mediant x y ↔ x < y := by
  have hpos : (0 : ℚ) < (y.den : ℚ) / (x.den + y.den) :=
    div_pos (Nat.cast_pos.2 y.den_pos) (den_add_den_pos x y)
  rw [← sub_pos, mediant_sub_left, mul_pos_iff_of_pos_left hpos, sub_pos]

/-- The mediant is less than its second argument exactly when the first argument is. -/
@[simp]
theorem mediant_lt_iff : mediant x y < y ↔ x < y := by
  have hpos : (0 : ℚ) < (x.den : ℚ) / (x.den + y.den) :=
    div_pos (Nat.cast_pos.2 x.den_pos) (den_add_den_pos x y)
  rw [← sub_pos, sub_mediant_right, mul_pos_iff_of_pos_left hpos, sub_pos]

/-- The mediant is at least its first argument exactly when the second argument is. -/
@[simp]
theorem le_mediant_iff : x ≤ mediant x y ↔ x ≤ y := by
  have hpos : (0 : ℚ) < (y.den : ℚ) / (x.den + y.den) :=
    div_pos (Nat.cast_pos.2 y.den_pos) (den_add_den_pos x y)
  rw [← sub_nonneg, mediant_sub_left, mul_nonneg_iff_of_pos_left hpos, sub_nonneg]

/-- The mediant is at most its second argument exactly when the first argument is. -/
@[simp]
theorem mediant_le_iff : mediant x y ≤ y ↔ x ≤ y := by
  have hpos : (0 : ℚ) < (x.den : ℚ) / (x.den + y.den) :=
    div_pos (Nat.cast_pos.2 x.den_pos) (den_add_den_pos x y)
  rw [← sub_nonneg, sub_mediant_right, mul_nonneg_iff_of_pos_left hpos, sub_nonneg]

/-- The mediant of two distinct rationals lies strictly between them. -/
theorem mediant_mem_Ioo (h : x < y) : mediant x y ∈ Set.Ioo x y :=
  ⟨lt_mediant_iff.2 h, mediant_lt_iff.2 h⟩

/-- If `x.num + y.num` and `x.den + y.den` are coprime, the mediant of `x` and `y` has numerator
`x.num + y.num`. -/
theorem num_mediant_of_coprime (h : (x.num + y.num).natAbs.Coprime (x.den + y.den)) :
    (mediant x y).num = x.num + y.num := by
  have hpos : (0 : ℤ) < ((x.den + y.den : ℕ) : ℤ) := by positivity
  rw [mediant, Rat.divInt_eq_div]
  exact Rat.num_div_eq_of_coprime hpos (by rwa [Int.natAbs_natCast])

/-- If `x.num + y.num` and `x.den + y.den` are coprime, the mediant of `x` and `y` has
denominator `x.den + y.den`. -/
theorem den_mediant_of_coprime (h : (x.num + y.num).natAbs.Coprime (x.den + y.den)) :
    (mediant x y).den = x.den + y.den := by
  have hpos : (0 : ℤ) < ((x.den + y.den : ℕ) : ℤ) := by positivity
  rw [mediant, Rat.divInt_eq_div]
  exact_mod_cast Rat.den_div_eq_of_coprime hpos (by rwa [Int.natAbs_natCast])

/-- If `y.num * x.den - x.num * y.den = 1`, then `x.num + y.num` and `x.den + y.den` are
coprime: a common divisor divides `x.den * (x.num + y.num) - x.num * (x.den + y.den) = 1`. -/
theorem coprime_natAbs_num_add_num_den_add_den (h : y.num * x.den - x.num * y.den = 1) :
    (x.num + y.num).natAbs.Coprime (x.den + y.den) := by
  have hcop : IsCoprime (x.num + y.num) ((x.den + y.den : ℕ) : ℤ) :=
    ⟨x.den, -x.num, by push_cast; linear_combination h⟩
  have hgcd := Int.isCoprime_iff_gcd_eq_one.1 hcop
  rwa [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] at hgcd

/-- If `y.num * x.den - x.num * y.den = 1`, the mediant of `x` and `y` has numerator
`x.num + y.num`. -/
theorem num_mediant (h : y.num * x.den - x.num * y.den = 1) :
    (mediant x y).num = x.num + y.num :=
  num_mediant_of_coprime (coprime_natAbs_num_add_num_den_add_den h)

/-- If `y.num * x.den - x.num * y.den = 1`, the mediant of `x` and `y` has denominator
`x.den + y.den`. -/
theorem den_mediant (h : y.num * x.den - x.num * y.den = 1) :
    (mediant x y).den = x.den + y.den :=
  den_mediant_of_coprime (coprime_natAbs_num_add_num_den_add_den h)

/-! ### Examples -/

/-- The mediant of `0 / 1` and `1 / 1` is `1 / 2`. -/
example : mediant 0 1 = 1 / 2 := by
  norm_num [mediant_def]

/-- The mediant of the reduced fractions `1 / 3` and `2 / 3` is `3 / 6 = 1 / 2`, whose denominator
is `2` and not `3 + 3`: the mediant of reduced fractions need not be reduced. -/
example : mediant (1 / 3) (2 / 3) = 1 / 2 ∧ (mediant (1 / 3) (2 / 3)).den = 2 := by
  have h13 : ((1 : ℚ) / 3).num = 1 ∧ ((1 : ℚ) / 3).den = 3 := by decide +kernel
  have h23 : ((2 : ℚ) / 3).num = 2 ∧ ((2 : ℚ) / 3).den = 3 := by decide +kernel
  have h : mediant (1 / 3) (2 / 3) = 1 / 2 := by
    rw [mediant_def, h13.1, h13.2, h23.1, h23.2]
    norm_num
  exact ⟨h, by rw [h]; decide +kernel⟩

/-- The mediant of `0` and `1 / 2` is `1 / 3`, not the midpoint `1 / 4`. -/
example : mediant 0 (1 / 2) = 1 / 3 := by
  have h12 : ((1 : ℚ) / 2).num = 1 ∧ ((1 : ℚ) / 2).den = 2 := by decide +kernel
  rw [mediant_def, h12.1, h12.2]
  norm_num

end Rat
