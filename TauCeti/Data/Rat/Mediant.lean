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
import TauCeti.Data.Rat.Lemmas

/-!
# The mediant of two rational numbers

The *mediant* of two rational numbers `x = a / b` and `y = c / d`, written in lowest terms with
positive denominators, is `(a + c) / (b + d)`. It is defined through the reduced forms
(`Rat.num`, `Rat.den`), which is the convention of the Farey sequences and of the Stern–Brocot
tree; it is not a function of the two fractions as formal quotients, and it is not the arithmetic
mean.

The mediant lies strictly between two distinct rationals. If `b c - a d = 1`, then `a + c` and
`b + d` are coprime, so they are the numerator and the denominator of the mediant.
In that case every rational strictly between `a / b` and `c / d` has denominator at least `b + d`,
and the mediant is the only one of denominator `b + d`: for such a rational `p / q` in lowest
terms, `q = d (p b - a q) + b (c q - p d)` with both differences at least `1`.

The mediant of `a / b` and `e / f` is a third rational `c / d` exactly when the cross differences
`b c - a d` and `d e - c f` agree. This recovers the middle one of three consecutive terms of a
Farey sequence from its two neighbours.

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
* `Rat.mediant_eq_iff`: the mediant of `a / b` and `e / f` is `c / d` exactly when
  `b c - a d = d e - c f`.
* `Rat.den_add_den_le_den_of_mem_Ioo`: if `y.num * x.den - x.num * y.den = 1`, every rational
  strictly between `x` and `y` has denominator at least `x.den + y.den`.
* `Rat.eq_mediant_iff_den_eq_of_mem_Ioo`: among those rationals, the mediant is the only one of
  denominator `x.den + y.den`.

## References

* A. Hatcher, *Topology of Numbers*, Section 1.1, and Section 1.2 for the fractions between two
  neighbours.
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

/-- The mediant of `x = a / b` and `z = e / f` equals `y = c / d` exactly when the cross
differences `b c - a d` and `d e - c f` agree, since `c (b + f) - d (a + e)` is their
difference. -/
theorem mediant_eq_iff {z : ℚ} :
    mediant x z = y ↔ y.num * x.den - x.num * y.den = z.num * y.den - y.num * z.den := by
  have hy : y * y.den = y.num := Rat.mul_den_eq_num y
  rw [mediant_def, div_eq_iff (den_add_den_pos x z).ne',
    ← mul_left_inj' (Nat.cast_ne_zero.2 y.den_nz : (y.den : ℚ) ≠ 0), ← @Int.cast_inj ℚ]
  push_cast
  constructor <;> intro h <;> linear_combination -h - (x.den + z.den : ℚ) * hy

/-! ### Fractions between two neighbours -/

/-- If `y.num * x.den - x.num * y.den = 1` and `z` lies strictly between `x` and `y`, then the
two cross differences `z.num * x.den - x.num * z.den` and `y.num * z.den - z.num * y.den` are
positive and `z.den` is their combination with coefficients `y.den` and `x.den`. -/
private theorem den_eq_and_cross_pos (h : y.num * x.den - x.num * y.den = 1) {z : ℚ}
    (hz : z ∈ Set.Ioo x y) :
    (z.den : ℤ) = y.den * (z.num * x.den - x.num * z.den) +
        x.den * (y.num * z.den - z.num * y.den) ∧
      1 ≤ z.num * x.den - x.num * z.den ∧ 1 ≤ y.num * z.den - z.num * y.den := by
  have h1 := (Rat.lt_iff x z).1 hz.1
  have h2 := (Rat.lt_iff z y).1 hz.2
  exact ⟨by linear_combination (-(z.den : ℤ)) * h, by omega, by omega⟩

/-- **Fractions between two neighbours.** If `x = a / b` and `y = c / d` in lowest terms satisfy
`b c - a d = 1`, then every rational `z` strictly between `x` and `y` has denominator at least
`b + d`. -/
theorem den_add_den_le_den_of_mem_Ioo (h : y.num * x.den - x.num * y.den = 1) {z : ℚ}
    (hz : z ∈ Set.Ioo x y) : x.den + y.den ≤ z.den := by
  obtain ⟨hden, hu, hv⟩ := den_eq_and_cross_pos h hz
  have hb : (0 : ℤ) ≤ x.den := Int.natCast_nonneg _
  have hd : (0 : ℤ) ≤ y.den := Int.natCast_nonneg _
  have key : (x.den : ℤ) + y.den ≤ z.den := by
    nlinarith [mul_le_mul_of_nonneg_left hu hd, mul_le_mul_of_nonneg_left hv hb]
  exact_mod_cast key

/-- If `x = a / b` and `y = c / d` in lowest terms satisfy `b c - a d = 1`, then the mediant of
`x` and `y` is the only rational strictly between them of denominator `b + d`. -/
theorem eq_mediant_iff_den_eq_of_mem_Ioo (h : y.num * x.den - x.num * y.den = 1) {z : ℚ}
    (hz : z ∈ Set.Ioo x y) : z = mediant x y ↔ z.den = x.den + y.den := by
  refine ⟨fun hzm ↦ hzm ▸ den_mediant h, fun hzden ↦ ?_⟩
  obtain ⟨hden, hu, hv⟩ := den_eq_and_cross_pos h hz
  have hb : (0 : ℤ) < x.den := Int.natCast_pos.2 x.den_pos
  have hd : (0 : ℤ) < y.den := Int.natCast_pos.2 y.den_pos
  have hzden' : (z.den : ℤ) = x.den + y.den := by exact_mod_cast hzden
  -- Both cross differences are `1`, since they are at least `1` and combine to `b + d`.
  have hu1 : z.num * x.den - x.num * z.den = 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hu hd.le, mul_le_mul_of_nonneg_left hv hb.le]
  -- Hence `z.num * b = (a + c) * b`.
  have hnum : z.num = x.num + y.num := by
    have hmul : z.num * x.den = (x.num + y.num) * x.den := by
      rw [hzden'] at hu1
      linear_combination hu1 - h
    exact mul_right_cancel₀ hb.ne' hmul
  rw [mediant_def, ← Rat.num_div_den z, hnum, hzden]
  push_cast
  ring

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

/-- Every rational strictly between the neighbours `1 / 3` and `1 / 2` has denominator at least
`3 + 2 = 5`; the first to appear is the mediant `2 / 5`. -/
example {z : ℚ} (hz : z ∈ Set.Ioo (1 / 3 : ℚ) (1 / 2)) : 5 ≤ z.den := by
  have h13 : ((1 : ℚ) / 3).num = 1 ∧ ((1 : ℚ) / 3).den = 3 := by decide +kernel
  have h12 : ((1 : ℚ) / 2).num = 1 ∧ ((1 : ℚ) / 2).den = 2 := by decide +kernel
  have h := den_add_den_le_den_of_mem_Ioo (x := 1 / 3) (y := 1 / 2)
    (by rw [h13.1, h13.2, h12.1, h12.2]; norm_num) hz
  rwa [h13.2, h12.2] at h

/-- The hypothesis `b c - a d = 1` is needed: `1 / 2` lies strictly between `0 / 1` and `2 / 3`,
where `b c - a d = 2`, and its denominator `2` is less than `1 + 3`. -/
example : (1 / 2 : ℚ) ∈ Set.Ioo (0 : ℚ) (2 / 3) ∧
    ((1 : ℚ) / 2).den < (0 : ℚ).den + ((2 : ℚ) / 3).den :=
  ⟨⟨by norm_num, by norm_num⟩, by decide +kernel⟩

end Rat
