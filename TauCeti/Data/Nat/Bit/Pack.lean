/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Bit.Field
public import TauCeti.Data.Nat.SumRange
import TauCeti.Data.Nat.Digits

/-!
# Writing a table into a natural number

`Nat.packRows w r m f` is the natural number whose field `i` of width `w` (`Nat.bitField`) is
`f i` for `i < r * m`, if the values are below `2 ^ w`. It is written for evaluation by the kernel:
first the rows of `r` consecutive fields, and then the table from its `m` rows. The partial
results are then parts of rows, of at most `w * r` bits, and `m` parts of the table. A table
written field by field, as by `Nat.packBitFields`, has `r * m` partial results of the size of the
table.

## Main declarations

* `Nat.packRow`: the number with given fields, written field by field.
* `Nat.packRows`: the number with given fields, written row by row.
* `Nat.packRows_def`: `Nat.packRows` as a row of rows, in ordinary arithmetic.
* `Nat.packRow_eq_sum`: `Nat.packRow` as the value of a word of digits in base `2 ^ w`.
* `Nat.bitField_packRow`, `Nat.bitField_packRows`: the fields of these numbers.
* `Nat.bitField_packRow_one_mul`: the fields of a number that repeats another one in each field.
* `Nat.packRow_lt`, `Nat.packRows_lt`: these numbers have no bits beyond their fields.
-/

public section

namespace Nat

/-- The natural number with the fields `f 0, …, f (r - 1)` of width `w`, for values `f i` below
`2 ^ w`. The body uses the binary operations of `ℕ` themselves, which the kernel evaluates in one
step. -/
@[expose] def packRow (w : ℕ) (f : ℕ → ℕ) (r : ℕ) : ℕ :=
  Nat.sumRange (fun i ↦ Nat.shiftLeft (f i) (Nat.mul w i)) r

/-- `packRow w f r` is the number with the digits `f 0, …, f (r - 1)` in base `2 ^ w`. -/
theorem packRow_eq_sum (w : ℕ) (f : ℕ → ℕ) (r : ℕ) :
    packRow w f r = ∑ k ∈ Finset.range r, f k * (2 ^ w) ^ k := by
  simp only [packRow, sumRange_eq_sum_range, Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.mul_eq,
    pow_mul]

/-- `r` fields of width `w` take up `w * r` bits. -/
theorem packRow_lt {w r : ℕ} {f : ℕ → ℕ} (hf : ∀ i < r, f i < 2 ^ w) :
    packRow w f r < 2 ^ (w * r) := by
  rw [packRow_eq_sum, pow_mul]
  exact sum_range_mul_pow_lt hf

/-- Field `i` of `packRow w f r` is `f i` for `i < r`, if the values fit in their fields, and the
fields from `r` on are zero. -/
@[simp]
theorem bitField_packRow {w r : ℕ} {f : ℕ → ℕ} (hf : ∀ j < r, f j < 2 ^ w) (i : ℕ) :
    bitField w (packRow w f r) i = if i < r then f i else 0 := by
  rw [packRow_eq_sum, bitField_eq_div_mod, pow_mul, sum_range_mul_pow_div_pow_mod hf]

/-- **A number repeated in many fields.** For `m < 2 ^ w`, the number `m` times the number whose
first `r` fields of width `w` are `1` has `m` in its first `r` fields, and `0` in the others. -/
@[simp]
theorem bitField_packRow_one_mul {w m : ℕ} (hm : m < 2 ^ w) (r j : ℕ) :
    bitField w (packRow w (fun _ ↦ 1) r * m) j = if j < r then m else 0 := by
  obtain rfl | hw := eq_or_ne w 0
  · have h0 := bitField_lt 0 (packRow 0 (fun _ ↦ 1) r * m) j
    rw [pow_zero] at h0 hm
    split <;> omega
  · have h1 : ∀ j < r, 1 < 2 ^ w := fun _ _ ↦ Nat.one_lt_two_pow hw
    rw [bitField_mul_of_forall_bitField_mul_lt, bitField_packRow h1]
    · split <;> simp
    · intro k _
      rw [bitField_packRow h1]
      split <;> simp [hm]

/-- The natural number with the fields `f 0, …, f (r * m - 1)` of width `w`, for values `f i`
below `2 ^ w`, written as `m` rows of `r` fields. -/
@[expose] def packRows (w r m : ℕ) (f : ℕ → ℕ) : ℕ :=
  packRow (Nat.mul w r) (fun i ↦ Nat.force (Nat.mul r i) fun o ↦
    packRow w (fun j ↦ f (Nat.add o j)) r) m

/-- The number `packRows w r m f` is the row (`packRow`) of its `m` rows, each with `r` fields. -/
theorem packRows_def (w r m : ℕ) (f : ℕ → ℕ) :
    packRows w r m f = packRow (w * r) (fun i ↦ packRow w (fun j ↦ f (r * i + j)) r) m := by
  simp only [packRows, force_eq, Nat.mul_eq, Nat.add_eq]

/-- Each row of `packRows w r m f` fits in `w * r` bits, if the values fit in their fields. -/
private theorem packRow_row_lt {w r m : ℕ} {f : ℕ → ℕ} (hf : ∀ i < r * m, f i < 2 ^ w) :
    ∀ i < m, packRow w (fun j ↦ f (r * i + j)) r < 2 ^ (w * r) := fun i hi ↦
  packRow_lt fun j hj ↦ hf _ <| by
    simpa only [mul_comm r] using Nat.mul_add_lt_mul_of_lt_of_lt hi hj

/-- `m` rows of `r` fields of width `w` take up `w * (r * m)` bits. -/
theorem packRows_lt {w r m : ℕ} {f : ℕ → ℕ} (hf : ∀ i < r * m, f i < 2 ^ w) :
    packRows w r m f < 2 ^ (w * (r * m)) := by
  rw [packRows_def, ← mul_assoc]
  exact packRow_lt (packRow_row_lt hf)

/-- Field `k` of `packRows w r m f` is `f k`, if the values fit in their fields. -/
@[simp]
theorem bitField_packRows {w r m k : ℕ} {f : ℕ → ℕ} (hf : ∀ i < r * m, f i < 2 ^ w)
    (hk : k < r * m) : bitField w (packRows w r m f) k = f k := by
  have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  have hj := Nat.mod_lt k hr
  have hkr := Nat.div_add_mod k r
  have hi : k / r < m := Nat.div_lt_of_lt_mul hk
  -- field `k` of the table is field `k % r` of row `k / r`
  have h : bitField w (bitField (w * r) (packRows w r m f) (k / r)) (k % r) =
      bitField w (packRows w r m f) k := by
    simpa only [bitField_eq_div_mod, ← pow_mul, hkr] using
      div_pow_pow_mod_pow_div_pow_mod (2 ^ w) (packRows w r m f) (k / r) hj
  rw [← h, packRows_def, bitField_packRow (packRow_row_lt hf), ite_eq_left hi,
    bitField_packRow (fun j hj ↦ hf _ ?_), ite_eq_left hj, hkr]
  simpa only [mul_comm r] using Nat.mul_add_lt_mul_of_lt_of_lt hi hj

end Nat
