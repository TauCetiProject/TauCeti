/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Bit.Field
public import TauCeti.Data.Nat.SumRange
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.BigOperators.Finset.Range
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
* `Nat.packRows_eq_packRow`: a table written row by row is the table written field by field.
* `Nat.packRow_bitField`: a number is the row of its fields.
* `Nat.bitField_bitField_mul`: a field of a row of a table is a field of the table.
* `Nat.packRow_eq_sum`: `Nat.packRow` as the value of a word of digits in base `2 ^ w`.
* `Nat.bitField_packRow`, `Nat.bitField_packRows`: the fields of these numbers.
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

/-- The natural number with the fields `f 0, …, f (r * m - 1)` of width `w`, for values `f i`
below `2 ^ w`, written as `m` rows of `r` fields. -/
@[expose] def packRows (w r m : ℕ) (f : ℕ → ℕ) : ℕ :=
  packRow (Nat.mul w r) (fun i ↦ Nat.force (Nat.mul r i) fun o ↦
    packRow w (fun j ↦ f (Nat.add o j)) r) m

/-- The number `packRows w r m f` is the row (`packRow`) of its `m` rows, each with `r` fields. -/
theorem packRows_def (w r m : ℕ) (f : ℕ → ℕ) :
    packRows w r m f = packRow (w * r) (fun i ↦ packRow w (fun j ↦ f (r * i + j)) r) m := by
  simp only [packRows, force_eq, Nat.mul_eq, Nat.add_eq]

/-- The number `packRows w r m f`, written as `m` rows of `r` fields, is the row (`packRow`) of its
`r * m` fields. -/
theorem packRows_eq_packRow (w r m : ℕ) (f : ℕ → ℕ) : packRows w r m f = packRow w f (r * m) := by
  rw [packRows_def, packRow_eq_sum, packRow_eq_sum, Finset.sum_range_mul_eq_sum_sum]
  simp only [packRow_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add, pow_mul, pow_mul, mul_assoc, mul_comm (_ ^ j)]

/-- `m` rows of `r` fields of width `w` take up `w * (r * m)` bits. -/
theorem packRows_lt {w r m : ℕ} {f : ℕ → ℕ} (hf : ∀ i < r * m, f i < 2 ^ w) :
    packRows w r m f < 2 ^ (w * (r * m)) := by
  rw [packRows_eq_packRow]
  exact packRow_lt hf

/-- A number with no bits beyond its first `n` fields is the row (`packRow`) of these fields. -/
theorem packRow_bitField {w n M : ℕ} (hM : M < 2 ^ (w * n)) : packRow w (bitField w M) n = M :=
  have hlt : ∀ i < n, bitField w M i < 2 ^ w := fun i _ ↦ bitField_lt w M i
  eq_of_forall_bitField_eq (packRow_lt hlt) hM fun i hi ↦ by
    rw [bitField_packRow hlt, ite_eq_left hi]

/-- Split the fields of width `w` of `M` into rows of `r` fields. Then field `j < r` of row `i` is
field `r * i + j` of `M`. -/
theorem bitField_bitField_mul (w M i : ℕ) {r j : ℕ} (hj : j < r) :
    bitField w (bitField (w * r) M i) j = bitField w M (r * i + j) := by
  simpa only [bitField_eq_div_mod, ← pow_mul] using
    div_pow_pow_mod_pow_div_pow_mod (2 ^ w) M i hj

/-- Field `k` of `packRows w r m f` is `f k`, if the values fit in their fields. -/
@[simp]
theorem bitField_packRows {w r m k : ℕ} {f : ℕ → ℕ} (hf : ∀ i < r * m, f i < 2 ^ w)
    (hk : k < r * m) : bitField w (packRows w r m f) k = f k := by
  rw [packRows_eq_packRow, bitField_packRow hf, ite_eq_left hk]

end Nat
