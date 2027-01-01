/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Bit.Field
public import TauCeti.Data.Nat.SumRange
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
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

Conversely, `Nat.bitFieldStripe w r j n M` reads every `r`-th field of `M`, starting with field `j`,
with one shift and one mask. Its fields stay `w * r` bits apart.

## Main declarations

* `Nat.packRow`: the number with given fields, written field by field.
* `Nat.packRows`: the number with given fields, written row by row.
* `Nat.packRows_def`: `Nat.packRows` as a row of rows, in ordinary arithmetic.
* `Nat.packRows_eq_packRow`: a table written row by row is the table written field by field.
* `Nat.packRow_bitField`: a number is the row of its fields.
* `Nat.packRow_eq_sum`: `Nat.packRow` as the value of a word of digits in base `2 ^ w`.
* `Nat.bitField_packRow`, `Nat.bitField_packRows`: the fields of these numbers.
* `Nat.bitField_packRow_one_mul`: the fields of a number that repeats another one in each field.
* `Nat.packRow_lt`, `Nat.packRows_lt`: these numbers have no bits beyond their fields.
* `Nat.bitFieldStripe`: every `r`-th field of a natural number, starting with field `j`.
* `Nat.bitFieldStripe_eq_packRow`: a stripe as the row of its fields, the form to reason with.
* `Nat.bitField_bitFieldStripe`: the fields of a stripe.

## References

* D. E. Knuth, *The Art of Computer Programming*, Volume 4A, Addison-Wesley, 2011, §7.1.3, for
  reading many fields of a number at once with a shift and a mask.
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
@[simp]
theorem packRow_bitField {w n M : ℕ} (hM : M < 2 ^ (w * n)) : packRow w (bitField w M) n = M :=
  have hlt : ∀ i < n, bitField w M i < 2 ^ w := fun i _ ↦ bitField_lt w M i
  eq_of_forall_bitField_eq (packRow_lt hlt) hM fun i hi ↦ by
    rw [bitField_packRow hlt, ite_eq_left hi]

/-- Field `k` of `packRows w r m f` is `f k`, if the values fit in their fields. -/
@[simp]
theorem bitField_packRows {w r m k : ℕ} {f : ℕ → ℕ} (hf : ∀ i < r * m, f i < 2 ^ w)
    (hk : k < r * m) : bitField w (packRows w r m f) k = f k := by
  rw [packRows_eq_packRow, bitField_packRow hf, ite_eq_left hk]

/-! ### Stripes -/

/-- **Every `r`-th field of `M`**, for `r ≠ 0`: the number with the fields
`j, r + j, …, r * (n - 1) + j` of width `w` of `M` in its fields `0, r, …, r * (n - 1)`, and zero in
all other fields. The mask is `2 ^ w - 1` times the geometric sum of the powers of `2 ^ (w * r)`.
The operations of `ℕ` are applied without notation, for the kernel; `bitFieldStripe_eq_packRow` is
the form to reason with. -/
@[expose]
def bitFieldStripe (w r j n M : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight M (Nat.mul w j))
    (Nat.mul (Nat.sub (Nat.pow 2 w) 1)
      (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul (Nat.mul w r) n)) 1)
        (Nat.sub (Nat.pow 2 (Nat.mul w r)) 1)))

/-- A stripe has the chosen fields of `M` in fields of width `w * r`. -/
theorem bitFieldStripe_eq_packRow (w : ℕ) {r : ℕ} (hr : r ≠ 0) (j n M : ℕ) :
    bitFieldStripe w r j n M = packRow (w * r) (fun i ↦ bitField w M (r * i + j)) n := by
  -- `bitFieldStripe` applies the operations of `ℕ` themselves; `change` restores the notation.
  change M >>> (w * j) &&& (2 ^ w - 1) * ((2 ^ (w * r * n) - 1) / (2 ^ (w * r) - 1)) = _
  have hwr : w ≤ w * r := Nat.le_mul_of_pos_right w (Nat.pos_of_ne_zero hr)
  have hpow : 2 ^ w ≤ 2 ^ (w * r) := Nat.pow_le_pow_right two_pos hwr
  have hones : ∀ i < n, 2 ^ w - 1 < 2 ^ (w * r) := fun _ _ ↦ by
    have := Nat.two_pow_pos w
    omega
  have hfield : ∀ i < n, bitField w M (r * i + j) < 2 ^ (w * r) := fun i _ ↦
    (bitField_lt w M _).trans_le hpow
  -- The mask is the number with `n` fields of `w * r` bits, each equal to `2 ^ w - 1`.
  have hmask : (2 ^ w - 1) * ((2 ^ (w * r * n) - 1) / (2 ^ (w * r) - 1)) =
      packRow (w * r) (fun _ ↦ 2 ^ w - 1) n := by
    rw [packRow_eq_sum, ← Finset.mul_sum]
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp
    · rw [Nat.geomSum_eq (Nat.le_self_pow (by omega) 2), pow_mul]
  -- The low `w` bits of field `i` of width `w * r` are the first of its `r` fields of width `w`.
  have hread (i : ℕ) : bitField (w * r) (M >>> (w * j)) i % 2 ^ w = bitField w M (r * i + j) := by
    calc bitField (w * r) (M >>> (w * j)) i % 2 ^ w
        = bitField w (bitField (w * r) (M >>> (w * j)) i) 0 := by simp [bitField_eq_div_mod]
      _ = bitField w (M / 2 ^ (w * j)) (r * i) := by
        rw [bitField_bitField_mul w _ i (Nat.pos_of_ne_zero hr), shiftRight_eq_div_pow,
          Nat.add_zero]
      _ = bitField w M (r * i + j) := by rw [bitField_div_two_pow_mul, Nat.add_comm]
  rw [hmask]
  refine eq_of_forall_bitField_eq (and_lt_two_pow _ (packRow_lt hones)) (packRow_lt hfield)
    fun i hi ↦ ?_
  simp only [bitField_and, bitField_packRow hones, bitField_packRow hfield, hi, ↓reduceIte,
    and_two_pow_sub_one_eq_mod, hread]

/-- Field `i < n` of width `w * r` of a stripe is field `r * i + j` of width `w` of `M`, and the
fields from `n` on are zero. -/
@[simp]
theorem bitField_bitFieldStripe (w : ℕ) {r : ℕ} (hr : r ≠ 0) (j n M i : ℕ) :
    bitField (w * r) (bitFieldStripe w r j n M) i =
      if i < n then bitField w M (r * i + j) else 0 := by
  rw [bitFieldStripe_eq_packRow w hr, bitField_packRow fun k _ ↦ (bitField_lt w M _).trans_le
    (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right w (Nat.pos_of_ne_zero hr)))]

end Nat
