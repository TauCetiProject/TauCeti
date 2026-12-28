/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Bit.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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
* `Nat.bitField_packRow`, `Nat.bitField_packRows`: the fields of these numbers.
-/

public section

namespace Nat

/-- The natural number with the fields `f 0, …, f (r - 1)` of width `w`, for values `f i` below
`2 ^ w`. The body uses the binary operations of `ℕ` themselves, which the kernel evaluates in one
step. -/
@[expose] def packRow (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) 0 fun i acc ↦ Nat.lor acc (Nat.shiftLeft (f i) (Nat.mul w i))

@[simp]
theorem packRow_zero (w : ℕ) (f : ℕ → ℕ) : packRow w f 0 = 0 := (rfl)

theorem packRow_succ (w : ℕ) (f : ℕ → ℕ) (r : ℕ) :
    packRow w f (r + 1) = packRow w f r ||| f r <<< (w * r) := (rfl)

/-- `r` fields of width `w` take up `w * r` bits. -/
theorem packRow_lt {w r : ℕ} {f : ℕ → ℕ} (hf : ∀ i < r, f i < 2 ^ w) :
    packRow w f r < 2 ^ (w * r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [packRow_succ, mul_add_one]
    refine Nat.or_lt_two_pow ((ih fun i hi ↦ hf i (by omega)).trans_le
      (Nat.pow_le_pow_right two_pos (by omega))) ?_
    rw [Nat.shiftLeft_eq, add_comm, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (hf r (by omega)) (by positivity)

/-- Field `i` of `packRow w f r` is `f i`, reduced to `w` bits, if the values before `f i` fit in
their fields. -/
theorem bitField_packRow {w r i : ℕ} {f : ℕ → ℕ} (hf : ∀ j < i, f j < 2 ^ w) (hi : i < r) :
    bitField w (packRow w f r) i = f i % 2 ^ w := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [packRow_succ, bitField_or]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · -- the new field starts above field `i`
      rw [ih h, bitField, Nat.shiftLeft_eq,
        show w * r = w * i + (w + w * (r - i - 1)) by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
          rw [show i + d + 1 - i - 1 = d by omega]
          ring,
        pow_add, pow_add, mul_left_comm, Nat.mul_div_cancel_left _ (by positivity),
        mul_left_comm, Nat.mul_mod_right, Nat.or_zero]
    · -- the earlier fields end below field `i`
      rw [bitField, bitField, Nat.div_eq_of_lt (packRow_lt hf), Nat.zero_mod, Nat.zero_or,
        Nat.shiftLeft_eq, Nat.mul_div_cancel _ (by positivity)]

/-- Field `j` of the row `i` of `r` fields is field `r * i + j` of the table. -/
theorem bitField_bitField_mul {w r T i j : ℕ} (hj : j < r) :
    bitField w (bitField (w * r) T i) j = bitField w T (r * i + j) := by
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  simp only [testBit_bitField]
  by_cases hk : k < w
  · have : w * j + k < w * r := by nlinarith
    simp only [hk, this, decide_true, Bool.true_and]
    congr 1
    ring
  · simp [hk]

/-- The natural number with the fields `f 0, …, f (r * m - 1)` of width `w`, for values `f i`
below `2 ^ w`, written as `m` rows of `r` fields. -/
@[expose] def packRows (w r m : ℕ) (f : ℕ → ℕ) : ℕ :=
  packRow (Nat.mul w r) (fun i ↦ Nat.force (Nat.mul r i) fun o ↦
    packRow w (fun j ↦ f (Nat.add o j)) r) m

/-- Field `k` of `packRows w r m f` is `f k`, reduced to `w` bits, if the values before `f k` fit
in their fields. -/
theorem bitField_packRows {w r m k : ℕ} {f : ℕ → ℕ} (hf : ∀ i < k, f i < 2 ^ w)
    (hk : k < r * m) : bitField w (packRows w r m f) k = f k % 2 ^ w := by
  have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  have hj := Nat.mod_lt k hr
  have hkr := Nat.div_add_mod k r
  have h := bitField_bitField_mul (w := w) (T := packRows w r m f) (i := k / r) hj
  rw [hkr] at h
  rw [← h, packRows]
  simp only [force_eq, Nat.mul_eq, Nat.add_eq]
  have hlt {i j : ℕ} (hi : i < k / r) (hj : j < r) : r * i + j < k := by
    have := Nat.mul_le_mul_left r (Nat.succ_le_of_lt hi)
    rw [Nat.succ_eq_add_one, mul_add_one] at this
    omega
  rw [bitField_packRow (fun i hi ↦ packRow_lt fun j hj ↦ hf _ (hlt hi hj))
    (Nat.div_lt_of_lt_mul hk)]
  -- reducing a number to `w * r` bits does not change its first `r` fields
  have h₀ (M : ℕ) : bitField w (M % 2 ^ (w * r)) (k % r) = bitField w M (k % r) := by
    simpa [bitField] using bitField_bitField_mul (w := w) (T := M) (i := 0) hj
  rw [h₀, bitField_packRow (fun j hj ↦ hf _ (by omega)) hj, hkr]

end Nat
