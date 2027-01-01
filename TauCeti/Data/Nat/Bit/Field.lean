/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Data.Nat.Digits

/-!
# Fixed-width bit fields of a natural number

A natural number `M` can be read as an array of fields of `w` bits each: field `i` occupies the
bits `w * i, …, w * i + w - 1`. This file defines reading and writing such a field.

Reading is `Nat.bitField w M i = M >>> (w * i) % 2 ^ w`. Writing a value `v < 2 ^ w` replaces
exactly that field, by exclusive-or with the difference of the old and new contents shifted into
place; a value that does not fit leaves `M` unchanged, so that a write never disturbs the
neighbouring fields. Both operations use only shifts, remainder, powers, exclusive-or and
multiplication of natural numbers, which the kernel evaluates on binary representations. This is
what makes the fields usable as a mutable array inside a computation checked by `decide`. The
definitions shift by `w * i` bits, because on a large table the kernel shifts faster than it
divides by `2 ^ (w * i)`; `Nat.bitField_eq_div_mod` is the form with a division.

## Main definitions

* `Nat.bitField`: field `i` of width `w` of a natural number.
* `Nat.setBitField`: the natural number with field `i` replaced.
* `Nat.readField`: `Nat.bitField` in a form that costs the kernel fewer reduction steps.
* `Nat.packBitFields`: the natural number with its first `n` fields replaced by the values of a
  function.
* `Nat.force`: application of a function to a natural number, as a case distinction on that
  number.

## Main results

* `Nat.bitField_setBitField`: reading after writing returns the written value at the written
  index, and the old contents everywhere else.
* `Nat.bitField_eq_div_mod`: a field as a remainder of a quotient, `M / 2 ^ (w * i) % 2 ^ w`.
* `Nat.bitField_lt`: a field of width `w` is less than `2 ^ w`.
* `Nat.testBit_sub_eq_false_of_forall_add_lt`: if moving the bits of a number up by `d` keeps each
  of them in its field, then no bit arrives in a field from a lower one.
* `Nat.abs_bitField_sub_le`: a field of width `w` holding a signed integer plus an offset `c`
  with `2 ^ w ≤ 2 * c` gives an integer of absolute value at most `c`.
* `Nat.bitField_or`, `Nat.bitField_and`: a field of a bitwise disjunction or conjunction is the
  disjunction or conjunction of the fields.
* `Nat.bitField_div_two_pow_mul`: dividing by `2 ^ (w * i)` drops the lowest `i` fields.
* `Nat.bitField_bitField_mul`: a field of a row of a table is a field of the table.
* `Nat.bitField_eq_zero_of_lt_two_pow_mul`: the fields of a number below `2 ^ (w * n)` vanish from
  the `n`-th on.
* `Nat.lt_two_pow_mul_of_forall_bitField_eq_zero`: a number whose fields from the `n`-th on vanish
  is less than `2 ^ (w * n)`.
* `Nat.eq_of_forall_bitField_eq`: two numbers below `2 ^ (w * n)` with the same first `n` fields
  are equal.
* `Nat.mod_two_pow_sub_one_eq_sum_bitField_mod`: a number below `2 ^ (w * n)` is congruent
  modulo `2 ^ w - 1` to the sum of its first `n` fields.
* `Nat.bitField_mul_of_forall_bitField_mul_lt`: multiplication by `r` acts on a field as long as
  neither it nor a lower field overflows.
* `Nat.readField_eq_bitField`: `Nat.readField` is `Nat.bitField`.
* `Nat.bitField_packBitFields`: field `i` of a packed table is the value of the function at `i`
  if `i < n` and that value fits in `w` bits, and the old contents otherwise.
-/

public section

namespace Nat

/-- **Field `i` of width `w`** of the natural number `M`: the bits `w * i, …, w * i + w - 1` of
`M`, read as a natural number below `2 ^ w`. -/
@[expose]
def bitField (w M i : ℕ) : ℕ :=
  M >>> (w * i) % 2 ^ w

/-- **`M` with field `i` of width `w` replaced by `v`**, when `v < 2 ^ w`; otherwise `M` itself.
The new contents are installed by exclusive-or with `(bitField w M i ^^^ v) <<< (w * i)`, which
only touches the bits of field `i`. -/
@[expose]
def setBitField (w M i v : ℕ) : ℕ :=
  if v < 2 ^ w then M ^^^ ((bitField w M i ^^^ v) <<< (w * i)) else M

/-- Field `i` of width `w` of `M` is the remainder modulo `2 ^ w` of the quotient of `M` by
`2 ^ (w * i)`. -/
theorem bitField_eq_div_mod (w M i : ℕ) : bitField w M i = M / 2 ^ (w * i) % 2 ^ w := by
  rw [bitField, shiftRight_eq_div_pow]

theorem bitField_lt (w M i : ℕ) : bitField w M i < 2 ^ w :=
  mod_lt _ (Nat.two_pow_pos w)

/-- A field of width `w` that stores a signed integer plus an offset `c` with `2 ^ w ≤ 2 * c`
gives an integer of absolute value at most `c`. With `c = 2 ^ (w - 1)` this is the usual way of
storing the integers from `-c` to `c - 1` in a table. -/
theorem abs_bitField_sub_le {w : ℕ} {c : ℤ} (hc : 2 ^ w ≤ 2 * c) (M i : ℕ) :
    |(bitField w M i : ℤ) - c| ≤ c := by
  have h : (bitField w M i : ℤ) < 2 ^ w := mod_cast bitField_lt w M i
  rw [abs_le']
  omega

@[simp]
theorem bitField_zero (w i : ℕ) : bitField w 0 i = 0 := by
  simp [bitField]

/-- The bits of a field: bit `k` of field `i` is bit `w * i + k` of `M`, for `k < w`. -/
theorem testBit_bitField (w M i k : ℕ) :
    (bitField w M i).testBit k = (decide (k < w) && M.testBit (w * i + k)) := by
  rw [bitField, testBit_mod_two_pow, testBit_shiftRight]

/-- **A shift that stays in the fields brings nothing in from below.** If every bit set in `M`
stays in its field of width `w` when it is moved up by `d` positions, then a position less than `d`
above the start of a field receives no bit: the bit of `M` at the distance `d` below it, which lies
in a lower field, is not set. -/
theorem testBit_sub_eq_false_of_forall_add_lt {w M d i k : ℕ}
    (h : ∀ j l, l < w → M.testBit (w * j + l) = true → l + d < w)
    (hkd : k < d) (hd : d ≤ w * i + k) : M.testBit (w * i + k - d) = false := by
  by_contra hb
  rw [Bool.not_eq_false, ← Nat.div_add_mod (w * i + k - d) w] at hb
  have hw : 0 < w := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, Nat.zero_mul] at hd
    omega
  have hlt := h _ _ (Nat.mod_lt _ hw) hb
  have hdm := Nat.div_add_mod (w * i + k - d) w
  -- the position and the one at the distance `d` below it would have the same digit in base `w`
  have := (eq_and_eq_of_add_mul_eq (y := i) (y' := (w * i + k - d) / w)
    (by omega : k < w) hlt (by omega)).1
  omega

/-- Field `i + 1` of `M` is field `i` of `M / 2 ^ w`: dividing by `2 ^ w` drops the lowest
field. -/
theorem bitField_succ (w M i : ℕ) : bitField w M (i + 1) = bitField w (M / 2 ^ w) i := by
  rw [bitField_eq_div_mod, bitField_eq_div_mod, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_succ,
    Nat.add_comm]

/-- Dividing by `2 ^ (w * i)` drops the lowest `i` fields: field `k` of the quotient is field
`i + k` of `M`. -/
theorem bitField_div_two_pow_mul (w M i k : ℕ) :
    bitField w (M / 2 ^ (w * i)) k = bitField w M (i + k) := by
  rw [bitField_eq_div_mod, bitField_eq_div_mod, Nat.div_div_eq_div_mul, ← pow_add, ← Nat.mul_add]

/-- Split the fields of width `w` of `M` into rows of `r` fields. Then field `j < r` of row `i` is
field `r * i + j` of `M`. -/
@[simp]
theorem bitField_bitField_mul (w M i : ℕ) {r j : ℕ} (hj : j < r) :
    bitField w (bitField (w * r) M i) j = bitField w M (r * i + j) := by
  simpa only [bitField_eq_div_mod, ← pow_mul] using
    div_pow_pow_mod_pow_div_pow_mod (2 ^ w) M i hj

/-- A number below `2 ^ (w * n)` has only the `n` fields `0, …, n - 1` of width `w`: the fields
from the `n`-th on are zero. -/
theorem bitField_eq_zero_of_lt_two_pow_mul {w M n i : ℕ} (hM : M < 2 ^ (w * n)) (hi : n ≤ i) :
    bitField w M i = 0 := by
  rw [bitField_eq_div_mod, Nat.div_eq_of_lt, Nat.zero_mod]
  exact hM.trans_le (Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_left w hi))

/-- A field of a bitwise disjunction is the disjunction of the fields. -/
@[simp]
theorem bitField_or (w a b i : ℕ) :
    bitField w (a ||| b) i = bitField w a i ||| bitField w b i := by
  rw [bitField, bitField, bitField, shiftRight_or_distrib, or_mod_two_pow]

/-- A field of a bitwise conjunction is the conjunction of the fields. -/
@[simp]
theorem bitField_and (w a b i : ℕ) :
    bitField w (a &&& b) i = bitField w a i &&& bitField w b i := by
  rw [bitField, bitField, bitField, shiftRight_and_distrib, and_mod_two_pow]

/-- A natural number whose fields of width `w ≠ 0` vanish from the `n`-th on is less than
`2 ^ (w * n)`: it has only the `n` fields `0, …, n - 1`. -/
theorem lt_two_pow_mul_of_forall_bitField_eq_zero {w M n : ℕ} (hw : w ≠ 0)
    (h : ∀ k, n ≤ k → bitField w M k = 0) : M < 2 ^ (w * n) := by
  refine lt_pow_two_of_testBit M fun i hi ↦ ?_
  have hk : n ≤ i / w :=
    (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hw)).mpr (by rwa [Nat.mul_comm])
  have hbit := congrArg (·.testBit (i % w)) (h (i / w) hk)
  simpa [testBit_bitField, Nat.mod_lt _ (Nat.pos_of_ne_zero hw), Nat.div_add_mod] using hbit

/-- Two natural numbers without bits beyond their first `n` fields of width `w` are equal if these
fields are equal. -/
theorem eq_of_forall_bitField_eq {w M N n : ℕ} (hM : M < 2 ^ (w * n)) (hN : N < 2 ^ (w * n))
    (h : ∀ i < n, bitField w M i = bitField w N i) : M = N := by
  rw [pow_mul] at hM hN
  -- the fields are the digits in base `2 ^ w`, which `finFunctionFinEquiv` turns into the number
  have hMN : (⟨M, hM⟩ : Fin ((2 ^ w) ^ n)) = ⟨N, hN⟩ :=
    finFunctionFinEquiv.symm.injective <| funext fun i ↦ Fin.ext <| by
      simpa only [finFunctionFinEquiv_symm_apply_val, bitField_eq_div_mod, pow_mul] using h i i.isLt
  exact congrArg Fin.val hMN

/-- **Casting out `2 ^ w - 1`.** A natural number with `n` fields of width `w` is congruent
modulo `2 ^ w - 1` to the sum of these fields, because `2 ^ w` is congruent to `1`. A computation
checked by `decide` can therefore add up the fields of a table by one reduction modulo
`2 ^ w - 1`. -/
theorem mod_two_pow_sub_one_eq_sum_bitField_mod {w M n : ℕ} (h : M < 2 ^ (w * n)) :
    M % (2 ^ w - 1) = (∑ k ∈ Finset.range n, bitField w M k) % (2 ^ w - 1) := by
  induction n generalizing M with
  | zero => simp [Nat.lt_one_iff.mp (by simpa using h)]
  | succ n ih =>
    have hdiv : M / 2 ^ w < 2 ^ (w * n) :=
      Nat.div_lt_of_lt_mul (by rwa [← pow_add, Nat.add_comm, ← Nat.mul_succ])
    have hsum : ∑ k ∈ Finset.range (n + 1), bitField w M k =
        ∑ k ∈ Finset.range n, bitField w (M / 2 ^ w) k + M % 2 ^ w := by
      rw [Finset.sum_range_succ', Finset.sum_congr rfl fun k _ ↦ bitField_succ w M k, bitField,
        Nat.mul_zero, Nat.shiftRight_zero]
    -- `M = 2 ^ w * q + r` with `2 ^ w = (2 ^ w - 1) + 1`, so `M` is congruent to `q + r`
    have hM : M = (2 ^ w - 1) * (M / 2 ^ w) + (M / 2 ^ w + M % 2 ^ w) := by
      conv_lhs => rw [← Nat.div_add_mod M (2 ^ w)]
      conv_lhs => enter [1, 1]; rw [← Nat.sub_add_cancel (Nat.one_le_two_pow (n := w))]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hsum, Nat.add_mod, ← ih hdiv, ← Nat.add_mod]
    conv_lhs => rw [hM]
    rw [Nat.mul_add_mod]

/-- **Multiplication without carries.** If each of the fields `0, …, i` of `M`, multiplied by `r`,
still fits in `w` bits, then field `i` of `M * r` is field `i` of `M` multiplied by `r`. -/
theorem bitField_mul_of_forall_bitField_mul_lt {w M r i : ℕ}
    (h : ∀ j ≤ i, bitField w M j * r < 2 ^ w) :
    bitField w (M * r) i = bitField w M i * r := by
  induction i generalizing M with
  | zero =>
    have h0 := h 0 le_rfl
    simp only [bitField, Nat.mul_zero, Nat.shiftRight_zero] at h0 ⊢
    exact (Nat.mod_mul_mod M r (2 ^ w)).symm.trans (Nat.mod_eq_of_lt h0)
  | succ i ih =>
    have h0 := h 0 (Nat.zero_le _)
    simp only [bitField, Nat.mul_zero, Nat.shiftRight_zero] at h0
    have hdiv : M * r / 2 ^ w = M / 2 ^ w * r := by
      conv_lhs => rw [← Nat.mod_add_div M (2 ^ w), Nat.add_mul, Nat.mul_assoc]
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt h0, Nat.zero_add]
    rw [bitField_succ, hdiv,
      ih fun j hj ↦ by simpa [bitField_succ] using h (j + 1) (Nat.succ_le_succ hj), bitField_succ]

/-- **Reading after writing.** Field `j` of `setBitField w M i v` is `v` if `j = i` and `v` fits
in `w` bits, and is field `j` of `M` otherwise. -/
@[simp]
theorem bitField_setBitField (w M i v j : ℕ) :
    bitField w (setBitField w M i v) j = if i = j ∧ v < 2 ^ w then v else bitField w M j := by
  unfold setBitField
  by_cases hv : v < 2 ^ w
  swap
  · simp [hv]
  simp only [hv, ↓reduceIte]
  -- The written difference `D` fits in `w` bits, so its shift only meets field `i`.
  have hD : (bitField w M i ^^^ v).testBit = fun p ↦ decide (p < w) &&
      (bitField w M i ^^^ v).testBit p := by
    funext p
    by_cases hp : p < w
    · simp [hp]
    · simp only [hp, decide_false, Bool.false_and]
      exact testBit_lt_two_pow (lt_of_lt_of_le (xor_lt_two_pow (bitField_lt w M i) hv)
        (Nat.pow_le_pow_right Nat.two_pos (by omega)))
  apply eq_of_testBit_eq
  intro k
  rw [testBit_bitField, testBit_xor, testBit_shiftLeft, hD]
  by_cases hij : i = j
  · subst hij
    by_cases hk : k < w
    · simp [hk, testBit_bitField]
    · simp only [hk, decide_false, Bool.false_and, and_self, ↓reduceIte]
      exact (testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right Nat.two_pos
        (by omega)))).symm
  · simp only [hij, false_and, ↓reduceIte]
    rw [testBit_bitField]
    by_cases hk : k < w
    · rcases lt_or_gt_of_ne hij with h | h
      · -- Field `j` lies above field `i`.
        have : w * (i + 1) ≤ w * j := mul_le_mul_left w h
        have : ¬ w * j + k - w * i < w := by rw [mul_add, mul_one] at this; omega
        simp [this]
      · -- Field `j` lies below field `i`.
        have : w * (j + 1) ≤ w * i := mul_le_mul_left w h
        have : ¬ w * i ≤ w * j + k := by rw [mul_add, mul_one] at this; omega
        simp [this]
    · simp [hk]

/-! ### Evaluation by the kernel

A computation on a closed table with thousands of fields that is checked by `decide` is carried
out by the kernel, and its cost is the number of reduction steps. The definitions of this section
keep that number low. They apply the binary operations of `ℕ` themselves, which the kernel
evaluates on binary representations in one step, where notation has to be unfolded first; and
they make the kernel reduce an intermediate value to a numeral before it is used. Reasoning does
not use these forms. `Nat.force_eq` rewrites `Nat.force v k` to the application `k v`, and
`Nat.readField_eq_bitField` rewrites `Nat.readField` to `Nat.bitField`. `Nat.packBitFields_succ`
unfolds one write of `Nat.packBitFields` into `Nat.setBitField`, and
`Nat.bitField_packBitFields` reads a field of the result. -/

/-- `Nat.force v k` is `k v`, written as a case distinction on `v`: the kernel continues with `k`
once it knows whether `v` is zero or a successor, and is stuck as long as it does not. To find
out, it reduces a closed `v` built from the binary operations of `ℕ` to a numeral, and so
evaluates such a `v` once however often `k` uses it. A `v` with free variables need not become a
numeral: the kernel continues at `n + 1` for a variable `n`, and is stuck at a variable. In
particular an accessor `fun i ↦ Nat.force i (Nat.readField w T)` of a closed table `T` is stuck
at a variable `i`, without evaluating `T`. -/
@[expose]
def force {α : Sort*} (v : ℕ) (k : ℕ → α) : α :=
  Nat.rec (k 0) (fun n _ ↦ k (Nat.succ n)) v

@[simp]
theorem force_eq {α : Sort*} (v : ℕ) (k : ℕ → α) : force v k = k v := by
  cases v <;> rfl

/-- **Field `i` of width `w`** of the natural number `M`, read by a shift and a mask that are
applied without notation. This is `Nat.bitField w M i` (`Nat.readField_eq_bitField`) in a form
that costs the kernel fewer reduction steps; use it in terms the kernel evaluates, and
`Nat.bitField` everywhere else. -/
@[expose]
def readField (w M i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight M (Nat.mul w i)) (Nat.sub (Nat.shiftLeft 1 w) 1)

/-- `Nat.readField` is `Nat.bitField`: the mask `2 ^ w - 1` keeps the remainder modulo
`2 ^ w`. -/
@[simp]
theorem readField_eq_bitField (w M i : ℕ) : readField w M i = bitField w M i := by
  rw [readField, Nat.land_eq, Nat.shiftRight_eq', Nat.mul_eq, Nat.sub_eq, Nat.shiftLeft_eq',
    Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, bitField]

/-- **`M` with the fields `0, …, n - 1` of width `w` replaced by `f 0, …, f (n - 1)`**, written
one field at a time with `Nat.setBitField`, from field `n - 1` down to field `0`. Each
intermediate table passes through `Nat.force`, so that the kernel reduces it, when `M` and the
values of `f` are closed, to a numeral before it writes the next field. As with
`Nat.setBitField`, a value that does not fit in `w` bits is not written. -/
@[expose]
def packBitFields (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, M => M
  | n + 1, M => force (setBitField w M n (f n)) (packBitFields w f n)

@[simp]
theorem packBitFields_zero (w : ℕ) (f : ℕ → ℕ) (M : ℕ) : packBitFields w f 0 M = M := by
  rw [packBitFields]

theorem packBitFields_succ (w : ℕ) (f : ℕ → ℕ) (n M : ℕ) :
    packBitFields w f (n + 1) M = packBitFields w f n (setBitField w M n (f n)) := by
  rw [packBitFields, force_eq]

/-- **Reading a packed table.** Field `i` of `packBitFields w f n M` is `f i` if `i < n` and
`f i` fits in `w` bits, and is field `i` of `M` otherwise. -/
@[simp]
theorem bitField_packBitFields (w : ℕ) (f : ℕ → ℕ) (n M i : ℕ) :
    bitField w (packBitFields w f n M) i =
      if i < n ∧ f i < 2 ^ w then f i else bitField w M i := by
  induction n generalizing M with
  | zero => simp
  | succ n ih =>
    rw [packBitFields_succ, ih, bitField_setBitField]
    grind

end Nat
