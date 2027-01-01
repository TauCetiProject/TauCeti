/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Bit.Pack
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Div

/-!
# Reducing all bit fields of a natural number at once

`Nat.modBitFields w m n M` is the natural number whose field `i` of width `w` is
`bitField w M i % m`, for a number `M` with `n` fields. It is written for evaluation by the kernel:
its cost is a fixed number of operations on numbers of the size of `M`, where a loop over the
fields takes several steps for each of them.

The quotients come from one multiplication (`Nat.mul_div_add_one_div`). For `c < 2 ^ w` the quotient
`c / m` is `c * (2 ^ (2 * w) / m + 1) / 2 ^ (2 * w)`, and the product in this formula has at most
`3 * w` bits.
So `Nat.divBitFields` splits `M` into three *stripes* (`Nat.bitFieldStripe`), each with every third
field of `M`. In a stripe the fields are `3 * w` bits apart, and one multiplication of the stripe
computes the products for all of its fields side by side; a shift and a mask then leave the
quotients. No field of `m * divBitFields w m n M` exceeds the same field of `M`, so one subtraction
gives all remainders.

## Main definitions

* `Nat.divBitFields`: the number whose fields are the quotients of the fields by `m`.
* `Nat.modBitFields`: the number whose fields are the remainders of the fields modulo `m`.

## Main results

* `Nat.divBitFields_eq_packRow`, `Nat.modBitFields_eq_packRow`: these numbers as `Nat.packRow` of
  their fields, the form to reason with.
* `Nat.bitField_divBitFields`, `Nat.bitField_modBitFields`: the fields of these numbers.

## References

* T. Granlund and P. L. Montgomery, *Division by invariant integers using multiplication*,
  Proceedings of PLDI 1994, 61–72, for division by a fixed number as a multiplication and a shift.
* D. Lemire, O. Kaser and N. Kurz, *Faster remainder by direct computation*, Software: Practice
  and Experience 49 (2019), for the multiplier and for the remainder by way of the quotient.
* D. E. Knuth, *The Art of Computer Programming*, Volume 4A, Addison-Wesley, 2011, §7.1.3, for
  operations on all fields of a number at once.
-/

public section

namespace Nat

/-! ### Quotients and remainders of all fields -/

/-- **The quotients of all fields by `m`**: for a number `M` with `n` fields of width `w`, the
number with the fields `bitField w M i / m` (`divBitFields_eq_packRow`). The operations of `ℕ` are
applied without notation, for the kernel. -/
@[expose]
def divBitFields (w m n M : ℕ) : ℕ :=
  packRow w (fun j ↦ bitFieldStripe w 3 2 (Nat.succ (Nat.div n 3))
    (Nat.mul (bitFieldStripe w 3 j (Nat.succ (Nat.div n 3)) M)
      (Nat.succ (Nat.div (Nat.pow 2 (Nat.mul w 2)) m)))) 3

/-- **The remainders of all fields modulo `m`**: for a number `M` with `n` fields of width `w`, the
number with the fields `bitField w M i % m` (`modBitFields_eq_packRow`). The operations of `ℕ` are
applied without notation, for the kernel. -/
@[expose]
def modBitFields (w m n M : ℕ) : ℕ :=
  Nat.sub M (Nat.mul m (divBitFields w m n M))

/-- The quotients of the fields of one of the three stripes. -/
private theorem bitFieldStripe_mul_bitFieldStripe (w m j k M : ℕ) :
    bitFieldStripe w 3 2 k (bitFieldStripe w 3 j k M * (2 ^ (w * 2) / m + 1)) =
      packRow (w * 3) (fun i ↦ bitField w M (3 * i + j) / m) k := by
  have hc (i : ℕ) : bitField w M (3 * i + j) < 2 ^ w := bitField_lt w M _
  have hsq (i : ℕ) : bitField w M (3 * i + j) * (bitField w M (3 * i + j) + 1) < 2 ^ (w * 2) := by
    rw [mul_two, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le (hc i) (hc i) (Nat.two_pow_pos w)
  -- The products fit in the `3 * w` bits between two fields of the stripe.
  have hlt : ∀ i < k, bitField w M (3 * i + j) * (2 ^ (w * 2) / m + 1) < 2 ^ (w * 3) := by
    intro i _
    have h1 := Nat.div_le_self (2 ^ (w * 2)) m
    have h2 : 2 ^ (w * 3) = 2 ^ w * 2 ^ (w * 2) := by rw [← pow_add]; congr 1; ring
    have h3 : 2 ^ w ≤ 2 ^ (w * 2) := Nat.pow_le_pow_right two_pos (by omega)
    have := hc i
    rw [h2]
    nlinarith
  have hmul : bitFieldStripe w 3 j k M * (2 ^ (w * 2) / m + 1) =
      packRow (w * 3) (fun i ↦ bitField w M (3 * i + j) * (2 ^ (w * 2) / m + 1)) k := by
    rw [bitFieldStripe_eq_packRow w three_ne_zero, packRow_eq_sum, packRow_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_right_comm _ _ _
  rw [bitFieldStripe_eq_packRow w three_ne_zero, packRow_eq_sum, packRow_eq_sum]
  refine Finset.sum_congr rfl fun i hi ↦ congrArg (· * _) ?_
  -- The quotient by `2 ^ (2 * w)` is the last of the three fields of width `w` of the product.
  rw [hmul, ← bitField_bitField_mul w _ i (show 2 < 3 by omega), bitField_packRow hlt,
    ite_eq_left (Finset.mem_range.1 hi), bitField_eq_div_mod, mul_div_add_one_div (hsq i),
    mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (hc i))]

/-- The fields of `divBitFields w m n M` are the quotients of the fields of `M` by `m`, if `M` has
no bits beyond its first `n` fields. -/
theorem divBitFields_eq_packRow (w m : ℕ) {n M : ℕ} (hM : M < 2 ^ (w * n)) :
    divBitFields w m n M = packRow w (fun i ↦ bitField w M i / m) n := by
  -- `divBitFields` applies the operations of `ℕ` themselves; `change` restores the notation.
  change packRow w (fun j ↦ bitFieldStripe w 3 2 (n / 3 + 1)
    (bitFieldStripe w 3 j (n / 3 + 1) M * (2 ^ (w * 2) / m + 1))) 3 = _
  simp only [bitFieldStripe_mul_bitFieldStripe, packRow_eq_sum]
  -- The three stripes together are the fields `0, …, 3 * (n / 3 + 1) - 1`, in another order.
  have hsum (g : ℕ → ℕ) (k : ℕ) : ∑ j ∈ Finset.range 3,
      (∑ i ∈ Finset.range k, g (3 * i + j) * (2 ^ (w * 3)) ^ i) * (2 ^ w) ^ j =
        ∑ i ∈ Finset.range (3 * k), g i * (2 ^ w) ^ i := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, ← packRow_eq_sum, ← packRows_eq_packRow, packRows_def, packRow_eq_sum]
    simp only [packRow_eq_sum, Finset.sum_mul, mul_right_comm]
  rw [hsum fun i ↦ bitField w M i / m]
  -- The fields from `n` on are zero.
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_).symm
  rw [bitField_eq_zero_of_lt_two_pow_mul hM (by simpa using hi), Nat.zero_div, zero_mul]

/-- Field `i` of `divBitFields w m n M` is the quotient of field `i` of `M` by `m`, if `M` has no
bits beyond its first `n` fields. -/
@[simp]
theorem bitField_divBitFields (w m : ℕ) {n M : ℕ} (hM : M < 2 ^ (w * n)) (i : ℕ) :
    bitField w (divBitFields w m n M) i = bitField w M i / m := by
  rw [divBitFields_eq_packRow w m hM,
    bitField_packRow fun k _ ↦ (Nat.div_le_self _ m).trans_lt (bitField_lt w M k)]
  split_ifs with hi
  · rfl
  · rw [bitField_eq_zero_of_lt_two_pow_mul hM (not_lt.1 hi), Nat.zero_div]

/-- The fields of `modBitFields w m n M` are the remainders of the fields of `M` modulo `m`, if `M`
has no bits beyond its first `n` fields. -/
theorem modBitFields_eq_packRow (w m : ℕ) {n M : ℕ} (hM : M < 2 ^ (w * n)) :
    modBitFields w m n M = packRow w (fun i ↦ bitField w M i % m) n := by
  -- `modBitFields` applies the operations of `ℕ` themselves; `change` restores the notation.
  change M - m * divBitFields w m n M = _
  rw [divBitFields_eq_packRow w m hM]
  refine Nat.sub_eq_of_eq_add ?_
  conv_lhs => rw [← packRow_bitField hM]
  rw [packRow_eq_sum, packRow_eq_sum, packRow_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, ← add_mul, Nat.mod_add_div]

/-- Field `i` of `modBitFields w m n M` is the remainder of field `i` of `M` modulo `m`, if `M` has
no bits beyond its first `n` fields. -/
@[simp]
theorem bitField_modBitFields (w m : ℕ) {n M : ℕ} (hM : M < 2 ^ (w * n)) (i : ℕ) :
    bitField w (modBitFields w m n M) i = bitField w M i % m := by
  rw [modBitFields_eq_packRow w m hM,
    bitField_packRow fun k _ ↦ (Nat.mod_le _ m).trans_lt (bitField_lt w M k)]
  split_ifs with hi
  · rfl
  · rw [bitField_eq_zero_of_lt_two_pow_mul hM (not_lt.1 hi), Nat.zero_mod]

end Nat
