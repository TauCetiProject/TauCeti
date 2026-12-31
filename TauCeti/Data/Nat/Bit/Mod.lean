/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Bit.Pack
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reducing all bit fields of a natural number at once

`Nat.modBitFields w m n M` is the natural number whose field `i` of width `w` is
`bitField w M i % m`, for a number `M` with `n` fields. It is written for evaluation by the kernel:
its cost is a fixed number of operations on numbers of the size of `M`, where a loop over the
fields takes several steps for each of them.

The quotients come from one multiplication. For `c < 2 ^ w` the quotient `c / m` is
`c * (2 ^ (2 * w) / m + 1) / 2 ^ (2 * w)`, and the product in this formula has at most `3 * w` bits.
So `Nat.divBitFields` splits `M` into three *stripes*, each with every third field of `M`. In a
stripe the fields are `3 * w` bits apart, and one multiplication of the stripe computes the products
for all of its fields side by side; a shift and a mask then leave the quotients. No field of
`m * divBitFields w m n M` exceeds the same field of `M`, so one subtraction gives all remainders.

## Main definitions

* `Nat.bitFieldStripe`: every `r`-th field of a natural number, starting with field `j`.
* `Nat.divBitFields`: the number whose fields are the quotients of the fields by `m`.
* `Nat.modBitFields`: the number whose fields are the remainders of the fields modulo `m`.

## Main results

* `Nat.bitFieldStripe_eq_packRow`, `Nat.divBitFields_eq_packRow`, `Nat.modBitFields_eq_packRow`:
  these numbers as `Nat.packRow` of their fields, the form to reason with.
-/

public section

namespace Nat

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
  rw [hmask]
  refine eq_of_forall_bitField_eq (and_lt_two_pow _ (packRow_lt hones)) (packRow_lt hfield)
    fun i hi ↦ ?_
  rw [bitField_and, bitField_packRow hones, bitField_packRow hfield, ite_eq_left hi,
    ite_eq_left hi, and_two_pow_sub_one_eq_mod, bitField,
    mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hwr), bitField, ← shiftRight_add, mul_add, mul_assoc,
    Nat.add_comm]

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

/-- Division of `c < 2 ^ w` by `m`, as a multiplication and a shift. -/
private theorem mul_two_pow_div_add_one_div {w c : ℕ} (hc : c < 2 ^ w) (m : ℕ) :
    c * (2 ^ (w * 2) / m + 1) / 2 ^ (w * 2) = c / m := by
  rw [mul_two, pow_add]
  set S := 2 ^ w
  have hdiv := Nat.div_add_mod (S * S) m
  have hdc := Nat.div_add_mod c m
  rcases Nat.lt_or_ge S m with hm | hm
  · -- Both quotients are zero.
    have hle : S * S / m ≤ S := Nat.div_le_of_le_mul (Nat.mul_le_mul_right S hm.le)
    rw [Nat.div_eq_of_lt (hc.trans hm), Nat.div_eq_of_lt]
    nlinarith
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [Nat.div_zero, Nat.div_zero, Nat.div_eq_of_lt (by nlinarith)]
  have h1 := Nat.mod_lt (S * S) hm0
  have h2 := Nat.mod_lt c hm0
  -- The number `m * (S * S / m + 1)` lies between `S * S` and `S * S + m`, and `c * m < S * S`.
  refine Nat.div_eq_of_lt_le (Nat.le_of_mul_le_mul_left (c := m) ?_ hm0)
    (Nat.lt_of_mul_lt_mul_left (a := m) ?_)
  · calc m * (c / m * (S * S)) = m * (c / m) * (S * S) := by ring
      _ ≤ c * (m * (S * S / m) + m) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  · calc m * (c * (S * S / m + 1)) = c * (m * (S * S / m) + m) := by ring
      _ ≤ c * (S * S) + c * m := by rw [← mul_add]; exact Nat.mul_le_mul_left c (by omega)
      _ < c * (S * S) + S * S := by
        have := Nat.mul_lt_mul_of_lt_of_le hc hm (Nat.two_pow_pos w)
        omega
      _ = (c + 1) * (S * S) := by ring
      _ ≤ (m * (c / m) + m) * (S * S) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

/-- The quotients of the fields of one of the three stripes. -/
private theorem bitFieldStripe_mul_bitFieldStripe (w m j k M : ℕ) :
    bitFieldStripe w 3 2 k (bitFieldStripe w 3 j k M * (2 ^ (w * 2) / m + 1)) =
      packRow (w * 3) (fun i ↦ bitField w M (3 * i + j) / m) k := by
  have hc (i : ℕ) : bitField w M (3 * i + j) < 2 ^ w := bitField_lt w M _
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
    ite_eq_left (Finset.mem_range.1 hi), bitField_eq_div_mod, mul_two_pow_div_add_one_div (hc i),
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
  have hle : 2 ^ (w * n) ≤ 2 ^ (w * i) :=
    Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left w (by simpa using hi))
  rw [bitField_eq_div_mod, Nat.div_eq_of_lt (hM.trans_le hle), Nat.zero_mod, Nat.zero_div, zero_mul]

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

end Nat
