/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mfweb
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Fixed-width bit reversal on natural numbers

`Nat.bitReverse t k` reverses the low `t` digits of `k` using `BitVec.reverse`. Its finite-sum
formula records the contribution of each set bit. Reversing twice gives `k % 2 ^ t`, and splitting
the width into two blocks swaps their positions and reverses the digits within each block.
-/

public section

open Finset

namespace Nat

/-- Reverse the low `t` bits of `k`, counting leading zeros as digits. -/
def bitReverse (t k : ℕ) : ℕ := (BitVec.ofNat t k).reverse.toNat

/-- The result of reversing `t` bits fits in `t` bits. -/
theorem bitReverse_lt (t k : ℕ) : bitReverse t k < 2 ^ t :=
  (BitVec.ofNat t k).reverse.isLt

/-- Two reversals recover the low `t` bits, including for inputs outside the FFT grid. -/
@[simp] theorem bitReverse_bitReverse (t k : ℕ) :
    bitReverse t (bitReverse t k) = k % 2 ^ t := by
  simp only [bitReverse, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.reverse_reverse_eq,
    BitVec.toNat_ofNat]

/-- Bits above the chosen width do not affect the reversed index. -/
@[simp] theorem bitReverse_mod (t k : ℕ) : bitReverse t (k % 2 ^ t) = bitReverse t k := by
  rw [← bitReverse_bitReverse t k, bitReverse_bitReverse, mod_eq_of_lt (bitReverse_lt t k)]

/-- As the width grows by one, the new most significant bit becomes the low bit. -/
theorem bitReverse_succ (t k : ℕ) :
    bitReverse (t + 1) k = bitReverse t k * 2 + (k.testBit t).toNat := by
  rw [bitReverse, ← BitVec.concat_reverse_setWidth_msb_eq_reverse, BitVec.toNat_concat,
    BitVec.setWidth_ofNat_of_le (Nat.le_succ t), BitVec.msb_eq_getLsbD_last,
    Nat.add_one_sub_one, BitVec.getLsbD_ofNat, bitReverse]
  simp only [Nat.lt_succ_self, decide_true, Bool.true_and]

/-- In the FFT index sum, the bit at position `i` contributes at position `t - 1 - i`. -/
theorem bitReverse_eq_sum (t k : ℕ) :
    bitReverse t k = ∑ i ∈ range t, if k.testBit i then 2 ^ (t - 1 - i) else 0 := by
  induction t with
  | zero =>
    rw [range_zero, sum_empty]
    have h := bitReverse_lt 0 k
    rw [pow_zero] at h
    omega
  | succ t ih =>
    rw [bitReverse_succ, ih, sum_mul, sum_range_succ]
    congr 1
    · refine sum_congr rfl fun i hi ↦ ?_
      have h : t + 1 - 1 - i = t - 1 - i + 1 := by
        have := mem_range.mp hi
        omega
      rw [h, pow_succ]
      split <;> simp
    · cases k.testBit t <;> simp

/-- Reversal across a block boundary. The low `v` bits move above the high `u` bits. -/
theorem bitReverse_add (u v k : ℕ) :
    bitReverse (u + v) k = bitReverse v k * 2 ^ u + bitReverse u (k / 2 ^ v) := by
  have h : BitVec.ofNat (u + v) k =
      BitVec.ofNat u (k / 2 ^ v) ++ BitVec.ofNat v k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_append_eq_mul_add, BitVec.toNat_ofNat, pow_add]
    rw [mul_comm (2 ^ u), Nat.mod_mul]
    ac_rfl
  rw [bitReverse, h, BitVec.reverse_append, BitVec.toNat_cast, BitVec.toNat_append_eq_mul_add]
  simp only [bitReverse]

end Nat
