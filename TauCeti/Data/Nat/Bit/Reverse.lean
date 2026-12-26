/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mfweb
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Fixed-width bit reversal on natural numbers

`Nat.bitReverse t k` reverses the low `t` digits of `k` using `BitVec.reverse`. Its finite-sum
formula records the contribution of each set bit. Reversing twice gives `k % 2 ^ t`, and splitting
the width into two blocks swaps their positions and reverses the digits within each block.

Bit `i` of `Nat.bitReverse t k` is bit `t - 1 - i` of `k` for `i < t`, and is clear above the
width. The equations `Nat.bitReverse_def` and `BitVec.toNat_reverse` pass between this
natural-number view and the bit-vector view of `BitVec.reverse`, in both directions.

On the grid `k < 2 ^ t` of a transform of length `2 ^ t`, `Nat.bitReverse_lt` and
`Nat.bitReverse_bitReverse` say that bit reversal maps the grid to itself and is an involution
there [PPST, Lemma 5.1]. This is the reordering of the radix-two fast Fourier transform
[SB, (2.3.2.8)].

Bit reversal exchanges the lowest and the highest digits. If `n.choose k` is odd for some
`0 < k < 2 ^ t`, then the lowest set bit of `k` is also a set bit of `n`, by Lucas' theorem, and it
is the lowest bit of `n` that changes when `k` is added. So this addition lowers the reversal
(`Nat.bitReverse_add_lt_of_odd_choose`).

## References

* [PPST] G. Plonka, D. Potts, G. Steidl and M. Tasche, *Numerical Fourier Analysis*,
  Birkhäuser, 2018, Lemma 5.1, p. 238.
* [SB] J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  (2.3.2.8), p. 85.
-/

public section

open Finset

namespace Nat

/-- Reverse the low `t` bits of `k`, counting leading zeros as digits. -/
def bitReverse (t k : ℕ) : ℕ := (BitVec.ofNat t k).reverse.toNat

/-- Bit reversal of a natural number is `BitVec.reverse` of its `t`-bit vector. -/
theorem bitReverse_def (t k : ℕ) : bitReverse t k = (BitVec.ofNat t k).reverse.toNat := (rfl)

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

/-- Bit `i` of the reversal is bit `t - 1 - i` of the input when `i < t`, and is clear otherwise. -/
@[simp] theorem testBit_bitReverse (t k i : ℕ) :
    (bitReverse t k).testBit i = (decide (i < t) && k.testBit (t - 1 - i)) := by
  simp only [bitReverse_def, BitVec.testBit_toNat, BitVec.getLsbD_reverse,
    BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_ofNat]
  by_cases hi : i < t
  · have hidx : t - 1 - i < t := by omega
    simp [hi, hidx]
  · simp [hi]

/-- Reversing zero digits gives zero. -/
@[simp] theorem bitReverse_zero_left (k : ℕ) : bitReverse 0 k = 0 := by
  simpa using bitReverse_lt 0 k

/-- Reversing the digits of zero gives zero. -/
@[simp] theorem bitReverse_zero_right (t : ℕ) : bitReverse t 0 = 0 :=
  Nat.eq_of_testBit_eq fun i ↦ by simp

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
  | zero => rw [range_zero, sum_empty, bitReverse_zero_left]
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

/-- As the width grows by one, the low bit becomes the new most significant bit. -/
theorem bitReverse_succ' (t k : ℕ) :
    bitReverse (t + 1) k = k % 2 * 2 ^ t + bitReverse t (k / 2) := by
  simp [bitReverse_add t 1, bitReverse_succ 0, toNat_testBit, -testBit_zero]

/-- If `n.choose k` is odd for some `0 < k < 2 ^ t`, then adding `k` to `n` lowers the reversal of
the low `t` bits. For by Lucas' theorem the lowest set bit of `k` is also a set bit of `n`, and it
is the lowest bit of `n` that changes. -/
theorem bitReverse_add_lt_of_odd_choose {t n k : ℕ} (hk : k < 2 ^ t) (hk₀ : k ≠ 0)
    (h : Odd (n.choose k)) : bitReverse t (n + k) < bitReverse t n := by
  induction t generalizing n k with
  | zero => lia
  | succ t ih =>
    have hL : n.choose k ≡ (n % 2).choose (k % 2) * (n / 2).choose (k / 2) [MOD 2] :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    rw [Nat.ModEq] at hL
    rw [odd_iff, hL, ← odd_iff, odd_mul] at h
    rw [bitReverse_succ', bitReverse_succ']
    obtain h₁ | h₁ := k.mod_two_eq_zero_or_one
    · rw [show (n + k) % 2 = n % 2 by lia, show (n + k) / 2 = n / 2 + k / 2 by lia]
      exact Nat.add_lt_add_left (ih (by lia) (by lia) h.2) _
    · have h₂ : n % 2 = 1 := by
        by_contra h₂
        simp [h₁, show n % 2 = 0 by lia] at h
      rw [show (n + k) % 2 = 0 by lia, h₂]
      have := bitReverse_lt t ((n + k) / 2)
      lia

end Nat

namespace BitVec

/-- The value of a reversed bit vector is the bit reversal of its value at the same width. -/
theorem toNat_reverse {w : ℕ} (x : BitVec w) : x.reverse.toNat = Nat.bitReverse w x.toNat := by
  rw [Nat.bitReverse_def, ofNat_toNat, setWidth_eq]

end BitVec

/-! ### Examples -/

/-- On the grid `k < 2 ^ t`, bit reversal stays in the grid and is an involution. -/
example (t k : ℕ) (hk : k < 2 ^ t) :
    Nat.bitReverse t k < 2 ^ t ∧ Nat.bitReverse t (Nat.bitReverse t k) = k :=
  ⟨Nat.bitReverse_lt t k, by rw [Nat.bitReverse_bitReverse, Nat.mod_eq_of_lt hk]⟩

/-- The bit-reversed order of eight samples. -/
example : (List.range 8).map (Nat.bitReverse 3) = [0, 4, 2, 6, 1, 5, 3, 7] := by
  decide

/-- At width zero the only grid point is `0`, which is fixed. -/
example : Nat.bitReverse 0 0 = 0 := Nat.bitReverse_zero_left 0

/-- Off the grid, reversing twice need not recover the input: at width `1`, `2` goes to `0`. -/
example : Nat.bitReverse 1 2 = 0 ∧ Nat.bitReverse 1 (Nat.bitReverse 1 2) ≠ 2 := by
  decide
