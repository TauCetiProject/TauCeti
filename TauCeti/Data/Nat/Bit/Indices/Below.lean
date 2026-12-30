/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.BitIndices
public import TauCeti.Data.Nat.Bit.Field
import TauCeti.Data.Nat.Bitwise

/-!
# The set bits of a bit mask, found by halving

`Nat.bitIndicesBelow n x` is the increasing list of the numbers `y < n` for which the bit `y` of `x`
is set. It is the list `(List.range n).filter x.testBit`
(`Nat.bitIndicesBelow_eq_filter_range`), in a form that the kernel evaluates in fewer steps when
`x` has few set bits: the filter tests `n` bits whatever `x` is, while `Nat.bitIndicesBelow` cuts
the mask into halves and goes on only with the halves that are not zero. The recursion has
`Nat.log2 n + 1` levels, so it makes at most that many calls for each set bit below `n`. If `x` has
no set bit below `n`, then after the computation of `x % 2 ^ n` one comparison with zero is enough,
and there is no recursive call.

Mathlib's `Nat.bitIndices` is the list of all the set bits of a number
(`Nat.bitIndicesBelow_eq_bitIndices_mod`). Its recursion halves the number itself, one bit at a
time, and shifts the list found so far at every step.
-/

public section

namespace Nat

/-- The loop of `Nat.bitIndicesBelow`: the set bits of a nonzero mask `x` of `2 ^ j` bits, each
increased by `lo`, in front of the list `acc`. A mask of `2 ^ (j + 1)` bits is cut into its lower
and its upper half, and a half that is zero is left out. The recursion on `j` is written with
`Nat.rec`, and the operations of `ℕ` are applied without notation, so that the kernel evaluates
the loop in few steps. -/
@[expose]
def bitIndicesLoop : ℕ → ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (fun lo _ acc ↦ lo :: acc) fun j loop lo x acc ↦
    force (Nat.shiftRight x (Nat.pow 2 j)) fun hi ↦
      force (Nat.mod x (Nat.pow 2 (Nat.pow 2 j))) fun low ↦
        bif Nat.beq low 0 then loop (Nat.add lo (Nat.pow 2 j)) hi acc
        else bif Nat.beq hi 0 then loop lo low acc
        else loop lo low (loop (Nat.add lo (Nat.pow 2 j)) hi acc)

/-- **The increasing list of the numbers `y < n` for which bit `y` of `x` is set**
(`Nat.bitIndicesBelow_eq_filter_range`), found by halving the mask and leaving out the halves that
are zero (`Nat.bitIndicesLoop`). The body is exposed so that the kernel can evaluate the list in
importing modules. -/
@[expose]
def bitIndicesBelow (n x : ℕ) : List ℕ :=
  force (Nat.mod x (Nat.pow 2 n)) fun x ↦
    bif Nat.beq x 0 then [] else bitIndicesLoop (Nat.succ (Nat.log2 n)) 0 x []

/-- One step of the loop, with the recursion on `j` as a recursive call. -/
private theorem bitIndicesLoop_succ (j lo x : ℕ) (acc : List ℕ) :
    bitIndicesLoop (j + 1) lo x acc =
      force (Nat.shiftRight x (Nat.pow 2 j)) fun hi ↦
        force (Nat.mod x (Nat.pow 2 (Nat.pow 2 j))) fun low ↦
          bif Nat.beq low 0 then bitIndicesLoop j (Nat.add lo (Nat.pow 2 j)) hi acc
          else bif Nat.beq hi 0 then bitIndicesLoop j lo low acc
          else bitIndicesLoop j lo low (bitIndicesLoop j (Nat.add lo (Nat.pow 2 j)) hi acc) :=
  (rfl)

/-- **The value of the loop** on a nonzero mask of `2 ^ j` bits: its set bits, each increased by
`lo`, in front of the list `acc`. -/
theorem bitIndicesLoop_eq {j x : ℕ} (h0 : x ≠ 0) (hx : x < 2 ^ 2 ^ j) (lo : ℕ)
    (acc : List ℕ) :
    bitIndicesLoop j lo x acc =
      ((List.range (2 ^ j)).filter x.testBit).map (lo + ·) ++ acc := by
  induction j generalizing x lo acc with
  | zero =>
    obtain rfl : x = 1 := by
      rw [pow_zero, pow_one] at hx
      omega
    simp [bitIndicesLoop]
  | succ j ih =>
    have hlow : x % 2 ^ 2 ^ j < 2 ^ 2 ^ j := mod_lt _ (Nat.two_pow_pos _)
    have hhi : x >>> 2 ^ j < 2 ^ 2 ^ j := by
      rw [shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rwa [← pow_add, ← two_mul, ← pow_succ'])
    have hsplit : x = 2 ^ 2 ^ j * (x >>> 2 ^ j) + x % 2 ^ 2 ^ j := by
      rw [shiftRight_eq_div_pow, Nat.div_add_mod]
    have hmod (a b : ℕ) : Nat.mod a b = a % b := rfl
    have step : bitIndicesLoop (j + 1) lo x acc =
        bif Nat.beq (x % 2 ^ 2 ^ j) 0 then bitIndicesLoop j (lo + 2 ^ j) (x >>> 2 ^ j) acc
        else bif Nat.beq (x >>> 2 ^ j) 0 then bitIndicesLoop j lo (x % 2 ^ 2 ^ j) acc
        else bitIndicesLoop j lo (x % 2 ^ 2 ^ j)
          (bitIndicesLoop j (lo + 2 ^ j) (x >>> 2 ^ j) acc) := by
      have h := bitIndicesLoop_succ j lo x acc
      rw [force_eq, force_eq] at h
      simpa only [Nat.pow_eq, shiftRight_eq', Nat.add_eq, hmod] using h
    have hzero (m : ℕ) : (List.range m).filter (0 : ℕ).testBit = [] := by simp
    rw [step, pow_succ, mul_two, filter_testBit_range_add]
    by_cases hl : x % 2 ^ 2 ^ j = 0
    · have hh : x >>> 2 ^ j ≠ 0 := fun h ↦ h0 (by rw [hsplit, h, hl, mul_zero])
      rw [hl, hzero]
      simp [ih hh hhi, Function.comp_def, Nat.add_assoc]
    · by_cases hh : x >>> 2 ^ j = 0
      · rw [hh, hzero]
        simp [hl, ih hl hlow]
      · simp [hl, hh, ih hl hlow, ih hh hhi, Function.comp_def, Nat.add_assoc]

/-- `Nat.bitIndicesBelow` in the notation of ordinary arithmetic. -/
private theorem bitIndicesBelow_def (n x : ℕ) :
    bitIndicesBelow n x =
      bif Nat.beq (x % 2 ^ n) 0 then [] else bitIndicesLoop (log2 n + 1) 0 (x % 2 ^ n) [] := by
  rw [bitIndicesBelow, force_eq]
  -- `Nat.mod`, `Nat.pow` and `Nat.succ` are the functions that the notation stands for
  rfl

/-- `Nat.bitIndicesBelow n x` is the list of the numbers below `n` filtered by the bits of `x`. -/
theorem bitIndicesBelow_eq_filter_range (n x : ℕ) :
    bitIndicesBelow n x = (List.range n).filter x.testBit := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (lt_log2_self (n := n))
  have hx : x % 2 ^ n < 2 ^ n := mod_lt _ (Nat.two_pow_pos n)
  have h := filter_testBit_range_add (x % 2 ^ n) n (m + 1)
  rw [shiftRight_eq_div_pow, Nat.div_eq_of_lt hx, mod_mod] at h
  have key : (List.range n).filter x.testBit = (List.range n).filter (x % 2 ^ n).testBit :=
    List.filter_congr fun i hi ↦ by simp [testBit_mod_two_pow, List.mem_range.mp hi]
  rw [bitIndicesBelow_def, key]
  by_cases h0 : x % 2 ^ n = 0
  · simp [h0]
  · rw [bitIndicesLoop_eq h0 (hx.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)))]
    rw [Nat.add_assoc] at hm
    simp [h0, hm, h]

/-- `Nat.bitIndicesBelow n x` is the list `Nat.bitIndices` of all the set bits of the remainder of
`x` modulo `2 ^ n`. -/
theorem bitIndicesBelow_eq_bitIndices_mod (n x : ℕ) :
    bitIndicesBelow n x = (x % 2 ^ n).bitIndices := by
  rw [bitIndicesBelow_eq_filter_range]
  refine (((List.sortedLT_range n).pairwise.filter _).sortedLT.eq_of_mem_iff bitIndices_sorted
    fun i ↦ ?_)
  simp [testBit_mod_two_pow]

/-- A number is in `Nat.bitIndicesBelow n x` exactly when it is below `n` and the bit of `x` at
this position is set. -/
@[simp]
theorem mem_bitIndicesBelow {n x i : ℕ} :
    i ∈ bitIndicesBelow n x ↔ i < n ∧ x.testBit i = true := by
  rw [bitIndicesBelow_eq_filter_range, List.mem_filter, List.mem_range]

end Nat
