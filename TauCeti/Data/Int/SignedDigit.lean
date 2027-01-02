/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Basic
public import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Data.SignType.Basic
import TauCeti.Data.Int.Digits
import Mathlib.Tactic.Ring

/-!
# Signed binary digits

A tuple of signs represents an integer with weights `1, 2, 4, …`. A signed top digit
and ordinary binary lower digits suffice for the interval `[-2 ^ m, 2 ^ m]`.
Allowing negative digits at every position gives a wider range, with multiple
representations as soon as there are at least two positions.

This redundancy allows carry-free addition. Each column determines its outgoing
transfer from two raw sums, so even after adding the incoming transfer the result
depends on only three adjacent columns.
-/

public section

namespace TauCeti.SignedDigit

variable {m : ℕ}

/-- Evaluate a signed binary string, starting with the least significant digit. -/
def value (d : Fin m → SignType) : ℤ := ∑ i, (d i : ℤ) * 2 ^ (i : ℕ)

/-- The positional sum defining the value of a signed string. -/
theorem value_def (d : Fin m → SignType) : value d = ∑ i, (d i : ℤ) * 2 ^ (i : ℕ) := (rfl)

/-- The empty string represents zero. -/
@[simp] theorem value_empty (d : Fin 0 → SignType) : value d = 0 := by simp [value]

/-- Prepending a low digit doubles the old value and adds the new digit. -/
@[simp] theorem value_cons (a : SignType) (d : Fin m → SignType) :
    value (Fin.cons a d) = (a : ℤ) + value d * 2 := by
  simp [value, Fin.sum_univ_succ, pow_succ, Finset.sum_mul, mul_assoc]

private theorem exists_binary {z : ℤ} (hz : 0 ≤ z) (hlt : z < 2 ^ m) :
    ∃ d : Fin m → SignType, (∀ i, d i = 0 ∨ d i = 1) ∧ value d = z := by
  have h : z.toNat < 2 ^ m := by
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg hz, Int.natCast_pow, Nat.cast_ofNat]
    exact hlt
  obtain ⟨d, hd⟩ := finFunctionFinEquiv.surjective (⟨z.toNat, h⟩ : Fin (2 ^ m))
  let digit (a : Fin 2) : SignType := if a = 0 then 0 else 1
  have hcast : ∀ a : Fin 2, (digit a : ℤ) = a.val := by decide
  refine ⟨fun i ↦ digit (d i), fun i ↦ by simp [digit, or_not], ?_⟩
  have he : (finFunctionFinEquiv d : ℕ) = z.toNat := congrArg Fin.val hd
  rw [← Int.toNat_of_nonneg hz, ← he, finFunctionFinEquiv_apply]
  simp [value, hcast]

/-- With binary low digits and a signed top digit, the range extends from `-2 ^ m`
up to (but excluding) `2 ^ (m + 1)`. The top digit is the floor quotient.
In particular, both `-2 ^ m` and `2 ^ m` have zero remainder. -/
theorem exists_binary_low_digits {z : ℤ} (hl : -(2 ^ m) ≤ z) (hu : z < 2 ^ (m + 1)) :
    ∃ d : Fin (m + 1) → SignType, value d = z ∧
      (∀ i : Fin m, d i.castSucc = 0 ∨ d i.castSucc = 1) ∧
      (d (Fin.last m) : ℤ) = z / 2 ^ m := by
  have hp : (0 : ℤ) < 2 ^ m := pow_pos (by decide) _
  obtain ⟨d, hd, he⟩ := exists_binary (Int.emod_nonneg z hp.ne') (Int.emod_lt_of_pos z hp)
  have hlo : -1 ≤ z / 2 ^ m := (Int.le_ediv_iff_mul_le hp).2 (by simpa using hl)
  have hhi : z / 2 ^ m < 2 := (Int.ediv_lt_iff_lt_mul hp).2 (by simpa [pow_succ'] using hu)
  have hq := Int.coe_sign_of_bounds hlo (by omega)
  refine ⟨Fin.snoc d (SignType.sign (z / 2 ^ m)), ?_, by simpa using hd, by simpa using hq⟩
  simp only [value, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.val_castSucc,
    Fin.snoc_last, Fin.val_last, hq]
  rw [← value, he, add_comm, mul_comm, Int.mul_ediv_add_emod]

/-- The exact range of signed binary strings, including the empty string. -/
theorem exists_value_eq_iff (z : ℤ) :
    (∃ d : Fin m → SignType, value d = z) ↔ |z| ≤ 2 ^ m - 1 := by
  constructor
  · rintro ⟨d, rfl⟩
    apply Int.abs_sum_mul_pow_le
    intro i
    have := Int.mem_range_signType_cast_iff.mp ⟨d i, rfl⟩
    rw [abs_lt]
    omega
  · intro hz
    obtain ⟨d, _, hd⟩ := exists_binary (abs_nonneg z) (show |z| < 2 ^ m by omega)
    refine ⟨fun i ↦ SignType.sign z * d i, ?_⟩
    simpa [value, Finset.mul_sum, mul_assoc] using
      congrArg (fun t ↦ (SignType.sign z : ℤ) * t) hd

/-- The value determines every digit exactly at lengths zero and one.
At greater lengths, both `(1, 0)` and `(-1, 1)` padded with zeros represent one. -/
theorem value_injective_iff :
    Function.Injective (value (m := m)) ↔ m ≤ 1 := by
  match m with
  | 0 => exact iff_of_true (fun _ _ _ ↦ Subsingleton.elim _ _) (by decide)
  | 1 =>
    refine iff_of_true (fun x y h ↦ ?_) le_rfl
    have he : (x 0 : ℤ) = y 0 := by simpa [value] using h
    funext i
    rw [Subsingleton.elim i 0]
    exact SignType.coe_injective he
  | m + 2 =>
    rw [iff_false_intro (show ¬m + 2 ≤ 1 by omega), iff_false]
    intro h
    let d : Fin m → SignType := 0
    have he := h (a₁ := Fin.cons 1 (Fin.cons 0 d)) (a₂ := Fin.cons (-1) (Fin.cons 1 d)) (by
      simp only [value_cons, SignType.coe_neg_one, SignType.coe_zero, SignType.coe_one]
      omega)
    simpa using congrFun he 0

/-! ## Carry-free addition -/

/-- The raw column sum, extended by zero at both ends. -/
def column (x y : Fin m → SignType) (i : ℤ) : ℤ :=
  if h : 0 ≤ i ∧ i < m then
    (x ⟨i.toNat, by omega⟩ : ℤ) + y ⟨i.toNat, by omega⟩
  else 0

/-- A column inside the strings is the sum of the two digits there. -/
@[simp] theorem column_apply (x y : Fin m → SignType) (i : Fin m) :
    column x y i = (x i : ℤ) + y i := by
  simp [column, i.isLt]

/-- Columns below the low digit vanish. -/
@[simp] theorem column_of_neg (x y : Fin m → SignType) {i : ℤ} (hi : i < 0) :
    column x y i = 0 := by simp [column, not_le.mpr hi]

/-- Columns past the high digit vanish. -/
@[simp] theorem column_of_le (x y : Fin m → SignType) {i : ℤ} (hi : m ≤ i) :
    column x y i = 0 := by simp [column, not_lt.mpr hi]

/-- Transfer to the next higher column. A sum of magnitude one transfers only when
the preceding sum has the same strict sign. The interim digit is `s - 2 * transfer s p`. -/
def transfer (s p : ℤ) : ℤ :=
  if s = 2 ∨ (s = 1 ∧ 1 ≤ p) then 1
  else if s = -2 ∨ (s = -1 ∧ p ≤ -1) then -1 else 0

/-- A sum of two always transfers one. -/
@[simp] theorem transfer_two (p : ℤ) : transfer 2 p = 1 := by simp [transfer]

/-- A sum of one transfers precisely after a positive sum. -/
@[simp] theorem transfer_one (p : ℤ) : transfer 1 p = if 1 ≤ p then 1 else 0 := by
  simp [transfer]

/-- A zero column sum produces no transfer. -/
@[simp] theorem transfer_zero (p : ℤ) : transfer 0 p = 0 := by simp [transfer]

/-- A sum of minus one transfers precisely after a negative sum. -/
@[simp] theorem transfer_neg_one (p : ℤ) : transfer (-1) p = if p ≤ -1 then -1 else 0 := by
  simp [transfer]

/-- A sum of minus two always transfers minus one. -/
@[simp] theorem transfer_neg_two (p : ℤ) : transfer (-2) p = -1 := by simp [transfer]

/-- Add two strings with one extra position for the final transfer. Each output digit
uses the current column and the two preceding columns. -/
def add (x y : Fin m → SignType) (i : Fin (m + 1)) : SignType :=
  let s := column x y
  let j : ℤ := i
  SignType.sign (s j - 2 * transfer (s j) (s (j - 1)) + transfer (s (j - 1)) (s (j - 2)))

/-- The output digit uses the current interim digit and the transfer from the preceding
position. The extra position receives just the final transfer. -/
theorem add_apply (x y : Fin m → SignType) (i : Fin (m + 1)) :
    add x y i = SignType.sign (column x y i -
      2 * transfer (column x y i) (column x y ((i : ℤ) - 1)) +
      transfer (column x y ((i : ℤ) - 1)) (column x y ((i : ℤ) - 2))) := (rfl)

/-- Every column sum lies between minus two and two, including the padded columns. -/
theorem column_bounds (x y : Fin m → SignType) (i : ℤ) :
    -2 ≤ column x y i ∧ column x y i ≤ 2 := by
  unfold column
  split
  · have hx := Int.mem_range_signType_cast_iff.mp ⟨x ⟨i.toNat, by omega⟩, rfl⟩
    have hy := Int.mem_range_signType_cast_iff.mp ⟨y ⟨i.toNat, by omega⟩, rfl⟩
    omega
  · decide

/-- The interim digit plus the incoming transfer is already a signed digit.
Taking its sign in `add` therefore preserves its exact integer value. -/
theorem coe_add (x y : Fin m → SignType) (i : Fin (m + 1)) :
    (add x y i : ℤ) = column x y i - 2 * transfer (column x y i) (column x y ((i : ℤ) - 1)) +
      transfer (column x y ((i : ℤ) - 1)) (column x y ((i : ℤ) - 2)) := by
  have hs := column_bounds x y i
  rw [add_apply]
  apply Int.coe_sign_of_bounds <;> unfold transfer <;> split_ifs <;> omega

/-- Equal raw sums at the three positions ending at `i` give equal output digits at `i`,
including at the two ends of a string. -/
theorem add_eq_of_column_sums_eq {x y x' y' : Fin m → SignType} (i : Fin (m + 1))
    (h : ∀ j : Fin m, j.val ≤ i.val → i.val ≤ j.val + 2 →
      (x j : ℤ) + y j = (x' j : ℤ) + y' j) :
    add x y i = add x' y' i := by
  have he (k : ℤ) (hl : (i.val : ℤ) - 2 ≤ k) (hu : k ≤ i.val) :
      column x y k = column x' y' k := by
    unfold column
    split
    · exact h ⟨k.toNat, by omega⟩ (by simp only; omega) (by simp only; omega)
    · rfl
  simp only [add, he i (by omega) (by omega), he ((i : ℤ) - 1) (by omega) (by omega),
    he ((i : ℤ) - 2) (by omega) (by omega)]

/-- Carry-free addition preserves the sum of the values. The transfer terms telescope,
with zero incoming transfer at the low end and zero outgoing transfer above the extra digit. -/
@[simp] theorem value_add (x y : Fin m → SignType) : value (add x y) = value x + value y := by
  let s := column x y
  let t (i : ℕ) := transfer (s ((i : ℤ) - 1)) (s ((i : ℤ) - 2)) * 2 ^ i
  have step (i : Fin (m + 1)) :
      (add x y i : ℤ) * 2 ^ i.val = s i * 2 ^ i.val + (t i - t (i.val + 1)) := by
    rw [coe_add]
    simp only [t, s, Int.natCast_add, Int.natCast_one, add_sub_cancel_right, pow_succ,
      show (i.val : ℤ) + 1 - 2 = (i.val : ℤ) - 1 by omega]
    ring
  have top : s m = 0 := by simp [s]
  have h0 : t 0 = 0 := by simp [t, transfer, s, column]
  have hm : t (m + 1) = 0 := by simp [t, top]
  unfold value
  simp_rw [step]
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i ↦ t i - t (i + 1)),
    Finset.sum_range_sub']
  simp only [h0, hm, sub_zero, add_zero]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, top, zero_mul, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [s, add_mul]

end TauCeti.SignedDigit
