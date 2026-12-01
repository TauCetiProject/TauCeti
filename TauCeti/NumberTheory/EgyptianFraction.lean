/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-!
# Egyptian fraction expansions

An *Egyptian fraction expansion* of a rational number `r` is a finite set `D` of positive integers
with `∑ d ∈ D, 1 / d = r`. The denominators are distinct because `D` is a set: `1 / 3 + 1 / 3` is
not an Egyptian fraction expansion of `2 / 3`.

The empty set is an expansion of `0` and of nothing else; `{n}` is an expansion of `1 / n` for
`n ≠ 0`; a disjoint union of expansions of `r` and `s` is an expansion of `r + s`; and the
identity `1 / n = 1 / (n + 1) + 1 / (n (n + 1))` replaces a denominator `n ≠ 1` by two larger
ones. A nonempty expansion has a positive sum.

## Main definitions

* `Rat.IsEgyptianExpansion r D`: `D` is a finite set of positive integers whose reciprocals sum
  to `r`.

## Main results

* `Rat.isEgyptianExpansion_empty_iff`, `Rat.isEgyptianExpansion_singleton_iff`: the expansions
  with no denominator and with one denominator.
* `Rat.IsEgyptianExpansion.union`: disjoint expansions add.
* `Rat.isEgyptianExpansion_insert_iff`, `Rat.IsEgyptianExpansion.insert`: adjoining one new
  denominator `n` adds `1 / n`.
* `Rat.IsEgyptianExpansion.split`: replacing `n ≠ 1` by `n + 1` and `n (n + 1)`.
* `Rat.IsEgyptianExpansion.pos_iff`, `Rat.isEgyptianExpansion_zero_iff`: an expansion is nonempty
  exactly when its sum is positive, and `0` has only the empty expansion.

## References

* J. H. Chun, *Egyptian fractions, Sylvester's sequence, and the Erdős–Straus conjecture*, §1.1.
-/

public section

open Finset

namespace Rat

variable {r s : ℚ} {D E : Finset ℕ} {n : ℕ}

/-- `D` is an Egyptian fraction expansion of `r`: a finite set of positive integers whose
reciprocals sum to `r`. -/
def IsEgyptianExpansion (r : ℚ) (D : Finset ℕ) : Prop :=
  0 ∉ D ∧ ∑ d ∈ D, (1 : ℚ) / d = r

/-- The defining property of an Egyptian fraction expansion. -/
theorem isEgyptianExpansion_iff :
    IsEgyptianExpansion r D ↔ 0 ∉ D ∧ ∑ d ∈ D, (1 : ℚ) / d = r :=
  Iff.rfl

/-- An Egyptian fraction expansion, with the sum written through inverses. -/
theorem isEgyptianExpansion_iff_sum_inv :
    IsEgyptianExpansion r D ↔ 0 ∉ D ∧ ∑ d ∈ D, (d : ℚ)⁻¹ = r := by
  simp only [isEgyptianExpansion_iff, one_div]

instance : Decidable (IsEgyptianExpansion r D) :=
  inferInstanceAs (Decidable (0 ∉ D ∧ ∑ d ∈ D, (1 : ℚ) / d = r))

namespace IsEgyptianExpansion

/-- The denominators of an Egyptian fraction expansion are nonzero. -/
theorem zero_notMem (h : IsEgyptianExpansion r D) : 0 ∉ D :=
  h.1

/-- The reciprocals of the denominators of an Egyptian fraction expansion of `r` sum to `r`. -/
theorem sum_eq (h : IsEgyptianExpansion r D) : ∑ d ∈ D, (1 : ℚ) / d = r :=
  h.2

/-- Every denominator of an Egyptian fraction expansion is positive. -/
theorem pos_of_mem (h : IsEgyptianExpansion r D) (hn : n ∈ D) : 0 < n :=
  Nat.pos_of_ne_zero fun h0 ↦ h.zero_notMem (h0 ▸ hn)

/-- The sum of an Egyptian fraction expansion is nonnegative. -/
theorem nonneg (h : IsEgyptianExpansion r D) : 0 ≤ r :=
  h.sum_eq ▸ sum_nonneg fun _ _ ↦ one_div_nonneg.2 (Nat.cast_nonneg _)

/-- An Egyptian fraction expansion is nonempty exactly when its sum is positive. -/
theorem pos_iff (h : IsEgyptianExpansion r D) : 0 < r ↔ D.Nonempty := by
  constructor
  · intro hr
    by_contra hD
    rw [not_nonempty_iff_eq_empty] at hD
    have h0 := h.sum_eq
    rw [hD, sum_empty] at h0
    exact hr.ne h0
  · intro hD
    rw [← h.sum_eq]
    exact sum_pos (fun d hd ↦ one_div_pos.2 (Nat.cast_pos.2 (h.pos_of_mem hd))) hD

/-- Disjoint Egyptian fraction expansions of `r` and `s` combine to an expansion of `r + s`. -/
theorem union (hr : IsEgyptianExpansion r D) (hs : IsEgyptianExpansion s E)
    (h : Disjoint D E) : IsEgyptianExpansion (r + s) (D ∪ E) :=
  ⟨fun h0 ↦ (mem_union.1 h0).elim hr.zero_notMem hs.zero_notMem, by
    rw [sum_union h, hr.sum_eq, hs.sum_eq]⟩

/-- **Splitting a denominator.** If `n ≠ 1` is a denominator of an Egyptian fraction expansion of
`r` and neither `n + 1` nor `n (n + 1)` is, then replacing `n` by `n + 1` and `n (n + 1)` gives
another expansion of `r`, since `1 / n = 1 / (n + 1) + 1 / (n (n + 1))`. -/
theorem split (h : IsEgyptianExpansion r D) (hn : n ∈ D) (hn1 : n ≠ 1) (h1 : n + 1 ∉ D)
    (h2 : n * (n + 1) ∉ D) :
    IsEgyptianExpansion r (insert (n + 1) (insert (n * (n + 1)) (D.erase n))) := by
  have hn0 : n ≠ 0 := (h.pos_of_mem hn).ne'
  have hne : n + 1 ≠ n * (n + 1) := fun he ↦ hn1 (by
    have h3 : 1 * (n + 1) = n * (n + 1) := by rwa [one_mul]
    exact (Nat.eq_of_mul_eq_mul_right n.succ_pos h3).symm)
  have h1' : n + 1 ∉ insert (n * (n + 1)) (D.erase n) := fun hm ↦
    (mem_insert.1 hm).elim hne fun hm' ↦ h1 (mem_of_mem_erase hm')
  have h2' : n * (n + 1) ∉ D.erase n := fun hm ↦ h2 (mem_of_mem_erase hm)
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · rcases mem_insert.1 h0 with h0 | h0
    · exact n.succ_ne_zero h0.symm
    rcases mem_insert.1 h0 with h0 | h0
    · exact mul_ne_zero hn0 n.succ_ne_zero h0.symm
    · exact h.zero_notMem (mem_of_mem_erase h0)
  · have hsum := h.sum_eq
    rw [← add_sum_erase D _ hn] at hsum
    rw [sum_insert h1', sum_insert h2', ← hsum, ← add_assoc]
    congr 1
    have hn0' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn0
    have hn1' : (n : ℚ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    push_cast
    field_simp

end IsEgyptianExpansion

/-- The empty set is an Egyptian fraction expansion of `0` and of no other number. -/
@[simp]
theorem isEgyptianExpansion_empty_iff : IsEgyptianExpansion r ∅ ↔ r = 0 := by
  simp [isEgyptianExpansion_iff, eq_comm]

/-- The only Egyptian fraction expansion of `0` is the empty one. -/
@[simp]
theorem isEgyptianExpansion_zero_iff : IsEgyptianExpansion 0 D ↔ D = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isEgyptianExpansion_empty_iff.2 rfl⟩
  have hD := h.pos_iff
  rwa [lt_self_iff_false, false_iff, not_nonempty_iff_eq_empty] at hD

/-- `{n}` is an Egyptian fraction expansion of `r` exactly when `n ≠ 0` and `r = 1 / n`. -/
@[simp]
theorem isEgyptianExpansion_singleton_iff :
    IsEgyptianExpansion r {n} ↔ n ≠ 0 ∧ r = 1 / n := by
  simp [isEgyptianExpansion_iff, eq_comm]

/-- For `n ≠ 0`, `{n}` is an Egyptian fraction expansion of `1 / n`. -/
theorem isEgyptianExpansion_singleton (hn : n ≠ 0) : IsEgyptianExpansion (1 / n) {n} :=
  isEgyptianExpansion_singleton_iff.2 ⟨hn, rfl⟩

/-- **Adjoining one denominator.** For `n ∉ D`, `insert n D` is an Egyptian fraction expansion of
`r` exactly when `n ≠ 0` and `D` is one of `r - 1 / n`. -/
theorem isEgyptianExpansion_insert_iff (hn : n ∉ D) :
    IsEgyptianExpansion r (insert n D) ↔ n ≠ 0 ∧ IsEgyptianExpansion (r - 1 / n) D := by
  rw [isEgyptianExpansion_iff, isEgyptianExpansion_iff, mem_insert, sum_insert hn, not_or,
    eq_sub_iff_add_eq', eq_comm (a := 0)]
  tauto

/-- Adjoining a new nonzero denominator `n` to an expansion of `r` gives an expansion of
`r + 1 / n`. -/
theorem IsEgyptianExpansion.insert (h : IsEgyptianExpansion r D) (hn : n ∉ D) (h0 : n ≠ 0) :
    IsEgyptianExpansion (r + 1 / n) (insert n D) :=
  (isEgyptianExpansion_insert_iff hn).2 ⟨h0, by rwa [add_sub_cancel_right]⟩

/-! ### Examples -/

/-- `5 / 6 = 1 / 2 + 1 / 3` and `1 = 1 / 2 + 1 / 3 + 1 / 6`. -/
example : IsEgyptianExpansion (5 / 6) {2, 3} ∧ IsEgyptianExpansion 1 {2, 3, 6} := by
  decide +kernel

/-- `{3}` is not an Egyptian fraction expansion of `2 / 3`: the repetition `1 / 3 + 1 / 3` is not
allowed, because the denominators form a set. -/
example : ¬IsEgyptianExpansion (2 / 3) {3} := by
  decide +kernel

/-- `{1}` is an expansion of `1`, but replacing `1` by `1 + 1` and `1 * (1 + 1)`, which are the
same number, gives `{2}`, an expansion of `1 / 2`: the splitting step needs `n ≠ 1`. -/
example : IsEgyptianExpansion 1 {1} ∧ IsEgyptianExpansion (1 / 2)
    (insert (1 + 1) (insert (1 * (1 + 1)) (({1} : Finset ℕ).erase 1))) := by
  decide +kernel

/-- Splitting `2` in `1 / 2 + 1 / 3 + 1 / 7 + 1 / 42 = 1` is not allowed (`3` is already a
denominator), but splitting `3` is: `1 = 1 / 2 + 1 / 4 + 1 / 12 + 1 / 7 + 1 / 42`. -/
example : IsEgyptianExpansion 1 {2, 4, 12, 7, 42} := by
  decide +kernel

end Rat
