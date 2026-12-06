/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.EgyptianFraction
public import TauCeti.NumberTheory.EgyptianFraction.Greedy.Step
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.NormNum

/-!
# Finite Fibonacci–Sylvester expansions

The greedy algorithm of Fibonacci and Sylvester writes a positive rational number `r` as a sum of
unit fractions: it takes the largest unit fraction `1 / c` with `1 / c ≤ r`, that is
`c = ⌈1 / r⌉`, and continues with the remainder `r - 1 / c`. It stops after at most `num r`
steps.

This file defines the list `Rat.greedyDenominators r` of the denominators it produces, which is
empty for `r ≤ 0`, and the relation `Rat.IsGreedyExpansion r l` that characterises it: every
remainder before the end is positive, each entry is the ceiling of the reciprocal of the remainder
before it, and the remainder after the last entry is not positive.

## Main definitions

* `Rat.greedyDenominators r`: the denominators of the greedy expansion of `r`.
* `Rat.IsGreedyExpansion r l`: the list `l` satisfies the equations of the greedy algorithm
  for `r`.

## Main results

* `Rat.isGreedyExpansion_iff_eq_greedyDenominators`: a list is a greedy expansion of `r` exactly
  when it is `greedyDenominators r`, so the greedy expansion exists and is unique.
* `Rat.sum_map_one_div_greedyDenominators`: for `0 ≤ r`, the reciprocals of the greedy
  denominators sum to `r`.
* `Rat.length_greedyDenominators_le`: the number of terms is at most the numerator of `r`.
* `Rat.pairwise_lt_greedyDenominators`: for `r ≤ 1` the greedy denominators are strictly
  increasing.
* `Rat.isEgyptianExpansion_toFinset_greedyDenominators`: for `0 ≤ r ≤ 1` they are an Egyptian
  fraction expansion of `r`.

## References

* E. Errthum, *A division algorithm approach to `p`-adic Sylvester expansions*, §3, Theorem 3.3
  (arXiv:1508.01503).
* Ji Hoon Chun, *Egyptian fractions, Sylvester's sequence, and the Erdős–Straus conjecture*,
  §§1.4.1–1.4.2.
-/

public section

open TauCeti

namespace Rat

variable {r : ℚ} {l : List ℕ} {c d : ℕ}

/-- The denominators of the greedy (Fibonacci–Sylvester) expansion of `r`: for `r > 0` the first
is `⌈1 / r⌉` and the others are those of the remainder `r - 1 / ⌈1 / r⌉`; for `r ≤ 0` the list is
empty. -/
def greedyDenominators (r : ℚ) : List ℕ :=
  if h : 0 < r then ⌈r⁻¹⌉₊ :: greedyDenominators (r - 1 / (⌈r⁻¹⌉₊ : ℚ)) else []
termination_by r.num.toNat
decreasing_by
  have hlt := num_sub_one_div_natCeil_inv_lt r h
  have hnum : 0 < r.num := Rat.num_pos.2 h
  omega

/-- The greedy expansion of a number that is not positive is empty. -/
theorem greedyDenominators_of_nonpos (hr : r ≤ 0) : greedyDenominators r = [] := by
  rw [greedyDenominators]
  split_ifs with h
  · exact absurd h hr.not_gt
  · rfl

/-- The first greedy denominator of `r > 0` is `⌈1 / r⌉`, and the others are the greedy
denominators of the remainder. -/
theorem greedyDenominators_of_pos (hr : 0 < r) :
    greedyDenominators r = ⌈r⁻¹⌉₊ :: greedyDenominators (r - 1 / (⌈r⁻¹⌉₊ : ℚ)) := by
  rw [greedyDenominators]
  split_ifs
  rfl

/-- The greedy expansion is empty exactly for `r ≤ 0`. -/
@[simp]
theorem greedyDenominators_eq_nil_iff : greedyDenominators r = [] ↔ r ≤ 0 := by
  refine ⟨fun h ↦ ?_, greedyDenominators_of_nonpos⟩
  by_contra hr
  rw [greedyDenominators_of_pos (not_le.1 hr)] at h
  exact List.cons_ne_nil _ _ h

/-- A number with a nonempty greedy expansion is positive. -/
theorem pos_of_greedyDenominators_ne_nil (h : greedyDenominators r ≠ []) : 0 < r :=
  not_le.1 (mt greedyDenominators_eq_nil_iff.2 h)

/-- **Induction along the greedy algorithm.** A property of rational numbers that holds for every
`r ≤ 0`, and holds for `r > 0` whenever it holds for the greedy remainder `r - 1 / ⌈1 / r⌉`, holds
for every rational number. -/
@[elab_as_elim]
theorem greedy_induction {P : ℚ → Prop} (nonpos : ∀ r, r ≤ 0 → P r)
    (pos : ∀ r, 0 < r → P (r - 1 / (⌈r⁻¹⌉₊ : ℚ)) → P r) (r : ℚ) : P r := by
  induction hn : r.num.toNat using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    rcases le_or_gt r 0 with hr | hr
    · exact nonpos r hr
    · refine pos r hr (ih _ ?_ _ rfl)
      have hlt := num_sub_one_div_natCeil_inv_lt r hr
      have hnum : 0 < r.num := Rat.num_pos.2 hr
      omega

/-- The greedy denominators are positive. -/
theorem pos_of_mem_greedyDenominators (hd : d ∈ greedyDenominators r) : 0 < d := by
  induction r using greedy_induction with
  | nonpos r hr =>
    rw [greedyDenominators_of_nonpos hr] at hd
    exact absurd hd List.not_mem_nil
  | pos r hr ih =>
    rw [greedyDenominators_of_pos hr, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact Nat.ceil_pos.2 (inv_pos.2 hr)
    · exact ih hd

/-- **The reciprocals of the greedy denominators of `r ≥ 0` sum to `r`.** -/
theorem sum_map_one_div_greedyDenominators (hr : 0 ≤ r) :
    ((greedyDenominators r).map fun c : ℕ ↦ (1 : ℚ) / c).sum = r := by
  induction r using greedy_induction with
  | nonpos r h0 =>
    rw [greedyDenominators_of_nonpos h0, List.map_nil, List.sum_nil]
    exact le_antisymm hr h0
  | pos r h0 ih =>
    rw [greedyDenominators_of_pos h0, List.map_cons, List.sum_cons,
      ih (sub_one_div_natCeil_inv_nonneg h0), add_sub_cancel]

/-- **The greedy expansion of `r` has at most `num r` terms.** -/
theorem length_greedyDenominators_le (r : ℚ) : (greedyDenominators r).length ≤ r.num.toNat := by
  induction r using greedy_induction with
  | nonpos r h0 =>
    rw [greedyDenominators_of_nonpos h0, List.length_nil]
    exact Nat.zero_le _
  | pos r h0 ih =>
    have hlt := num_sub_one_div_natCeil_inv_lt r h0
    have hnum : 0 < r.num := Rat.num_pos.2 h0
    rw [greedyDenominators_of_pos h0, List.length_cons]
    omega

/-- Every greedy denominator of `r` is at least the first one, `⌈1 / r⌉`. -/
theorem natCeil_inv_le_of_mem_greedyDenominators (hd : d ∈ greedyDenominators r) :
    ⌈r⁻¹⌉₊ ≤ d := by
  induction r using greedy_induction generalizing d with
  | nonpos r hr =>
    rw [greedyDenominators_of_nonpos hr] at hd
    exact absurd hd List.not_mem_nil
  | pos r hr ih =>
    rw [greedyDenominators_of_pos hr, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact le_rfl
    rcases le_or_gt r 1 with hr1 | hr1
    · -- `d` is a greedy denominator of the remainder, which is positive.
      have hpos : 0 < r - 1 / (⌈r⁻¹⌉₊ : ℚ) :=
        pos_of_greedyDenominators_ne_nil (List.ne_nil_of_mem hd)
      exact (natCeil_inv_lt_natCeil_inv_sub hr1 hpos).le.trans (ih hd)
    · -- For `r > 1` the first denominator is `1`.
      have h1 : ⌈r⁻¹⌉₊ ≤ 1 :=
        Nat.ceil_le.2 (by rw [Nat.cast_one]; exact (inv_lt_one_of_one_lt₀ hr1).le)
      exact h1.trans (pos_of_mem_greedyDenominators hd)

/-- **For `r ≤ 1` the greedy denominators are strictly increasing.** -/
theorem pairwise_lt_greedyDenominators (hr1 : r ≤ 1) :
    (greedyDenominators r).Pairwise (· < ·) := by
  induction r using greedy_induction with
  | nonpos r hr =>
    rw [greedyDenominators_of_nonpos hr]
    exact List.Pairwise.nil
  | pos r hr ih =>
    have hle : r - 1 / (⌈r⁻¹⌉₊ : ℚ) ≤ 1 :=
      (sub_le_self _ (by positivity)).trans hr1
    rw [greedyDenominators_of_pos hr]
    refine List.pairwise_cons.2 ⟨fun d hd ↦ ?_, ih hle⟩
    have hpos : 0 < r - 1 / (⌈r⁻¹⌉₊ : ℚ) :=
      pos_of_greedyDenominators_ne_nil (List.ne_nil_of_mem hd)
    exact (natCeil_inv_lt_natCeil_inv_sub hr1 hpos).trans_le
      (natCeil_inv_le_of_mem_greedyDenominators hd)

/-- **The greedy expansion of `0 ≤ r ≤ 1` is an Egyptian fraction expansion**: its denominators
are distinct positive integers whose reciprocals sum to `r`. -/
theorem isEgyptianExpansion_toFinset_greedyDenominators (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsEgyptianExpansion r (greedyDenominators r).toFinset := by
  refine isEgyptianExpansion_iff.2
    ⟨fun h ↦ (pos_of_mem_greedyDenominators (List.mem_toFinset.1 h)).ne' rfl, ?_⟩
  exact (List.sum_toFinset (fun c : ℕ ↦ (1 : ℚ) / c)
    ((pairwise_lt_greedyDenominators hr1).imp ne_of_lt)).trans
    (sum_map_one_div_greedyDenominators hr0)

/-- The greedy expansion of `1 / n` is the single denominator `n`. -/
theorem greedyDenominators_one_div {n : ℕ} (hn : n ≠ 0) :
    greedyDenominators (1 / (n : ℚ)) = [n] := by
  have hpos : (0 : ℚ) < 1 / n := one_div_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  rw [greedyDenominators_of_pos hpos, one_div, inv_inv, Nat.ceil_natCast, ← one_div, sub_self,
    greedyDenominators_of_nonpos le_rfl]

/-! ### The relation that characterises the greedy expansion -/

/-- `l` is a greedy expansion of `r`: every entry of `l` is the ceiling of the reciprocal of the
remainder before it, these remainders are positive, and the remainder after the last entry is not
positive. In particular the empty list is a greedy expansion of `r` exactly when `r ≤ 0`. -/
def IsGreedyExpansion : ℚ → List ℕ → Prop
  | r, [] => r ≤ 0
  | r, c :: l => 0 < r ∧ ⌈r⁻¹⌉₊ = c ∧ IsGreedyExpansion (r - 1 / (c : ℚ)) l

@[simp]
theorem isGreedyExpansion_nil : IsGreedyExpansion r [] ↔ r ≤ 0 := Iff.rfl

@[simp]
theorem isGreedyExpansion_cons :
    IsGreedyExpansion r (c :: l) ↔
      0 < r ∧ ⌈r⁻¹⌉₊ = c ∧ IsGreedyExpansion (r - 1 / (c : ℚ)) l := Iff.rfl

/-- **Existence and uniqueness of the greedy expansion.** A list is a greedy expansion of `r`
exactly when it is the list of the greedy denominators of `r`. -/
theorem isGreedyExpansion_iff_eq_greedyDenominators :
    IsGreedyExpansion r l ↔ l = greedyDenominators r := by
  induction l generalizing r with
  | nil => rw [isGreedyExpansion_nil, eq_comm, greedyDenominators_eq_nil_iff]
  | cons c l ih =>
    rw [isGreedyExpansion_cons]
    constructor
    · rintro ⟨hr, rfl, h⟩
      rw [greedyDenominators_of_pos hr, ih.1 h]
    · intro h
      have hr : 0 < r := pos_of_greedyDenominators_ne_nil (h ▸ List.cons_ne_nil c l)
      rw [greedyDenominators_of_pos hr, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact ⟨hr, rfl, ih.2 h⟩

/-- The list of the greedy denominators of `r` is a greedy expansion of `r`. -/
theorem isGreedyExpansion_greedyDenominators (r : ℚ) :
    IsGreedyExpansion r (greedyDenominators r) :=
  isGreedyExpansion_iff_eq_greedyDenominators.2 rfl

/-- The reciprocals of the entries of a greedy expansion of `r ≥ 0` sum to `r`. -/
theorem IsGreedyExpansion.sum_map_one_div (h : IsGreedyExpansion r l) (hr : 0 ≤ r) :
    (l.map fun c : ℕ ↦ (1 : ℚ) / c).sum = r := by
  rw [isGreedyExpansion_iff_eq_greedyDenominators.1 h]
  exact sum_map_one_div_greedyDenominators hr

/-! ### Examples -/

/-- `4 / 13 = 1 / 4 + 1 / 18 + 1 / 468`. -/
example : greedyDenominators (4 / 13) = [4, 18, 468] := by
  rw [eq_comm, ← isGreedyExpansion_iff_eq_greedyDenominators]
  norm_num [Nat.ceil_eq_iff]

/-- `2 / 7 = 1 / 4 + 1 / 28`. -/
example : greedyDenominators (2 / 7) = [4, 28] := by
  rw [eq_comm, ← isGreedyExpansion_iff_eq_greedyDenominators]
  norm_num [Nat.ceil_eq_iff]

/-- `5 / 31` has five greedy terms, although `5 / 31 = 1 / 7 + 1 / 62 + 1 / 434`: the greedy
expansion need not be the shortest. -/
example : greedyDenominators (5 / 31) = [7, 55, 3979, 23744683, 1127619917796295] := by
  rw [eq_comm, ← isGreedyExpansion_iff_eq_greedyDenominators]
  norm_num [Nat.ceil_eq_iff]

/-- The greedy expansion of `2` is `1 + 1`: for `r > 1` the denominators need not be distinct. -/
example : greedyDenominators 2 = [1, 1] := by
  rw [eq_comm, ← isGreedyExpansion_iff_eq_greedyDenominators]
  norm_num [Nat.ceil_eq_iff]

end Rat
