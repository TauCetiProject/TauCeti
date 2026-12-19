/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.MinMax
import Mathlib.Tactic.Abel

/-!
# The Lindley recursion

In a single-server queue served in order of arrival, let `ξ n` be the service time of the `n`-th
customer minus the time between the arrivals of the `n`-th and the `(n + 1)`-st customer. The
waiting times satisfy the **Lindley recursion** `W (n + 1) = max (W n + ξ n) 0`. This file studies
the recursion for an arbitrary sequence `ξ` with values in a linearly ordered additive monoid or
group (for example `ℝ` or `ℤ`), with no probability.

Write `S n = ∑ i ∈ range n, ξ i` for the walk of the increments, so that `S 0 = 0`.

## Main definitions

* `TauCeti.lindley w ξ`: the recursion with initial value `w` driven by `ξ`.

## Main statements

* `TauCeti.lindley_nonneg`, `TauCeti.lindley_left_mono`, `TauCeti.add_sum_range_le_lindley`:
  the recursion started at `w ≥ 0` is nonnegative, the recursion is monotone in `w`, and
  `w + S n ≤ lindley w ξ n` for every `w`.
* `TauCeti.lindley_eq_max_sup'`: **Lindley's pathwise identity**. For `w ≥ 0`,
  `lindley w ξ n` is the maximum of `w + S n` and of the sums `ξ k + ... + ξ (n - 1)` over
  `0 ≤ k ≤ n`. The second term is `lindley 0 ξ n` (`TauCeti.lindley_zero_left_eq_sup'`), which
  is also the running maximum of the reversed increments
  (`TauCeti.lindley_zero_left_eq_sup'_sum_range_reflect`).
* `TauCeti.lindley_solves_skorokhod_and_unique`: the **discrete Skorokhod problem**. For `w ≥ 0`
  the recursion is the unique nonnegative `z = w + S + l` with a regulator `l` that starts at
  `0`, is nondecreasing and increases only at times when `z` is `0`.

## References

* Ivo Adan and Jacques Resing, *Queueing Systems*, lecture notes, Eindhoven University of
  Technology, posted on I. Adan's page (`www.win.tue.nl/~iadan/queueing.pdf`): §7.5, equation
  (7.10), p. 68 (the recursion, called Lindley's equation).
* Rick Durrett, *Probability: Theory and Examples*, version 5 of 11 January 2019, posted on the
  author's page at Duke University (`services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf`):
  Example 5.8.3, p. 323 (the recursion), and Exercise 5.8.6 (i) and (ii), p. 330 (the pathwise
  identity for `w = 0`).
-/

public section

open Finset

namespace TauCeti

variable {α : Type*}

section Def

variable [Add α] [Zero α] [Max α]

/-- The **Lindley recursion** with initial value `w` driven by the sequence `ξ`:
`lindley w ξ 0 = w` and `lindley w ξ (n + 1) = max (lindley w ξ n + ξ n) 0`. -/
def lindley (w : α) (ξ : ℕ → α) : ℕ → α
  | 0 => w
  | n + 1 => max (lindley w ξ n + ξ n) 0

/-- The Lindley recursion starts at its initial value. -/
@[simp]
theorem lindley_zero (w : α) (ξ : ℕ → α) : lindley w ξ 0 = w := by
  rw [lindley]

/-- One step of the Lindley recursion. -/
@[simp]
theorem lindley_succ (w : α) (ξ : ℕ → α) (n : ℕ) :
    lindley w ξ (n + 1) = max (lindley w ξ n + ξ n) 0 := by
  rw [lindley]

end Def

section SemilatticeSup

variable [Add α] [Zero α] [SemilatticeSup α]

/-- After the first step the Lindley recursion is nonnegative, for every initial value. -/
theorem lindley_succ_nonneg (w : α) (ξ : ℕ → α) (n : ℕ) : 0 ≤ lindley w ξ (n + 1) := by
  rw [lindley_succ]
  exact le_sup_right

/-- The Lindley recursion started at `w ≥ 0` is nonnegative. -/
theorem lindley_nonneg {w : α} (hw : 0 ≤ w) (ξ : ℕ → α) : ∀ n, 0 ≤ lindley w ξ n
  | 0 => by rwa [lindley_zero]
  | n + 1 => lindley_succ_nonneg w ξ n

/-- The Lindley recursion at time `n` is monotone in the initial value. -/
theorem lindley_left_mono [AddRightMono α] (ξ : ℕ → α) (n : ℕ) :
    Monotone fun w ↦ lindley w ξ n := by
  intro v w hvw
  induction n with
  | zero => simpa only [lindley_zero] using hvw
  | succ n ih =>
    simpa only [lindley_succ] using sup_le_sup (add_le_add_left ih (ξ n)) le_rfl

end SemilatticeSup

section OrderedAddCommMonoidSup

variable [AddCommMonoid α] [SemilatticeSup α] [IsOrderedAddMonoid α]

/-- The Lindley recursion lies above the walk started at the initial value. -/
theorem add_sum_range_le_lindley (w : α) (ξ : ℕ → α) (n : ℕ) :
    w + ∑ i ∈ range n, ξ i ≤ lindley w ξ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, lindley_succ]
    exact le_sup_of_le_left (add_le_add_left ih _)

end OrderedAddCommMonoidSup

section OrderedAddCommMonoid

variable [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- The Lindley recursion started at `0` is the maximum over `0 ≤ k ≤ n` of the sums
`ξ k + ... + ξ (n - 1)` (the empty sum, `k = n`, is `0`). -/
theorem lindley_zero_left_eq_sup' (ξ : ℕ → α) (n : ℕ) :
    lindley 0 ξ n =
      (range (n + 1)).sup' nonempty_range_add_one fun k ↦ ∑ i ∈ Ico k n, ξ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lindley_succ, ih]
    apply le_antisymm
    · obtain ⟨k, hk, hkeq⟩ :=
        exists_mem_eq_sup' nonempty_range_add_one fun k ↦ ∑ i ∈ Ico k n, ξ i
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [hkeq]
      refine max_le ?_ ?_
      · rw [← sum_Ico_succ_top hkn]
        exact le_sup'_of_le _ (mem_range.mpr (by omega)) le_rfl
      · exact le_sup'_of_le _ (self_mem_range_succ (n + 1)) (by simp)
    · refine sup'_le _ _ fun k hk ↦ ?_
      obtain hkn | rfl : k ≤ n ∨ k = n + 1 := by
        have := mem_range.mp hk
        omega
      · rw [sum_Ico_succ_top hkn]
        exact le_max_of_le_left
          (add_le_add_left (le_sup' (fun k ↦ ∑ i ∈ Ico k n, ξ i) (mem_range.mpr (by omega))) _)
      · simp

/-- For `w ≥ 0` the Lindley recursion started at `w` is the maximum of the walk `w + S n` and of
the recursion started at `0`. -/
theorem lindley_eq_max_lindley_zero_left {w : α} (hw : 0 ≤ w) (ξ : ℕ → α) (n : ℕ) :
    lindley w ξ n = max (w + ∑ i ∈ range n, ξ i) (lindley 0 ξ n) := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    rw [lindley_succ, lindley_succ, ih, ← max_add_add_right, max_assoc, sum_range_succ,
      add_assoc]

/-- **Lindley's pathwise identity.** For `w ≥ 0` the Lindley recursion at time `n` is the larger
of `w + ξ 0 + ... + ξ (n - 1)` and the largest of the sums `ξ k + ... + ξ (n - 1)` over
`0 ≤ k ≤ n` (the empty sum, `k = n`, is `0`). -/
theorem lindley_eq_max_sup' {w : α} (hw : 0 ≤ w) (ξ : ℕ → α) (n : ℕ) :
    lindley w ξ n =
      max (w + ∑ i ∈ range n, ξ i)
        ((range (n + 1)).sup' nonempty_range_add_one fun k ↦ ∑ i ∈ Ico k n, ξ i) := by
  rw [lindley_eq_max_lindley_zero_left hw, lindley_zero_left_eq_sup']

/-- The Lindley recursion started at `0` is the running maximum of the reversed increments:
the maximum over `0 ≤ m ≤ n` of `ξ (n - 1) + ... + ξ (n - m)`. -/
theorem lindley_zero_left_eq_sup'_sum_range_reflect (ξ : ℕ → α) (n : ℕ) :
    lindley 0 ξ n =
      (range (n + 1)).sup' nonempty_range_add_one fun m ↦ ∑ j ∈ range m, ξ (n - 1 - j) := by
  have hsum : ∀ k ≤ n, ∑ i ∈ Ico k n, ξ i = ∑ j ∈ range (n - k), ξ (n - 1 - j) := by
    intro k hk
    rw [sum_Ico_eq_sum_range, ← sum_range_reflect (fun j ↦ ξ (k + j))]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    exact congrArg ξ (by omega)
  rw [lindley_zero_left_eq_sup']
  apply le_antisymm
  · refine sup'_le _ _ fun k hk ↦ ?_
    rw [hsum k (Nat.lt_succ_iff.mp (mem_range.mp hk))]
    exact le_sup' (fun m ↦ ∑ j ∈ range m, ξ (n - 1 - j)) (mem_range.mpr (by omega))
  · refine sup'_le _ _ fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hm' := hsum (n - m) (Nat.sub_le n m)
    rw [Nat.sub_sub_self hmn] at hm'
    rw [← hm']
    exact le_sup' (fun k ↦ ∑ i ∈ Ico k n, ξ i) (mem_range.mpr (by omega))

end OrderedAddCommMonoid

section AddCommGroup

variable [AddCommGroup α] [LinearOrder α]

/-- The regulator `lindley w ξ n - (w + S n)` of the Lindley recursion increases only at times
when the recursion is `0`. -/
theorem lindley_succ_eq_zero_of_lt {w : α} {ξ : ℕ → α} {n : ℕ}
    (h : lindley w ξ n - (w + ∑ i ∈ range n, ξ i) <
      lindley w ξ (n + 1) - (w + ∑ i ∈ range (n + 1), ξ i)) :
    lindley w ξ (n + 1) = 0 := by
  rw [lindley_succ] at h ⊢
  rcases max_choice (lindley w ξ n + ξ n) 0 with hm | hm
  · have hreg : lindley w ξ n + ξ n - (w + ∑ i ∈ range (n + 1), ξ i) =
        lindley w ξ n - (w + ∑ i ∈ range n, ξ i) := by
      rw [sum_range_succ]
      abel
    rw [hm, hreg] at h
    exact absurd h (lt_irrefl _)
  · exact hm

end AddCommGroup

section OrderedAddCommGroupSup

variable [AddCommGroup α] [SemilatticeSup α] [IsOrderedAddMonoid α]

/-- Uniqueness in the discrete Skorokhod problem: if `z n = w + S n + l n` with `z ≥ 0`,
`l 0 = 0`, `l` nondecreasing and `l` increasing only at times when `z` is `0`, then `z` is the
Lindley recursion started at `w`. -/
theorem eq_lindley_of_skorokhod {w : α} {ξ : ℕ → α} {z l : ℕ → α}
    (hz : ∀ n, z n = w + (∑ i ∈ range n, ξ i) + l n) (hz0 : ∀ n, 0 ≤ z n) (hl0 : l 0 = 0)
    (hl : Monotone l) (hcompl : ∀ n, l n < l (n + 1) → z (n + 1) = 0) : z = lindley w ξ := by
  funext n
  induction n with
  | zero => simp [hz, hl0]
  | succ n ih =>
    have hstep : z (n + 1) = z n + ξ n + (l (n + 1) - l n) := by
      rw [hz, hz, sum_range_succ]
      abel
    rw [lindley_succ, ← ih]
    rcases (hl n.le_succ).lt_or_eq with hlt | heq
    · have hz1 := hcompl n hlt
      rw [hstep] at hz1
      have hneg : z n + ξ n < 0 := by
        rw [eq_neg_of_add_eq_zero_left hz1]
        exact neg_neg_of_pos (sub_pos.mpr hlt)
      rw [hcompl n hlt]
      exact (sup_eq_right.mpr hneg.le).symm
    · have hy : z (n + 1) = z n + ξ n := by
        rw [hstep, heq, sub_self, add_zero]
      rw [← hy]
      exact (sup_eq_left.mpr (hz0 (n + 1))).symm

end OrderedAddCommGroupSup

section OrderedAddCommGroup

variable [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- One step of the regulator `lindley w ξ n - (w + S n)` of the Lindley recursion adds
`max (-y) 0` with `y = lindley w ξ n + ξ n`. -/
theorem lindley_succ_sub_add_sum_range (w : α) (ξ : ℕ → α) (n : ℕ) :
    lindley w ξ (n + 1) - (w + ∑ i ∈ range (n + 1), ξ i) =
      lindley w ξ n - (w + ∑ i ∈ range n, ξ i) + max (-(lindley w ξ n + ξ n)) 0 := by
  have hmax : max (lindley w ξ n + ξ n) 0 =
      lindley w ξ n + ξ n + max (-(lindley w ξ n + ξ n)) 0 := by
    rw [← max_add_add_left, add_neg_cancel, add_zero, max_comm]
  rw [lindley_succ, hmax, sum_range_succ]
  abel

/-- The regulator `lindley w ξ n - (w + S n)` of the Lindley recursion is nondecreasing. -/
theorem monotone_lindley_sub_add_sum_range (w : α) (ξ : ℕ → α) :
    Monotone fun n ↦ lindley w ξ n - (w + ∑ i ∈ range n, ξ i) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [lindley_succ_sub_add_sum_range]
  exact le_add_of_nonneg_right (le_max_right _ _)

/-- **The discrete Skorokhod problem.** Let `w ≥ 0` and write `x n = w + ξ 0 + ... + ξ (n - 1)`.
The Lindley recursion solves the reflection problem for `x`: it is nonnegative, and the regulator
`lindley w ξ n - x n` is nondecreasing in `n` and increases only at times when the recursion is
`0`. Conversely every pair `(z, l)` with `z n = x n + l n`, `z ≥ 0`, `l 0 = 0`, `l` nondecreasing
and increasing only at times when `z` is `0` has `z = lindley w ξ`. -/
theorem lindley_solves_skorokhod_and_unique {w : α} (hw : 0 ≤ w) (ξ : ℕ → α) :
    ((∀ n, 0 ≤ lindley w ξ n) ∧
      Monotone (fun n ↦ lindley w ξ n - (w + ∑ i ∈ range n, ξ i)) ∧
      ∀ n, lindley w ξ n - (w + ∑ i ∈ range n, ξ i) <
          lindley w ξ (n + 1) - (w + ∑ i ∈ range (n + 1), ξ i) →
        lindley w ξ (n + 1) = 0) ∧
    ∀ z l : ℕ → α, (∀ n, z n = w + (∑ i ∈ range n, ξ i) + l n) → (∀ n, 0 ≤ z n) →
      l 0 = 0 → Monotone l → (∀ n, l n < l (n + 1) → z (n + 1) = 0) → z = lindley w ξ :=
  ⟨⟨lindley_nonneg hw ξ, monotone_lindley_sub_add_sum_range w ξ,
      fun _ h ↦ lindley_succ_eq_zero_of_lt h⟩,
    fun _ _ hz hz0 hl0 hl hcompl ↦ eq_lindley_of_skorokhod hz hz0 hl0 hl hcompl⟩

end OrderedAddCommGroup

end TauCeti
