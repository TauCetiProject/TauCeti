/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Finset
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.Monoid.Unbundled.MinMax
import Mathlib.Tactic.Abel

/-!
# The deterministic Lindley recursion and discrete Skorokhod reflection

For an initial value `w : α` and a sequence of increments `ξ : ℕ → α`, the **Lindley recursion**
is defined by `lindley w ξ 0 = w` and `lindley w ξ (n + 1) = max (lindley w ξ n + ξ n) 0`.
In a single-server FIFO queue with service times `B n` and interarrival gaps `A n`, taking
`ξ n = B n - A n` on `ℝ` and initial wait `w ≥ 0` produces the waiting times of consecutive
customers.

This file develops the deterministic theory of the Lindley recursion at its natural algebraic and
order-theoretic level:

* **Basic properties and comparison** (`lindley_add`, `lindley_congr_prefix`,
  `lindley_nonneg_of_pos`, `lindley_nonneg`, `monotone_lindley_left`, `lindley_mono`,
  `lindley_zero_eq_zero_of_nonpos`, `add_sum_le_lindley`, `lindley_eq_add_sum_of_nonneg`,
  `lindley_le_add_sum_of_le`, `lindley_le_add_sum_max_zero`): shift composition, finite-prefix
  extensionality, nonnegativity, monotonicity in the initial value and increments, and service-sum
  domination.
* **Lindley's pathwise identity** (`lindley_eq_max_add_lindley_zero`, `lindley_zero_eq_sup'_Ico`,
  `lindley_eq_max_sup'`, `lindley_zero_eq_sup'_reflect`, `lindley_zero_eq_sub_inf'`):
  in a linearly ordered commutative additive monoid, for `0 ≤ w`,
  `lindley w ξ n = max (w + ∑ i ∈ range n, ξ i) (max_{0 ≤ k ≤ n} ∑ i ∈ Ico k n, ξ i)`,
  and at `w = 0` this equals the running maximum of the reversed increments
  `max_{0 ≤ m ≤ n} ∑ j ∈ range m, ξ (n - 1 - j)`, as well as
  `(∑ i ∈ range n, ξ i) - min_{0 ≤ k ≤ n} ∑ i ∈ range k, ξ i` in a linearly ordered commutative
  additive group.
* **The discrete Skorokhod reflection problem** (`monotone_lindley_sub_add_sum`,
  `lindley_succ_eq_zero_of_sub_add_sum_lt`, `eq_lindley_of_skorokhod`,
  `lindley_solves_skorokhod_and_unique`, `lindley_sub_add_sum_eq_max_sup'`): in a linearly ordered
  commutative additive group, for `0 ≤ w`, `lindley w ξ` is the unique nonnegative reflection `z`
  of `x n = w + ∑ i ∈ range n, ξ i` of the form `z n = x n + l n` with `l 0 = 0`, `l` nondecreasing,
  and `l n < l (n + 1) → z (n + 1) = 0`; its regulator `l n = lindley w ξ n - x n` satisfies
  `l n = max 0 (max_{0 ≤ k ≤ n} (-x k))`.

## Main definitions

* `TauCeti.Probability.lindley`: the Lindley recursion `W 0 = w`, `W (n + 1) = max (W n + ξ n) 0`.

## Main results

* `TauCeti.Probability.lindley_mono`: joint monotonicity in the initial value and first `n`
  increments.
* `TauCeti.Probability.lindley_eq_max_sup'`: Lindley's pathwise identity for `0 ≤ w`.
* `TauCeti.Probability.lindley_zero_eq_sup'_reflect`: reflected running-maximum form at `w = 0`.
* `TauCeti.Probability.lindley_solves_skorokhod_and_unique`: existence and uniqueness of the
  discrete Skorokhod reflection solution.
* `TauCeti.Probability.lindley_sub_add_sum_eq_max_sup'`: explicit formula for the Skorokhod
  regulator.

## References

* I. Adan and J. Resing, *Queueing Systems*, Section 7.5, equation (7.10), p. 68.
* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press, 2019,
  Example 5.8.3, p. 323, and Exercise 5.8.6(i)–(ii), p. 330.
-/

public section

open Finset

namespace TauCeti.Probability

/-! ### The recursion and basic properties -/

section Basic

variable {α : Type*} [Add α] [Zero α] [Max α]

/-- The **Lindley recursion** with initial value `w` driven by the sequence `ξ`:
`lindley w ξ 0 = w` and `lindley w ξ (n + 1) = max (lindley w ξ n + ξ n) 0`. -/
def lindley (w : α) (ξ : ℕ → α) : ℕ → α
  | 0 => w
  | n + 1 => max (lindley w ξ n + ξ n) 0

/-- At time `0`, the Lindley recursion equals its initial value `w`. -/
@[simp, grind =]
theorem lindley_zero (w : α) (ξ : ℕ → α) : lindley w ξ 0 = w := (rfl)

/-- One step of the Lindley recursion adds `ξ n` and reflects at `0`. -/
@[simp, grind =]
theorem lindley_succ (w : α) (ξ : ℕ → α) (n : ℕ) :
    lindley w ξ (n + 1) = max (lindley w ξ n + ξ n) 0 := (rfl)

/-- **Time-shift property**: advancing the Lindley recursion by `m + n` steps agrees with advancing
by `n` steps from `lindley w ξ m` using the shifted increments `i ↦ ξ (m + i)`. -/
theorem lindley_add (w : α) (ξ : ℕ → α) (m n : ℕ) :
    lindley w ξ (m + n) = lindley (lindley w ξ m) (fun i ↦ ξ (m + i)) n := by
  induction n with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc, lindley_succ, lindley_succ, ih]

/-- The value `lindley w ξ n` depends only on the first `n` increments `ξ 0, …, ξ (n - 1)`. -/
theorem lindley_congr_prefix {w : α} {ξ₁ ξ₂ : ℕ → α} {n : ℕ} (hξ : ∀ i < n, ξ₁ i = ξ₂ i) :
    lindley w ξ₁ n = lindley w ξ₂ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [lindley_succ, lindley_succ, ih fun i hi ↦ hξ i (Nat.lt_succ_of_lt hi),
      hξ m (Nat.lt_succ_self m)]

end Basic

section SemilatticeSup

variable {α : Type*} [Add α] [Zero α] [SemilatticeSup α]

/-- For every positive time `n`, the Lindley recursion is nonnegative regardless of `w`. -/
theorem lindley_nonneg_of_pos (w : α) (ξ : ℕ → α) {n : ℕ} (hn : 0 < n) :
    0 ≤ lindley w ξ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [lindley_succ]
  exact le_sup_right

/-- Started at `0 ≤ w`, the Lindley recursion stays nonnegative at every time. -/
theorem lindley_nonneg {w : α} (hw : 0 ≤ w) (ξ : ℕ → α) (n : ℕ) :
    0 ≤ lindley w ξ n := by
  cases n with
  | zero =>
    rw [lindley_zero]
    exact hw
  | succ m =>
    rw [lindley_succ]
    exact le_sup_right

/-- The Lindley recursion is nondecreasing in its initial value. -/
theorem monotone_lindley_left [AddRightMono α] (ξ : ℕ → α) (n : ℕ) :
    Monotone (lindley · ξ n) := by
  intro w₁ w₂ hw
  dsimp only
  induction n with
  | zero =>
    rw [lindley_zero, lindley_zero]
    exact hw
  | succ m ih =>
    rw [lindley_succ, lindley_succ]
    exact sup_le_sup_right (add_le_add_left ih (ξ m)) 0

/-- The Lindley recursion at time `n` is monotone in the initial value and in the first `n`
increments. -/
theorem lindley_mono [AddLeftMono α] [AddRightMono α] {w₁ w₂ : α} {ξ₁ ξ₂ : ℕ → α} {n : ℕ}
    (hw : w₁ ≤ w₂) (hξ : ∀ i < n, ξ₁ i ≤ ξ₂ i) :
    lindley w₁ ξ₁ n ≤ lindley w₂ ξ₂ n := by
  induction n with
  | zero =>
    rw [lindley_zero, lindley_zero]
    exact hw
  | succ m ih =>
    rw [lindley_succ, lindley_succ]
    have hm := ih fun i hi ↦ hξ i (Nat.lt_succ_of_lt hi)
    have hstep := hξ m (Nat.lt_succ_self m)
    exact sup_le_sup_right (add_le_add hm hstep) 0

end SemilatticeSup

/-- Started at `0`, the Lindley recursion stays at `0` while all increments are nonpositive. -/
theorem lindley_zero_eq_zero_of_nonpos {α : Type*} [AddZeroClass α] [SemilatticeSup α]
    {ξ : ℕ → α} {n : ℕ} (hξ : ∀ i < n, ξ i ≤ 0) :
    lindley 0 ξ n = 0 := by
  induction n with
  | zero => exact lindley_zero 0 ξ
  | succ m ih =>
    rw [lindley_succ, ih fun i hi ↦ hξ i (Nat.lt_succ_of_lt hi), zero_add,
      sup_eq_right.mpr (hξ m (Nat.lt_succ_self m))]

section AddCommMonoid

variable {α : Type*} [AddCommMonoid α] [SemilatticeSup α] [IsOrderedAddMonoid α]

/-- The Lindley recursion always dominates the shifted partial-sum walk `w + ∑ i ∈ range n, ξ i`. -/
theorem add_sum_le_lindley (w : α) (ξ : ℕ → α) (n : ℕ) :
    w + ∑ i ∈ range n, ξ i ≤ lindley w ξ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← add_assoc, lindley_succ]
    exact (add_le_add_left ih (ξ m)).trans le_sup_left

/-- When `0 ≤ w` and the first `n` increments are nonnegative, no reflection occurs. -/
theorem lindley_eq_add_sum_of_nonneg {w : α} (hw : 0 ≤ w) {ξ : ℕ → α} {n : ℕ}
    (hξ : ∀ i < n, 0 ≤ ξ i) :
    lindley w ξ n = w + ∑ i ∈ range n, ξ i := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm := ih fun i hi ↦ hξ i (Nat.lt_succ_of_lt hi)
    have hnonneg : 0 ≤ w + ∑ i ∈ range m, ξ i :=
      add_nonneg hw (sum_nonneg fun i hi ↦ hξ i (Nat.lt_succ_of_lt (mem_range.mp hi)))
    have hstep : 0 ≤ ξ m := hξ m (Nat.lt_succ_self m)
    rw [lindley_succ, hm, sum_range_succ, ← add_assoc, sup_eq_left.mpr (add_nonneg hnonneg hstep)]

/-- Domination by any nonnegative upper bound `s` on the increments: if `0 ≤ w`, `0 ≤ s i`, and
`ξ i ≤ s i` for `i < n`, then `lindley w ξ n ≤ w + ∑ i ∈ range n, s i`. -/
theorem lindley_le_add_sum_of_le {w : α} (hw : 0 ≤ w) {ξ s : ℕ → α} {n : ℕ}
    (hs : ∀ i < n, 0 ≤ s i) (hξ : ∀ i < n, ξ i ≤ s i) :
    lindley w ξ n ≤ w + ∑ i ∈ range n, s i :=
  (lindley_mono le_rfl hξ).trans_eq (lindley_eq_add_sum_of_nonneg hw hs)

/-- Started at `0 ≤ w`, `lindley w ξ n` is dominated by `w + ∑ i ∈ range n, max (ξ i) 0`. -/
theorem lindley_le_add_sum_max_zero {w : α} (hw : 0 ≤ w) (ξ : ℕ → α) (n : ℕ) :
    lindley w ξ n ≤ w + ∑ i ∈ range n, max (ξ i) 0 :=
  lindley_le_add_sum_of_le hw (fun _ _ ↦ le_sup_right) (fun _ _ ↦ le_sup_left)

end AddCommMonoid

/-! ### Lindley's pathwise identity -/

section Pathwise

variable {α : Type*} [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Decomposition of `lindley w ξ n` for `0 ≤ w`: it is the larger of the shifted partial sum
`w + ∑ i ∈ range n, ξ i` and the zero-initialized recursion `lindley 0 ξ n`. -/
theorem lindley_eq_max_add_lindley_zero {w : α} (hw : 0 ≤ w) (ξ : ℕ → α) (n : ℕ) :
    lindley w ξ n = max (w + ∑ i ∈ range n, ξ i) (lindley 0 ξ n) := by
  induction n with
  | zero => simp [max_eq_left hw]
  | succ m ih =>
    rw [lindley_succ, ih, sum_range_succ, ← add_assoc, ← max_add_add_right, max_assoc,
      ← lindley_succ]

/-- **Lindley's identity at initial value `0`**: `lindley 0 ξ n` is the largest suffix sum
`∑ i ∈ Ico k n, ξ i` over `0 ≤ k ≤ n`. -/
theorem lindley_zero_eq_sup'_Ico (ξ : ℕ → α) (n : ℕ) :
    lindley 0 ξ n =
      (range (n + 1)).sup' nonempty_range_add_one fun k ↦ ∑ i ∈ Ico k n, ξ i := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hcongr : ((range (m + 1)).sup' nonempty_range_add_one fun k ↦ ∑ i ∈ Ico k (m + 1), ξ i) =
        ((range (m + 1)).sup' nonempty_range_add_one fun k ↦ (∑ i ∈ Ico k m, ξ i) + ξ m) :=
      sup'_congr _ rfl fun k hk ↦ sum_Ico_succ_top (Nat.le_of_lt_succ (mem_range.mp hk)) _
    have hsplit : ((range (m + 2)).sup' nonempty_range_add_one fun k ↦ ∑ i ∈ Ico k (m + 1), ξ i) =
        max (∑ i ∈ Ico (m + 1) (m + 1), ξ i)
          ((range (m + 1)).sup' nonempty_range_add_one fun k ↦ ∑ i ∈ Ico k (m + 1), ξ i) := by
      simpa only [range_add_one] using
        sup'_insert (s := range (m + 1)) nonempty_range_add_one (b := m + 1)
          (f := fun k ↦ ∑ i ∈ Ico k (m + 1), ξ i)
    rw [lindley_succ, ih, hsplit, Ico_self, sum_empty, hcongr,
      apply_sup'_eq_sup'_comp nonempty_range_add_one (· + ξ m)
        fun _ _ ↦ (max_add_add_right _ _ _).symm, Function.comp_def, max_comm]

/-- **Lindley's pathwise identity.** For a sequence `ξ` and `0 ≤ w`, the value of the recursion at
time `n` is the larger of `w + ∑ i ∈ range n, ξ i` and the largest suffix sum `∑ i ∈ Ico k n, ξ i`
over `0 ≤ k ≤ n` (the empty sum at `k = n` is `0`). -/
theorem lindley_eq_max_sup' {w : α} (hw : 0 ≤ w) (ξ : ℕ → α) (n : ℕ) :
    lindley w ξ n =
      max (w + ∑ i ∈ range n, ξ i)
        ((range (n + 1)).sup' nonempty_range_add_one fun k ↦ ∑ i ∈ Ico k n, ξ i) := by
  rw [lindley_eq_max_add_lindley_zero hw, lindley_zero_eq_sup'_Ico]

/-- **Reflected running-maximum identity**: started at `0`, `lindley 0 ξ n` equals the running
maximum of the reversed increments `ξ (n - 1), …, ξ 0`. -/
theorem lindley_zero_eq_sup'_reflect (ξ : ℕ → α) (n : ℕ) :
    lindley 0 ξ n =
      (range (n + 1)).sup' nonempty_range_add_one fun m ↦ ∑ j ∈ range m, ξ (n - 1 - j) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have hsum (m : ℕ) (hm : m ≤ n + 1) :
        ∑ j ∈ range m, ξ (n - j) = ∑ i ∈ Ico (n + 1 - m) (n + 1), ξ i := by
      rw [← Nat.Ico_zero_eq_range, sum_Ico_reflect ξ 0 hm, Nat.sub_zero]
    rw [lindley_zero_eq_sup'_Ico]
    apply le_antisymm
    · refine sup'_le _ _ fun k hk ↦ ?_
      have hkn : k ≤ n + 1 := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [← Nat.sub_sub_self hkn, ← hsum (n + 1 - k) (Nat.sub_le (n + 1) k)]
      exact le_sup' (fun m ↦ ∑ j ∈ range m, ξ (n - j)) (mem_range.mpr (by omega))
    · refine sup'_le _ _ fun m hm ↦ ?_
      have hmn : m ≤ n + 1 := Nat.le_of_lt_succ (mem_range.mp hm)
      rw [hsum m hmn]
      exact le_sup' (fun k ↦ ∑ i ∈ Ico k (n + 1), ξ i) (mem_range.mpr (by omega))

end Pathwise

/-- **Running-minimum form**: started at `0`, `lindley 0 ξ n` equals the partial sum
`∑ i ∈ range n, ξ i` minus the minimum partial sum `min_{0 ≤ k ≤ n} ∑ i ∈ range k, ξ i`. -/
theorem lindley_zero_eq_sub_inf' {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] (ξ : ℕ → α) (n : ℕ) :
    lindley 0 ξ n =
      (∑ i ∈ range n, ξ i) -
        (range (n + 1)).inf' nonempty_range_add_one fun k ↦ ∑ i ∈ range k, ξ i := by
  rw [lindley_zero_eq_sup'_Ico]
  apply le_antisymm
  · refine sup'_le _ _ fun k hk ↦ ?_
    rw [sum_Ico_eq_sub ξ (Nat.le_of_lt_succ (mem_range.mp hk))]
    exact sub_le_sub_left (inf'_le (fun j ↦ ∑ i ∈ range j, ξ i) hk) _
  · rw [sub_le_comm]
    refine le_inf' _ _ fun k hk ↦ ?_
    rw [sub_le_comm, ← sum_Ico_eq_sub ξ (Nat.le_of_lt_succ (mem_range.mp hk))]
    exact le_sup' (fun j ↦ ∑ i ∈ Ico j n, ξ i) hk

/-! ### The discrete Skorokhod reflection problem -/

/-- The Skorokhod regulator `n ↦ lindley w ξ n - (w + ∑ i ∈ range n, ξ i)` is nondecreasing. -/
theorem monotone_lindley_sub_add_sum {α : Type*} [AddCommGroup α] [SemilatticeSup α]
    [IsOrderedAddMonoid α] (w : α) (ξ : ℕ → α) :
    Monotone (fun n ↦ lindley w ξ n - (w + ∑ i ∈ range n, ξ i)) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [lindley_succ, sum_range_succ, ← add_assoc,
    ← add_sub_add_right_eq_sub (lindley w ξ n) _ (ξ n)]
  exact sub_le_sub_right le_sup_left _

section Skorokhod

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- The Skorokhod regulator `n ↦ lindley w ξ n - (w + ∑ i ∈ range n, ξ i)` increases strictly
from `n` to `n + 1` only when `lindley w ξ (n + 1) = 0`. -/
theorem lindley_succ_eq_zero_of_sub_add_sum_lt (w : α) (ξ : ℕ → α) {n : ℕ}
    (h : lindley w ξ n - (w + ∑ i ∈ range n, ξ i) <
      lindley w ξ (n + 1) - (w + ∑ i ∈ range (n + 1), ξ i)) :
    lindley w ξ (n + 1) = 0 := by
  rw [lindley_succ] at h ⊢
  rw [sum_range_succ, ← add_assoc, ← add_sub_add_right_eq_sub (lindley w ξ n) _ (ξ n),
    sub_lt_sub_iff_right] at h
  exact max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le

/-- **Uniqueness for the discrete Skorokhod reflection problem**: any nonnegative `z` with
`z n = w + (∑ i ∈ range n, ξ i) + l n`, `l 0 = 0`, `l` nondecreasing, and
`l n < l (n + 1) → z (n + 1) = 0` equals `lindley w ξ`. -/
theorem eq_lindley_of_skorokhod (w : α) (ξ z l : ℕ → α)
    (hz : ∀ n, z n = w + (∑ i ∈ range n, ξ i) + l n) (hznn : ∀ n, 0 ≤ z n)
    (hl0 : l 0 = 0) (hlmono : Monotone l) (hcomp : ∀ n, l n < l (n + 1) → z (n + 1) = 0) :
    z = lindley w ξ := by
  funext n
  induction n with
  | zero => simp [hz 0, hl0]
  | succ m ih =>
    have hstep : z (m + 1) = z m + ξ m + (l (m + 1) - l m) := by
      rw [hz (m + 1), hz m, sum_range_succ]
      abel
    have hle : l m ≤ l (m + 1) := hlmono (Nat.le_succ m)
    rw [lindley_succ, ← ih]
    rcases hle.eq_or_lt with heq | hlt
    · have hval : z (m + 1) = z m + ξ m := by simp [hstep, heq]
      rw [hval, max_eq_left (hval ▸ hznn (m + 1))]
    · have hz0 : z (m + 1) = 0 := hcomp m hlt
      have hneg : z m + ξ m ≤ 0 := calc
        z m + ξ m ≤ z m + ξ m + (l (m + 1) - l m) := le_add_of_nonneg_right (sub_nonneg.mpr hle)
        _ = 0 := hstep.symm.trans hz0
      rw [hz0, max_eq_right hneg]

/-- **The discrete Skorokhod problem.** Let `0 ≤ w`, let `ξ` be a sequence, and write
`x n = w + ∑ i ∈ range n, ξ i`. The Lindley recursion solves the reflection problem for `x`: it is
nonnegative, and the regulator `lindley w ξ n - x n` is nondecreasing and increases strictly from
`n` to `n + 1` only when `lindley w ξ (n + 1) = 0`. Conversely, every pair `(z, l)` satisfying
`z n = x n + l n`, `0 ≤ z n`, `l 0 = 0`, `Monotone l`, and `l n < l (n + 1) → z (n + 1) = 0`
satisfies `z = lindley w ξ`. -/
theorem lindley_solves_skorokhod_and_unique {w : α} (hw : 0 ≤ w) (ξ : ℕ → α) :
    ((∀ n, 0 ≤ lindley w ξ n) ∧
      Monotone (fun n ↦ lindley w ξ n - (w + ∑ i ∈ range n, ξ i)) ∧
      ∀ n, lindley w ξ n - (w + ∑ i ∈ range n, ξ i) <
          lindley w ξ (n + 1) - (w + ∑ i ∈ range (n + 1), ξ i) →
        lindley w ξ (n + 1) = 0) ∧
    ∀ z l : ℕ → α, (∀ n, z n = w + (∑ i ∈ range n, ξ i) + l n) → (∀ n, 0 ≤ z n) →
      l 0 = 0 → Monotone l → (∀ n, l n < l (n + 1) → z (n + 1) = 0) → z = lindley w ξ :=
  ⟨⟨lindley_nonneg hw ξ, monotone_lindley_sub_add_sum w ξ,
      fun _ h ↦ lindley_succ_eq_zero_of_sub_add_sum_lt w ξ h⟩,
    fun z l hz hznn hl0 hlmono hcomp ↦ eq_lindley_of_skorokhod w ξ z l hz hznn hl0 hlmono hcomp⟩

/-- **Explicit formula for the Skorokhod regulator**: for `0 ≤ w`,
`lindley w ξ n - (w + ∑ i ∈ range n, ξ i) = max 0 (max_{0 ≤ k ≤ n} (-(w + ∑ i ∈ range k, ξ i)))`. -/
theorem lindley_sub_add_sum_eq_max_sup' {w : α} (hw : 0 ≤ w) (ξ : ℕ → α) (n : ℕ) :
    lindley w ξ n - (w + ∑ i ∈ range n, ξ i) =
      max 0 ((range (n + 1)).sup' nonempty_range_add_one fun k ↦ -(w + ∑ i ∈ range k, ξ i)) := by
  rw [lindley_eq_max_sup' hw, ← max_sub_sub_right, sub_self]
  congr 1
  rw [sub_eq_add_neg, Finset.sup'_add]
  refine sup'_congr _ rfl fun k hk ↦ ?_
  rw [sum_Ico_eq_sub ξ (Nat.le_of_lt_succ (mem_range.mp hk))]
  abel

end Skorokhod

end TauCeti.Probability
