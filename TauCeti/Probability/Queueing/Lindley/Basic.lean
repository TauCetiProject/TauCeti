/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The deterministic Lindley recursion and discrete Skorokhod reflection

For an initial value `w : ℝ` and a sequence of real increments `ξ : ℕ → ℝ`, the **Lindley
recursion** is `lindley w ξ 0 = w` and `lindley w ξ (n + 1) = max (lindley w ξ n + ξ n) 0`.
In a single-server FIFO queue with service times `B n` and interarrival gaps `A n`, taking
`ξ n = B n - A n` produces the waiting times of consecutive customers.

This file develops the deterministic theory of the Lindley recursion:

* **Basic properties and comparison** (`lindley_nonneg`, `lindley_mono`, `lindley_congr_prefix`,
  `add_sum_le_lindley`, `lindley_le_add_sum_pos`, `lindley_zero_eq_zero_of_nonpos`): nonnegativity,
  joint monotonicity in the initial value and increments, finite-prefix extensionality, and service-
  sum domination.
* **Lindley's pathwise identity** (`lindley_zero_eq_sup'_Ico`, `lindley_eq_max_sup'`,
  `lindley_eq_max_add_lindley_zero`, `lindley_zero_eq_sup'_reflect`, `lindley_zero_eq_sub_inf'`):
  for `w ≥ 0`,
  `lindley w ξ n = max (w + ∑ i ∈ range n, ξ i) (max_{0 ≤ k ≤ n} ∑ i ∈ Ico k n, ξ i)`,
  and at `w = 0` this equals both `S n - min_{k ≤ n} S k` and the running maximum of the reversed
  increments `max_{0 ≤ m ≤ n} ∑ j ∈ range m, ξ (n - 1 - j)`.
* **The discrete Skorokhod reflection problem** (`lindley_regulator_monotone`,
  `lindley_eq_zero_of_regulator_lt`, `eq_lindley_of_skorokhod`,
  `lindley_solves_skorokhod_and_unique`, `lindley_regulator_eq_max_sup'`): for `w ≥ 0`,
  `lindley w ξ` is the unique nonnegative reflection of `x n = w + ∑ i ∈ range n, ξ i` with
  nondecreasing regulator `l n = lindley w ξ n - x n` satisfying `l 0 = 0` and increasing only when
  the reflected process hits `0`, with explicit formula `l n = max 0 (max_{k ≤ n} (-x k))`.

## Main definitions

* `TauCeti.Probability.lindley`: the Lindley recursion `W 0 = w`, `W (n + 1) = max (W n + ξ n) 0`.

## Main results

* `TauCeti.Probability.lindley_mono`: joint monotonicity in the initial value and first `n`
  increments.
* `TauCeti.Probability.lindley_eq_max_sup'`: Lindley's pathwise identity for `w ≥ 0`.
* `TauCeti.Probability.lindley_zero_eq_sup'_reflect`: reflected running-maximum form at `w = 0`.
* `TauCeti.Probability.lindley_solves_skorokhod_and_unique`: existence and uniqueness of the
  discrete Skorokhod reflection solution.
* `TauCeti.Probability.lindley_regulator_eq_max_sup'`: explicit formula for the Skorokhod regulator.

## References

* I. Adan and J. Resing, *Queueing Systems*, Section 7.5, equation (7.10), p. 68.
* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press, 2019,
  Example 5.8.3, p. 323, and Exercise 5.8.6(i)–(ii), p. 330.
-/

public section

open Finset

namespace TauCeti.Probability

/-! ### The recursion and basic properties -/

/-- The **Lindley recursion** with initial value `w` driven by the real sequence `ξ`:
`lindley w ξ 0 = w` and `lindley w ξ (n + 1) = max (lindley w ξ n + ξ n) 0`. -/
noncomputable def lindley (w : ℝ) (ξ : ℕ → ℝ) : ℕ → ℝ
  | 0 => w
  | n + 1 => max (lindley w ξ n + ξ n) 0

@[simp]
theorem lindley_zero (w : ℝ) (ξ : ℕ → ℝ) : lindley w ξ 0 = w := by rfl

@[simp]
theorem lindley_succ (w : ℝ) (ξ : ℕ → ℝ) (n : ℕ) :
    lindley w ξ (n + 1) = max (lindley w ξ n + ξ n) 0 := by rfl

/-- For every positive time `n`, the Lindley recursion is nonnegative regardless of `w`. -/
theorem lindley_nonneg_of_pos (w : ℝ) (ξ : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    0 ≤ lindley w ξ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact le_max_right _ _

/-- Started at `w ≥ 0`, the Lindley recursion stays nonnegative at every time. -/
theorem lindley_nonneg {w : ℝ} (hw : 0 ≤ w) (ξ : ℕ → ℝ) (n : ℕ) :
    0 ≤ lindley w ξ n := by
  cases n with
  | zero => exact hw
  | succ m => exact le_max_right _ _

/-- The Lindley recursion at time `n` is monotone in the initial value and in the first `n`
increments. -/
theorem lindley_mono {w₁ w₂ : ℝ} {ξ₁ ξ₂ : ℕ → ℝ} {n : ℕ} (hw : w₁ ≤ w₂)
    (hξ : ∀ i < n, ξ₁ i ≤ ξ₂ i) :
    lindley w₁ ξ₁ n ≤ lindley w₂ ξ₂ n := by
  induction n with
  | zero => exact hw
  | succ m ih =>
    have hm := ih fun i hi ↦ hξ i (Nat.lt_succ_of_lt hi)
    have hstep := hξ m (Nat.lt_succ_self m)
    exact max_le_max (add_le_add hm hstep) le_rfl

/-- The Lindley recursion is nondecreasing in its initial value. -/
theorem lindley_mono_left {w₁ w₂ : ℝ} (hw : w₁ ≤ w₂) (ξ : ℕ → ℝ) (n : ℕ) :
    lindley w₁ ξ n ≤ lindley w₂ ξ n :=
  lindley_mono hw fun _ _ ↦ le_rfl

/-- The value `lindley w ξ n` depends only on the first `n` increments `ξ 0, …, ξ (n - 1)`. -/
theorem lindley_congr_prefix {w : ℝ} {ξ₁ ξ₂ : ℕ → ℝ} {n : ℕ} (hξ : ∀ i < n, ξ₁ i = ξ₂ i) :
    lindley w ξ₁ n = lindley w ξ₂ n :=
  le_antisymm (lindley_mono le_rfl fun i hi ↦ (hξ i hi).le)
    (lindley_mono le_rfl fun i hi ↦ (hξ i hi).ge)

/-- The Lindley recursion always dominates the shifted partial-sum walk `w + ∑ i ∈ range n, ξ i`. -/
theorem add_sum_le_lindley (w : ℝ) (ξ : ℕ → ℝ) (n : ℕ) :
    w + ∑ i ∈ range n, ξ i ≤ lindley w ξ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← add_assoc, lindley_succ]
    exact (add_le_add ih le_rfl).trans (le_max_left _ _)

/-- When `w ≥ 0` and the first `n` increments are nonnegative, no reflection occurs. -/
theorem lindley_eq_add_sum_of_nonneg {w : ℝ} (hw : 0 ≤ w) {ξ : ℕ → ℝ}
    (hξ : ∀ i < n, 0 ≤ ξ i) :
    lindley w ξ n = w + ∑ i ∈ range n, ξ i := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm := ih fun i hi ↦ hξ i (Nat.lt_succ_of_lt hi)
    have hnonneg : 0 ≤ w + ∑ i ∈ range m, ξ i :=
      add_nonneg hw (sum_nonneg fun i hi ↦ hξ i (Nat.lt_succ_of_lt (mem_range.mp hi)))
    have hstep : 0 ≤ ξ m := hξ m (Nat.lt_succ_self m)
    rw [lindley_succ, hm, sum_range_succ, ← add_assoc, max_eq_left (by linarith)]

/-- Started at `0`, the Lindley recursion stays at `0` while all increments are nonpositive. -/
theorem lindley_zero_eq_zero_of_nonpos {ξ : ℕ → ℝ} {n : ℕ} (hξ : ∀ i < n, ξ i ≤ 0) :
    lindley 0 ξ n = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [lindley_succ, ih fun i hi ↦ hξ i (Nat.lt_succ_of_lt hi), zero_add,
      max_eq_right (hξ m (Nat.lt_succ_self m))]

/-- Started at `w ≥ 0`, `lindley w ξ n` is dominated by `w + ∑ i ∈ range n, max (ξ i) 0`. -/
theorem lindley_le_add_sum_pos {w : ℝ} (hw : 0 ≤ w) (ξ : ℕ → ℝ) (n : ℕ) :
    lindley w ξ n ≤ w + ∑ i ∈ range n, max (ξ i) 0 := by
  calc lindley w ξ n
      ≤ lindley w (fun i ↦ max (ξ i) 0) n := lindley_mono le_rfl fun _ _ ↦ le_max_left _ _
    _ = w + ∑ i ∈ range n, max (ξ i) 0 :=
      lindley_eq_add_sum_of_nonneg hw fun _ _ ↦ le_max_right _ _

/-- Domination by any nonnegative upper bound `s` on the increments: if `0 ≤ s i` and `ξ i ≤ s i`
for `i < n`, then `lindley 0 ξ n ≤ ∑ i ∈ range n, s i`. -/
theorem lindley_zero_le_sum_of_le {ξ s : ℕ → ℝ} {n : ℕ} (hs : ∀ i < n, 0 ≤ s i)
    (hξ : ∀ i < n, ξ i ≤ s i) :
    lindley 0 ξ n ≤ ∑ i ∈ range n, s i := by
  calc lindley 0 ξ n
      ≤ 0 + ∑ i ∈ range n, max (ξ i) 0 := lindley_le_add_sum_pos le_rfl ξ n
    _ = ∑ i ∈ range n, max (ξ i) 0 := zero_add _
    _ ≤ ∑ i ∈ range n, s i :=
      sum_le_sum fun i hi ↦ max_le (hξ i (mem_range.mp hi)) (hs i (mem_range.mp hi))

/-! ### Lindley's pathwise identity -/

/-- Adding a constant commutes with `Finset.sup'` on `ℝ`. -/
private theorem sup'_add_right {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) (c : ℝ) :
    s.sup' hs (fun x ↦ f x + c) = s.sup' hs f + c := by
  apply le_antisymm
  · exact sup'_le _ _ fun x hx ↦ add_le_add (le_sup' f hx) le_rfl
  · rw [← le_sub_iff_add_le]
    exact sup'_le _ _ fun x hx ↦ le_sub_iff_add_le.mpr (le_sup' (fun x ↦ f x + c) hx)

/-- The suffix-sum maximum `T n = max_{0 ≤ k ≤ n} ∑ i ∈ Ico k n, ξ i` satisfies the Lindley
recurrence. -/
private theorem sup'_Ico_succ (ξ : ℕ → ℝ) (n : ℕ) :
    ((range (n + 2)).sup' nonempty_range_add_one fun k ↦ ∑ i ∈ Ico k (n + 1), ξ i) =
      max (((range (n + 1)).sup' nonempty_range_add_one fun k ↦ ∑ i ∈ Ico k n, ξ i) + ξ n) 0 := by
  have hcongr : ((range (n + 1)).sup' nonempty_range_add_one fun k ↦ ∑ i ∈ Ico k (n + 1), ξ i) =
      ((range (n + 1)).sup' nonempty_range_add_one fun k ↦ (∑ i ∈ Ico k n, ξ i) + ξ n) :=
    sup'_congr _ rfl fun k hk ↦ sum_Ico_succ_top (Nat.le_of_lt_succ (mem_range.mp hk)) _
  have hsplit : ((range (n + 2)).sup' nonempty_range_add_one fun k ↦ ∑ i ∈ Ico k (n + 1), ξ i) =
      max (∑ i ∈ Ico (n + 1) (n + 1), ξ i)
        ((range (n + 1)).sup' nonempty_range_add_one fun k ↦ ∑ i ∈ Ico k (n + 1), ξ i) := by
    simpa only [range_add_one] using
      sup'_insert (s := range (n + 1)) nonempty_range_add_one (b := n + 1)
        (f := fun k ↦ ∑ i ∈ Ico k (n + 1), ξ i)
  rw [hsplit, Ico_self, sum_empty, hcongr, sup'_add_right, max_comm]

/-- **Lindley's identity at initial value `0`**: `lindley 0 ξ n` is the largest suffix sum
`∑ i ∈ Ico k n, ξ i` over `0 ≤ k ≤ n`. -/
theorem lindley_zero_eq_sup'_Ico (ξ : ℕ → ℝ) (n : ℕ) :
    lindley 0 ξ n =
      (range (n + 1)).sup' nonempty_range_add_one fun k ↦ ∑ i ∈ Ico k n, ξ i := by
  induction n with
  | zero => simp
  | succ m ih => rw [lindley_succ, ih, sup'_Ico_succ]

/-- **Lindley's pathwise identity.** For a real sequence `ξ` and `w ≥ 0`, the value of the
recursion at time `n` is the larger of `w + ξ 0 + ⋯ + ξ (n - 1)` and the largest suffix sum
`ξ k + ⋯ + ξ (n - 1)` over `0 ≤ k ≤ n` (the empty sum at `k = n` is `0`). -/
theorem lindley_eq_max_sup' {w : ℝ} (hw : 0 ≤ w) (ξ : ℕ → ℝ) (n : ℕ) :
    lindley w ξ n =
      max (w + ∑ i ∈ range n, ξ i)
        ((range (n + 1)).sup' nonempty_range_add_one fun k ↦ ∑ i ∈ Ico k n, ξ i) := by
  induction n with
  | zero =>
    simp [max_eq_left hw]
  | succ m ih =>
    rw [lindley_succ, ih, sum_range_succ, ← add_assoc, sup'_Ico_succ, ← max_add_add_right,
      max_assoc]

/-- Equivalent form of Lindley's identity: `lindley w ξ n = max (w + S n) (lindley 0 ξ n)`. -/
theorem lindley_eq_max_add_lindley_zero {w : ℝ} (hw : 0 ≤ w) (ξ : ℕ → ℝ) (n : ℕ) :
    lindley w ξ n = max (w + ∑ i ∈ range n, ξ i) (lindley 0 ξ n) := by
  rw [lindley_eq_max_sup' hw, lindley_zero_eq_sup'_Ico]

/-- **Reflected running-maximum identity**: started at `0`, `lindley 0 ξ n` equals the running
maximum of the reversed increments `ξ (n - 1), …, ξ 0`. -/
theorem lindley_zero_eq_sup'_reflect (ξ : ℕ → ℝ) (n : ℕ) :
    lindley 0 ξ n =
      (range (n + 1)).sup' nonempty_range_add_one fun m ↦ ∑ j ∈ range m, ξ (n - 1 - j) := by
  have hsum_eq (k : ℕ) (hk : k ≤ n) :
      ∑ i ∈ Ico k n, ξ i = ∑ j ∈ range (n - k), ξ (n - 1 - j) := by
    rw [sum_Ico_eq_sum_range, ← sum_range_reflect (fun j ↦ ξ (k + j)) (n - k)]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' : j < n - k := mem_range.mp hj
    congr 1
    omega
  rw [lindley_zero_eq_sup'_Ico]
  apply le_antisymm
  · refine sup'_le _ _ fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [hsum_eq k hkn]
    exact le_sup' (fun m ↦ ∑ j ∈ range m, ξ (n - 1 - j)) (mem_range.mpr (by omega))
  · refine sup'_le _ _ fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.le_of_lt_succ (mem_range.mp hm)
    have hback := hsum_eq (n - m) (Nat.sub_le n m)
    rw [Nat.sub_sub_self hmn] at hback
    rw [← hback]
    exact le_sup' (fun k ↦ ∑ i ∈ Ico k n, ξ i) (mem_range.mpr (by omega))

/-- **Running-minimum form**: `lindley 0 ξ n = S n - min_{0 ≤ k ≤ n} S k`. -/
theorem lindley_zero_eq_sub_inf' (ξ : ℕ → ℝ) (n : ℕ) :
    lindley 0 ξ n =
      (∑ i ∈ range n, ξ i) -
        (range (n + 1)).inf' nonempty_range_add_one fun k ↦ ∑ i ∈ range k, ξ i := by
  have hico (k : ℕ) (hk : k ≤ n) :
      ∑ i ∈ Ico k n, ξ i = (∑ i ∈ range n, ξ i) - ∑ i ∈ range k, ξ i := by
    have h := sum_range_add_sum_Ico ξ hk
    linarith
  rw [lindley_zero_eq_sup'_Ico]
  apply le_antisymm
  · refine sup'_le _ _ fun k hk ↦ ?_
    rw [hico k (Nat.le_of_lt_succ (mem_range.mp hk))]
    exact sub_le_sub_left (inf'_le (fun j ↦ ∑ i ∈ range j, ξ i) hk) _
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_inf' _ _ fun k hk ↦ ?_
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', ← hico k (Nat.le_of_lt_succ (mem_range.mp hk))]
    exact le_sup' (fun j ↦ ∑ i ∈ Ico j n, ξ i) hk

/-! ### The discrete Skorokhod reflection problem -/

/-- The Skorokhod regulator `l n = lindley w ξ n - (w + ∑ i ∈ range n, ξ i)` is nondecreasing. -/
theorem lindley_regulator_monotone (w : ℝ) (ξ : ℕ → ℝ) :
    Monotone (fun n ↦ lindley w ξ n - (w + ∑ i ∈ range n, ξ i)) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [lindley_succ, sum_range_succ]
  have hle : lindley w ξ n + ξ n ≤ max (lindley w ξ n + ξ n) 0 := le_max_left _ _
  linarith

/-- The Skorokhod regulator increases strictly from `n` to `n + 1` only when
`lindley w ξ (n + 1) = 0`. -/
theorem lindley_eq_zero_of_regulator_lt (w : ℝ) (ξ : ℕ → ℝ) {n : ℕ}
    (h : lindley w ξ n - (w + ∑ i ∈ range n, ξ i) <
      lindley w ξ (n + 1) - (w + ∑ i ∈ range (n + 1), ξ i)) :
    lindley w ξ (n + 1) = 0 := by
  rw [lindley_succ] at h ⊢
  rw [sum_range_succ] at h
  rcases le_or_gt 0 (lindley w ξ n + ξ n) with hge | hlt
  · rw [max_eq_left hge] at h
    linarith
  · exact max_eq_right hlt.le

/-- **Uniqueness for the discrete Skorokhod reflection problem**: any nonnegative `z` with
`z n = w + S n + l n`, `l 0 = 0`, `l` nondecreasing, and `l` increasing only at zeros of `z`
equals `lindley w ξ`. -/
theorem eq_lindley_of_skorokhod (w : ℝ) (ξ z l : ℕ → ℝ)
    (hz : ∀ n, z n = w + (∑ i ∈ range n, ξ i) + l n) (hznn : ∀ n, 0 ≤ z n)
    (hl0 : l 0 = 0) (hlmono : Monotone l) (hcomp : ∀ n, l n < l (n + 1) → z (n + 1) = 0) :
    z = lindley w ξ := by
  funext n
  induction n with
  | zero =>
    have h0 := hz 0
    simp only [range_zero, sum_empty, add_zero, hl0] at h0
    exact h0
  | succ m ih =>
    have hzm := hz m
    have hzsucc := hz (m + 1)
    rw [sum_range_succ] at hzsucc
    have hle : l m ≤ l (m + 1) := hlmono (Nat.le_succ m)
    rw [lindley_succ, ← ih]
    rcases hle.eq_or_lt with heq | hlt
    · have hval : z (m + 1) = z m + ξ m := by linarith
      have hnonneg : 0 ≤ z m + ξ m := hval ▸ hznn (m + 1)
      rw [hval, max_eq_left hnonneg]
    · have hz0 : z (m + 1) = 0 := hcomp m hlt
      have hneg : z m + ξ m ≤ 0 := by linarith
      rw [hz0, max_eq_right hneg]

/-- **The discrete Skorokhod problem.** Let `w ≥ 0`, let `ξ` be a real sequence, and write
`x n = w + ξ 0 + ⋯ + ξ (n - 1)`. The Lindley recursion solves the reflection problem for `x`: it is
nonnegative, and the regulator `lindley w ξ n - x n` is nondecreasing and increases only at times
when the recursion is `0`. Conversely, every pair `(z, l)` solving these conditions satisfies
`z = lindley w ξ`. -/
theorem lindley_solves_skorokhod_and_unique {w : ℝ} (hw : 0 ≤ w) (ξ : ℕ → ℝ) :
    ((∀ n, 0 ≤ lindley w ξ n) ∧
      Monotone (fun n ↦ lindley w ξ n - (w + ∑ i ∈ range n, ξ i)) ∧
      ∀ n, lindley w ξ n - (w + ∑ i ∈ range n, ξ i) <
          lindley w ξ (n + 1) - (w + ∑ i ∈ range (n + 1), ξ i) →
        lindley w ξ (n + 1) = 0) ∧
    ∀ z l : ℕ → ℝ, (∀ n, z n = w + (∑ i ∈ range n, ξ i) + l n) → (∀ n, 0 ≤ z n) →
      l 0 = 0 → Monotone l → (∀ n, l n < l (n + 1) → z (n + 1) = 0) → z = lindley w ξ :=
  ⟨⟨lindley_nonneg hw ξ, lindley_regulator_monotone w ξ,
      fun _ h ↦ lindley_eq_zero_of_regulator_lt w ξ h⟩,
    fun z l hz hznn hl0 hlmono hcomp ↦ eq_lindley_of_skorokhod w ξ z l hz hznn hl0 hlmono hcomp⟩

/-- **Explicit formula for the Skorokhod regulator**: for `w ≥ 0`,
`lindley w ξ n - (w + S n) = max 0 (max_{0 ≤ k ≤ n} (-(w + S k)))`. -/
theorem lindley_regulator_eq_max_sup' {w : ℝ} (hw : 0 ≤ w) (ξ : ℕ → ℝ) (n : ℕ) :
    lindley w ξ n - (w + ∑ i ∈ range n, ξ i) =
      max 0 ((range (n + 1)).sup' nonempty_range_add_one fun k ↦ -(w + ∑ i ∈ range k, ξ i)) := by
  rw [lindley_eq_max_sup' hw, ← max_sub_sub_right, sub_self]
  congr 1
  have hico (k : ℕ) (hk : k ≤ n) :
      (∑ i ∈ Ico k n, ξ i) - (w + ∑ i ∈ range n, ξ i) = -(w + ∑ i ∈ range k, ξ i) := by
    have h := sum_range_add_sum_Ico ξ hk
    linarith
  have hsub : ((range (n + 1)).sup' nonempty_range_add_one fun k ↦ ∑ i ∈ Ico k n, ξ i) -
      (w + ∑ i ∈ range n, ξ i) =
      (range (n + 1)).sup' nonempty_range_add_one fun k ↦
        (∑ i ∈ Ico k n, ξ i) - (w + ∑ i ∈ range n, ξ i) := by
    simpa only [sub_eq_add_neg] using
      (sup'_add_right (range (n + 1)) nonempty_range_add_one
        (fun k ↦ ∑ i ∈ Ico k n, ξ i) (-(w + ∑ i ∈ range n, ξ i))).symm
  rw [hsub]
  exact sup'_congr _ rfl fun k hk ↦ hico k (Nat.le_of_lt_succ (mem_range.mp hk))

end TauCeti.Probability
