/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MultipleZeta.PrefixDominance

/-!
# The collapse operators on indices

For `i ≥ 1` and a nonempty index `k = (k₁, …, k_r)`, Ngo Dac's collapse
`T_i(k) = (k₁ + ⋯ + k_h, k_{h+1}, …, k_r)`, with `h = min(i, r)`, adds up the first `i` entries of
`k` (or all of them if `i ≥ r`); the empty index is fixed. This is `TauCeti.MultipleZeta.collapse`.
`T_1` is the identity, and we also let `T_0` be the identity, so that `collapse` is defined for
every `i : ℕ`.

The `n + 1`-st prefix sum of `T_i(k)` is the `n + i`-th prefix sum of `k`
(`TauCeti.MultipleZeta.sum_take_succ_collapse`), while the weight is unchanged. Consequently the
collapses are monotone for prefix dominance (`TauCeti.MultipleZeta.PrefixDominates.collapse`),
and if `T_i(k)` prefix-dominates `T_i(l)` then so does `T_j(k)` for every `j ≥ i`
(`TauCeti.MultipleZeta.prefixDominates_collapse_of_le`); the second statement follows from the
first through the composition law `T_j ∘ T_i = T_{i+j-1}`
(`TauCeti.MultipleZeta.collapse_collapse`).
These are the comparisons that control the reduction of an index to `k`-admissible ones in
Ngo Dac's proof that Thakur's family spans the multiple zeta values of a given weight.

The definition and its algebraic properties make sense for lists in any additive monoid; the
comparisons are stated for lists of natural numbers, where prefix dominance lives.

## Main definitions

* `TauCeti.MultipleZeta.collapse i k`: the collapse `T_i(k)`.

## Main results

* `TauCeti.MultipleZeta.collapse_eq_cons`: `T_i(k) = (k₁ + ⋯ + k_i, k_{i+1}, …)` for `i ≥ 1` and
  nonempty `k`.
* `TauCeti.MultipleZeta.sum_collapse`, `TauCeti.MultipleZeta.length_collapse`: weight and depth
  of `T_i(k)`.
* `TauCeti.MultipleZeta.collapse_collapse`: `T_j ∘ T_i = T_{i+j-1}` for `i, j ≥ 1`.
* `TauCeti.MultipleZeta.PrefixDominates.collapse`: `k ≤ l` implies `T_i(k) ≤ T_i(l)`.
* `TauCeti.MultipleZeta.prefixDominates_collapse_of_le`: `T_i(k) ≤ T_i(l)` implies
  `T_j(k) ≤ T_j(l)` for `i ≤ j`.

## References

* T. Ngo Dac, *On Zagier–Hoffman's conjectures in positive characteristic*, Ann. of Math. 194
  (2021), §2.1.
* B.-H. Im, H. Kim, K. N. Le, T. Ngo Dac, L. H. Pham, *Zagier–Hoffman's conjectures in positive
  characteristic*, arXiv:2205.07165, §1.1.
-/

public section

namespace TauCeti.MultipleZeta

open List

section AddMonoid

variable {M : Type*} [AddMonoid M]

/-- The collapse `T_i(k) = (k₁ + ⋯ + k_h, k_{h+1}, …, k_r)` of a nonempty index
`k = (k₁, …, k_r)`, with `h = min(i, r)`: its first `i` entries (all of them if `i ≥ r`) are
replaced by their sum. The empty index is fixed. For `i = 0` this is the identity, like `T_1`
(Ngo Dac 2021, §2.1, only considers `i ≥ 1`). -/
def collapse (i : ℕ) : List M → List M
  | [] => []
  | a :: k => (a + (k.take (i - 1)).sum) :: k.drop (i - 1)

@[simp]
theorem collapse_nil (i : ℕ) : collapse i ([] : List M) = [] :=
  (rfl)

@[simp]
theorem collapse_cons (i : ℕ) (a : M) (k : List M) :
    collapse i (a :: k) = (a + (k.take (i - 1)).sum) :: k.drop (i - 1) :=
  (rfl)

/-- For `i ≥ 1` and a nonempty index `k`, the collapse `T_i(k)` is the sum of the first `i`
entries of `k` followed by the remaining entries. -/
theorem collapse_eq_cons {i : ℕ} (hi : i ≠ 0) {k : List M} (hk : k ≠ []) :
    collapse i k = (k.take i).sum :: k.drop i := by
  obtain ⟨a, k, rfl⟩ := exists_cons_of_ne_nil hk
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  simp

/-- `T_1` is the identity. -/
@[simp]
theorem collapse_one (k : List M) : collapse 1 k = k := by
  cases k <;> simp

/-- `T_0` is the identity, like `T_1`. -/
@[simp]
theorem collapse_zero (k : List M) : collapse 0 k = k := by
  cases k <;> simp

/-- If `k` is nonempty and has at most `i` entries, then `T_i(k)` is the single entry `wt(k)`. -/
theorem collapse_of_length_le {i : ℕ} {k : List M} (hk : k ≠ []) (h : k.length ≤ i) :
    collapse i k = [k.sum] := by
  obtain ⟨a, k, rfl⟩ := exists_cons_of_ne_nil hk
  have h' : k.length ≤ i - 1 := by simp only [length_cons] at h; omega
  simp [take_of_length_le h', drop_of_length_le h']

/-- The collapse is empty exactly when the index is. -/
@[simp]
theorem collapse_eq_nil_iff {i : ℕ} {k : List M} : collapse i k = [] ↔ k = [] := by
  cases k <;> simp

/-- The collapse preserves the weight. -/
@[simp]
theorem sum_collapse (i : ℕ) (k : List M) : (collapse i k).sum = k.sum := by
  cases k with
  | nil => rfl
  | cons a k => simp [add_assoc, sum_take_add_sum_drop]

/-- The depth of `T_i(k)` is `r - i + 1` for an index `k` of positive depth `r` and `i ≥ 1`:
the first `min(i, r)` entries are merged into one. -/
theorem length_collapse {i : ℕ} (hi : i ≠ 0) {k : List M} (hk : k ≠ []) :
    (collapse i k).length = k.length - i + 1 := by
  obtain ⟨a, k, rfl⟩ := exists_cons_of_ne_nil hk
  simp only [collapse_cons, length_cons, length_drop]
  omega

/-- The collapse does not increase the depth. -/
theorem length_collapse_le (i : ℕ) (k : List M) : (collapse i k).length ≤ k.length := by
  cases k with
  | nil => simp
  | cons a k => simp

/-- The `n + 1`-st prefix sum of `T_i(k)` is the `n + i`-th prefix sum of `k`, for `i ≥ 1`. -/
theorem sum_take_succ_collapse {i : ℕ} (hi : i ≠ 0) (k : List M) (n : ℕ) :
    ((collapse i k).take (n + 1)).sum = (k.take (n + i)).sum := by
  cases k with
  | nil => simp
  | cons a k =>
    obtain _ | i := i
    · exact absurd rfl hi
    rw [collapse_cons, Nat.add_sub_cancel, take_succ_cons, sum_cons,
      show n + (i + 1) = i + n + 1 by omega, take_succ_cons, sum_cons, take_add, sum_append,
      add_assoc]

/-- The composition law `T_j ∘ T_i = T_{i+j-1}` of the collapses, for `i, j ≥ 1`. -/
theorem collapse_collapse {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) (k : List M) :
    collapse j (collapse i k) = collapse (i + j - 1) k := by
  cases k with
  | nil => simp
  | cons a k =>
    obtain _ | i := i
    · exact absurd rfl hi
    obtain _ | j := j
    · exact absurd rfl hj
    rw [show i + 1 + (j + 1) - 1 = i + j + 1 by omega]
    simp only [collapse_cons, Nat.add_sub_cancel, take_add, drop_drop, sum_append]
    rw [add_assoc]

end AddMonoid

/-- The collapse of a positive index is positive. -/
theorem PositiveIndex.collapse {k : List ℕ} (hk : PositiveIndex k) (i : ℕ) :
    PositiveIndex (collapse i k) := by
  cases k with
  | nil => simp [positiveIndex_nil]
  | cons a k =>
    rw [positiveIndex_cons] at hk
    rw [collapse_cons, positiveIndex_cons]
    exact ⟨Nat.add_pos_left hk.1 _,
      positiveIndex_iff.mpr fun n hn ↦ hk.2.pos (mem_of_mem_drop hn)⟩

/-- The collapses are monotone for prefix dominance: if `k ≤ l` then `T_i(k) ≤ T_i(l)`
(Ngo Dac 2021, §2.1). -/
theorem PrefixDominates.collapse {k l : List ℕ} (h : PrefixDominates k l) (i : ℕ) :
    PrefixDominates (collapse i k) (collapse i l) := by
  rcases eq_or_ne i 0 with rfl | hi
  · simpa using h
  refine prefixDominates_iff.mpr ⟨by simpa using h.sum_eq, fun n ↦ ?_⟩
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_take_succ_collapse hi, sum_take_succ_collapse hi]
    exact h.sum_take_le _

/-- If `T_i(k) ≤ T_i(l)` then `T_j(k) ≤ T_j(l)` for every `j ≥ i` (Ngo Dac 2021, §2.1). -/
theorem prefixDominates_collapse_of_le {i j : ℕ} (hij : i ≤ j) {k l : List ℕ}
    (h : PrefixDominates (collapse i k) (collapse i l)) :
    PrefixDominates (collapse j k) (collapse j l) := by
  rcases eq_or_ne i 0 with rfl | hi
  · simpa using (h.collapse j)
  have hj : j - i + 1 ≠ 0 := Nat.succ_ne_zero _
  have hcomp (m : List ℕ) : collapse j m = collapse (j - i + 1) (collapse i m) := by
    rw [collapse_collapse hi hj]
    congr 1
    omega
  rw [hcomp k, hcomp l]
  exact h.collapse _

end TauCeti.MultipleZeta
