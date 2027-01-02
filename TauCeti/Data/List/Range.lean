/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Range
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.GetD

/-!
# Mapping along a range

Lists of the form `[f (b - 1), …, f 0]`, that is `(List.range b).reverse.map f`, record
coefficient sequences from the top index down. This file peels off the top entry and collapses a
run of constant entries at the top (typically zeros) into a replicated block. It also counts the
occurrences of a value in the list `[f s, …, f (s + n - 1)]`, and splits the prefixes of a
concatenation `f 0 ++ ⋯ ++ f (n - 1)` of lists.

## Main results

* `List.map_reverse_range_succ`: the list `[f k, …, f 0]` begins with `f k`.
* `List.map_reverse_range_eq_replicate_append`: if `f` is constantly `c` on `[a, b)`, then
  `[f (b - 1), …, f 0]` is `b - a` copies of `c` followed by `[f (a - 1), …, f 0]`.
* `List.count_map_range'`: the list `[f s, …, f (s + n - 1)]` contains `c` once for each
  `j ∈ [s, s + n)` with `f j = c`.
* `List.count_map_range`: the list `[f 0, …, f (n - 1)]` contains `c` once for each `j < n`
  with `f j = c`.
* `List.Nodup.perm_range`: a duplicate-free list of `n` or more natural numbers below `n` is a
  permutation of `[0, …, n - 1]`.
* `List.exists_eq_flatMap_range_append`: a prefix of `f 0 ++ ⋯ ++ f (n - 1)` is
  `f 0 ++ ⋯ ++ f (x - 1)` followed by a prefix of `f x`, for some `x ≤ n`.
* `List.map_range_getD_mul_append`: if `c` is positive and the length of `l₁` is a multiple of `c`,
  then the entries of `l₁ ++ l₂` at the multiples of `c` are those of `l₁` followed by those of
  `l₂`.
* `List.getElem?_map_range_eq_of_le`: mapping a function along `List.range s₁` and `List.range s₂`
  with `s₁ ≤ s₂` gives the same entry at every index `z < s₁`.
* `List.all_range'_dite_eq_true_iff`: a Boolean check on `Fin k`, run along an interval of natural
  numbers, succeeds exactly when it holds at every element of `Fin k` in the interval.
-/

public section

namespace List

/-- The list `[f k, …, f 0]` begins with `f k`. -/
theorem map_reverse_range_succ {α : Type*} (f : ℕ → α) (k : ℕ) :
    (range (k + 1)).reverse.map f = f k :: (range k).reverse.map f := by
  simp [range_succ]

/-- Mapping a function along the reversed range `[b - 1, …, 0]`, where it is constantly `c` on
`[a, b)`, gives `b - a` copies of `c` followed by the map along `[a - 1, …, 0]`. -/
theorem map_reverse_range_eq_replicate_append {α : Type*} (f : ℕ → α) (c : α)
    {a b : ℕ} (hab : a ≤ b) (h : ∀ j, a ≤ j → j < b → f j = c) :
    (range b).reverse.map f = replicate (b - a) c ++ (range a).reverse.map f := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [map_reverse_range_succ, h b hab (by omega), ih fun j h1 h2 => h j h1 (by omega),
      Nat.sub_add_comm hab, replicate_succ, cons_append]

/-- The list `[f s, …, f (s + n - 1)]` contains `c` once for each `j ∈ [s, s + n)` with
`f j = c`. -/
theorem count_map_range' {α : Type*} [DecidableEq α] (f : ℕ → α) (s n : ℕ) (c : α) :
    ((range' s n).map f).count c = ((Finset.Ico s (s + n)).filter fun j => f j = c).card := by
  rw [count, countP_map, countP_eq_length_filter, Nat.Ico_eq_range']
  simp [Finset.card, Finset.filter_val, Function.comp_def, _root_.beq_eq_decide]

/-- The list `[f 0, …, f (n - 1)]` contains `c` once for each `j < n` with `f j = c`. -/
theorem count_map_range {α : Type*} [DecidableEq α] (f : ℕ → α) (n : ℕ) (c : α) :
    ((range n).map f).count c = ((Finset.range n).filter fun j => f j = c).card := by
  rw [range_eq_range', count_map_range', zero_add, Nat.Ico_zero_eq_range]

/-- If the length of `l₁` is `c * m` with `c` positive, then the entries of `l₁ ++ l₂` at the
multiples of `c` are those of `l₁`, for the first `m` multiples, followed by those of `l₂`. -/
theorem map_range_getD_mul_append {α : Type*} {l₁ : List α} {c m : ℕ} (hc : 0 < c)
    (h : l₁.length = c * m) (l₂ : List α) (n : ℕ) (d : α) :
    ((range (m + n)).map fun k ↦ (l₁ ++ l₂).getD (c * k) d) =
      ((range m).map fun k ↦ l₁.getD (c * k) d) ++ (range n).map fun k ↦ l₂.getD (c * k) d := by
  rw [range_add, map_append, map_map]
  refine congrArg₂ _ (map_congr_left fun k hk ↦ ?_) (map_congr_left fun k _ ↦ ?_)
  · rw [getD_append _ _ _ _ (h ▸ Nat.mul_lt_mul_of_pos_left (mem_range.1 hk) hc)]
  · rw [Function.comp_apply, Nat.mul_add, ← h, getD_append_right _ _ _ _ (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]

/-- A prefix of the concatenation `f 0 ++ ⋯ ++ f (n - 1)` is `f 0 ++ ⋯ ++ f (x - 1)` followed by
a prefix of `f x`, for some `x ≤ n`. -/
theorem exists_eq_flatMap_range_append {α : Type*} {f : ℕ → List α} {n : ℕ}
    {p : List α} (hp : p <+: (range n).flatMap f) :
    ∃ x ≤ n, ∃ q, q <+: f x ∧ p = (range x).flatMap f ++ q := by
  induction n generalizing p with
  | zero => exact ⟨0, le_rfl, [], nil_prefix, by simpa using hp⟩
  | succ n ih =>
    rw [range_succ, flatMap_append, flatMap_singleton] at hp
    obtain ⟨t, ht⟩ := hp
    rcases append_eq_append_iff.mp ht with ⟨a, ha, -⟩ | ⟨c, hc, hn⟩
    · obtain ⟨x, hx, h⟩ := ih ⟨a, ha.symm⟩
      exact ⟨x, by omega, h⟩
    · exact ⟨n, by omega, c, ⟨t, hn.symm⟩, hc⟩

/-- A duplicate-free list of natural numbers below `n` with at least `n` entries is a permutation
of `[0, …, n - 1]`. -/
theorem Nodup.perm_range {l : List ℕ} {n : ℕ} (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < n)
    (hlen : n ≤ l.length) : l ~ range n :=
  (hnd.subperm fun x hx => mem_range.mpr (hlt x hx)).perm_of_length_le (by simpa using hlen)

/-- For `s₁ ≤ s₂` and `z < s₁`, mapping `f` over `List.range s₁` and `List.range s₂` gives the
same entry at index `z`. -/
theorem getElem?_map_range_eq_of_le {α : Type*} (f : ℕ → α) {s₁ s₂ z : ℕ}
    (hs : s₁ ≤ s₂) (hz : z < s₁) :
    ((range s₁).map f)[z]? = ((range s₂).map f)[z]? := by
  simp [getElem?_map, getElem?_range hz, getElem?_range (hz.trans_le hs)]

/-- A Boolean check `p` on `Fin k`, run along the natural numbers `lo, …, lo + len - 1` with those
outside `Fin k` skipped, succeeds exactly when `p` holds at every element of `Fin k` in this
interval. -/
theorem all_range'_dite_eq_true_iff {k : ℕ} {p : Fin k → Bool} {lo len : ℕ} :
    ((range' lo len).all fun n ↦ if h : n < k then p ⟨n, h⟩ else true) = true ↔
      ∀ j : Fin k, lo ≤ j → j < lo + len → p j = true := by
  simp only [all_eq_true, mem_range'_1, and_imp]
  refine ⟨fun h j hlo hj ↦ by simpa using h j hlo hj, fun h n hlo hn ↦ ?_⟩
  split
  · next hk => exact h ⟨n, hk⟩ hlo hn
  · rfl

end List
