/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Basic
import Mathlib.Data.List.Induction

/-!
# Endpoints and blocks of flattened lists

The first and last entries of the flattening `L.flatten` of a list of nonempty lists are the first
entry of its first list and the last entry of its last list. When every list in `L` has the same
length `j`, the `i`-th fixed-width block `(L.flatten.drop (i * j)).take j` recovers `L[i]`
(`List.take_drop_flatten_of_length_eq`, `List.take_drop_flatMap_range_of_length_eq`).
-/

public section

namespace List

variable {α : Type*}

/-- The first element of a flattened list of nonempty lists is the first element of its first
list. -/
theorem head?_flatten_of_ne_nil {L : List (List α)} (hne : ∀ l ∈ L, l ≠ []) :
    L.flatten.head? = L.head?.bind List.head? := by
  cases L with
  | nil => rfl
  | cons l L =>
    rw [List.flatten_cons, List.head?_append_of_ne_nil _ (hne l List.mem_cons_self)]
    rfl

/-- The last element of a flattened list of nonempty lists is the last element of its last list. -/
theorem getLast?_flatten_of_ne_nil {L : List (List α)} (hne : ∀ l ∈ L, l ≠ []) :
    L.flatten.getLast? = L.getLast?.bind List.getLast? := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L l _ =>
    rw [List.flatten_append, List.flatten_singleton,
      List.getLast?_append_of_ne_nil _ (hne l (by simp)), List.getLast?_concat]
    rfl

/-- In the flattening of a list of length-`j` lists, the `i`-th fixed-width block
`(L.flatten.drop (i * j)).take j` is `L[i]`. -/
theorem take_drop_flatten_of_length_eq {L : List (List α)} {j : ℕ}
    (hL : ∀ l ∈ L, l.length = j) {i : ℕ} (hi : i < L.length) :
    (L.flatten.drop (i * j)).take j = L[i] := by
  induction L generalizing i with
  | nil => simp at hi
  | cons l L ih =>
    have hl : l.length = j := hL l mem_cons_self
    cases i with
    | zero => simp [flatten_cons, hl]
    | succ i =>
      rw [flatten_cons, Nat.succ_mul, Nat.add_comm, ← hl, drop_length_add_append, hl]
      exact ih (fun x hx => hL x (mem_cons_of_mem l hx)) (Nat.lt_of_succ_lt_succ hi)

/-- In `(List.range n).flatMap f` where every block `f r` (`r < n`) has length `j`, the `i`-th
fixed-width block is `f i`. -/
theorem take_drop_flatMap_range_of_length_eq {f : ℕ → List α} {j n : ℕ}
    (hf : ∀ r < n, (f r).length = j) {i : ℕ} (hi : i < n) :
    (((range n).flatMap f).drop (i * j)).take j = f i := by
  rw [flatMap_def]
  have h := take_drop_flatten_of_length_eq (L := (range n).map f)
    (fun l hl => by
      obtain ⟨r, hr, rfl⟩ := mem_map.1 hl
      exact hf r (mem_range.1 hr))
    (i := i) (by simpa using hi)
  simpa [hi] using h

end List
