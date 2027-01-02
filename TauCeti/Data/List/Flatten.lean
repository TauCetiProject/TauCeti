/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.List.Induction

/-!
# Endpoints and blocks of flattened lists

The first and last entries of the flattening `L.flatten` of a list of nonempty lists are the first
entry of its first list and the last entry of its last list. When every list in `L` has the same
length `j`, the `i`-th fixed-width block `(L.flatten.drop (i * j)).take j` recovers `L[i]`
(`List.take_drop_flatten_of_length_eq`, `List.take_drop_flatMap_range_of_length_eq`).
Decompositions of a list into blocks, up to permutation, can be refined
(`List.Perm.trans_flatMap`).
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
  have h := drop_take_succ_flatten_eq_getElem L i hi
  have hmap : L.map length = replicate L.length j := by
    rw [map_congr_left (g := fun _ => j) hL, map_const']
  simp only [hmap, take_replicate, Nat.min_eq_left hi, Nat.min_eq_left hi.le,
    sum_replicate_nat] at h
  rwa [drop_take, Nat.succ_mul, Nat.add_sub_cancel_left] at h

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

/-- Refine the decomposition of `l` into the blocks `f b` for `b ∈ m`, up to permutation, along a
decomposition of `m` into the blocks `g c` for `c ∈ n`. -/
theorem Perm.trans_flatMap {β γ : Type*} {f : β → List α} {g : γ → List β} {l : List α}
    {m : List β} {n : List γ} (h : l.Perm (m.flatMap f)) (h' : m.Perm (n.flatMap g)) :
    l.Perm (n.flatMap fun c ↦ (g c).flatMap f) :=
  (h.trans (h'.flatMap_right f)).trans (.of_eq flatMap_assoc)

end List
