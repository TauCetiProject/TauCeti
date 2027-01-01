/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.List.CommonPrefix

/-!
# The tree distance between two words

The words over an alphabet are the vertices of a rooted tree: the root is the empty word, and the
children of `u` are the words `u ++ [a]`. In this tree the most recent common ancestor of two words
is their longest common prefix, and the path between them goes through it, so it has
`|u| + |v| - 2 |u ∧ v|` edges, with `u ∧ v` the longest common prefix. This number is
`List.addressDist u v`. For the Ulam–Harris addresses of the vertices of a plane tree it is the
number of edges between two vertices.

`List.addressDist` is a metric on words: see `List.addressDist_eq_zero`, `List.addressDist_comm`
and `List.addressDist_triangle`. Adding a common prefix does not change it
(`List.addressDist_append_append`), and the distance from a word to an extension of it is the
number of letters added (`List.addressDist_append_right`).

## References

* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  module `BGW.Tree.Geometry`: the same distance on Ulam–Harris addresses, as `graphDist`.
-/

public section

namespace List

variable {α : Type*} [DecidableEq α]

/-- The number of edges between `u` and `v` in the tree of words, where the children of a word `w`
are the words `w ++ [a]`: `|u| + |v| - 2 |u ∧ v|`, with `u ∧ v` the longest common prefix. The
subtraction is exact, see `List.addressDist_add_two_mul_commonPrefixLength`. -/
def addressDist (u v : List α) : ℕ :=
  u.length + v.length - 2 * commonPrefixLength u v

/-- The defining formula of `List.addressDist`. -/
theorem addressDist_def (u v : List α) :
    addressDist u v = u.length + v.length - 2 * commonPrefixLength u v :=
  (rfl)

/-- The defining formula of `List.addressDist`, without subtraction. -/
theorem addressDist_add_two_mul_commonPrefixLength (u v : List α) :
    addressDist u v + 2 * commonPrefixLength u v = u.length + v.length := by
  have := commonPrefixLength_le_length_left u v
  have := commonPrefixLength_le_length_right u v
  rw [addressDist]
  omega

/-- The distance from the root `[]` to a word is the length of the word. -/
@[simp]
theorem addressDist_nil_left (v : List α) : addressDist [] v = v.length := by
  simp [addressDist]

/-- The distance from a word to the root `[]` is the length of the word. -/
@[simp]
theorem addressDist_nil_right (u : List α) : addressDist u [] = u.length := by
  simp [addressDist]

/-- The distance is computed letter by letter: a common first letter can be removed, and two words
with different first letters are joined through the root. -/
@[simp]
theorem addressDist_cons_cons (a b : α) (u v : List α) :
    addressDist (a :: u) (b :: v) =
      if a = b then addressDist u v else u.length + v.length + 2 := by
  have h := addressDist_add_two_mul_commonPrefixLength (a :: u) (b :: v)
  have h' := addressDist_add_two_mul_commonPrefixLength u v
  rw [commonPrefixLength_cons_cons, length_cons, length_cons] at h
  split_ifs at h ⊢ <;> omega

/-- The distance is symmetric. -/
theorem addressDist_comm (u v : List α) : addressDist u v = addressDist v u := by
  rw [addressDist, addressDist, commonPrefixLength_comm, Nat.add_comm]

/-- Two words are at distance `0` exactly when they are equal. -/
@[simp]
theorem addressDist_eq_zero {u v : List α} : addressDist u v = 0 ↔ u = v := by
  induction u generalizing v with
  | nil => simp [eq_comm]
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v => by_cases hab : a = b <;> simp [hab, ih]

/-- A word is at distance `0` from itself. -/
@[simp]
theorem addressDist_self (u : List α) : addressDist u u = 0 :=
  addressDist_eq_zero.2 rfl

/-- The triangle inequality for the distance between words. -/
theorem addressDist_triangle (u v w : List α) :
    addressDist u w ≤ addressDist u v + addressDist v w := by
  have h := min_commonPrefixLength_le u v w
  have := commonPrefixLength_le_length_right u v
  have := commonPrefixLength_le_length_left v w
  have := addressDist_add_two_mul_commonPrefixLength u v
  have := addressDist_add_two_mul_commonPrefixLength v w
  have := addressDist_add_two_mul_commonPrefixLength u w
  omega

/-- A common prefix does not change the distance. -/
@[simp]
theorem addressDist_append_append (w u v : List α) :
    addressDist (w ++ u) (w ++ v) = addressDist u v := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]

/-- The distance from a word to an extension of it is the number of letters added. -/
@[simp]
theorem addressDist_append_right (u v : List α) : addressDist u (u ++ v) = v.length := by
  simpa using addressDist_append_append u [] v

/-- The distance from an extension of a word to the word is the number of letters added. -/
@[simp]
theorem addressDist_append_left (u v : List α) : addressDist (u ++ v) u = v.length := by
  rw [addressDist_comm, addressDist_append_right]

/-- An injective relabelling of the alphabet preserves distances between words. -/
theorem addressDist_map {β : Type*} [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (u v : List α) : addressDist (u.map f) (v.map f) = addressDist u v := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih => cases v <;> simp [hf.eq_iff, ih]

/-- An ancestor is exactly a point on the shortest path from the root to a word. -/
theorem prefix_iff_length_add_addressDist_eq {u v : List α} :
    u <+: v ↔ u.length + addressDist u v = v.length := by
  constructor
  · rintro ⟨w, rfl⟩
    simp
  · intro h
    have := addressDist_add_two_mul_commonPrefixLength u v
    have hle : u.length ≤ commonPrefixLength u v := by omega
    exact prefix_iff_eq_take.mpr (by simpa using (le_commonPrefixLength_iff.mp hle).2.2)

/-- A nonempty word is at distance `1` from its parent, which drops the last letter. -/
@[simp]
theorem addressDist_dropLast_left {u : List α} (hu : u ≠ []) : addressDist u.dropLast u = 1 := by
  nth_rw 2 [← dropLast_append_getLast hu]
  simp

/-- A nonempty word is at distance `1` from its parent, which drops the last letter. -/
@[simp]
theorem addressDist_dropLast_right {u : List α} (hu : u ≠ []) : addressDist u u.dropLast = 1 := by
  rw [addressDist_comm, addressDist_dropLast_left hu]

/-- Two words of the same length at distance less than `2` are equal, since the distance between
words of the same length is even. -/
theorem eq_of_length_eq_of_addressDist_lt_two {u v : List α} (hl : u.length = v.length)
    (h : addressDist u v < 2) : u = v := by
  have := addressDist_add_two_mul_commonPrefixLength u v
  exact addressDist_eq_zero.1 (by omega)

end List
