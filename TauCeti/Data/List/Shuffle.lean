/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.List.Perm.Basic

/-!
# Shuffles of two lists

A *shuffle* of two lists `u` and `v` is a list obtained by interleaving them, keeping the order of
the entries of `u` and of the entries of `v`. The shuffles are listed here with multiplicity, one
for each way of choosing which positions carry the entries of `u`. Writing `u sh v` for their
formal sum, they are given by the recursion
```text
[] sh v = [v],   u sh [] = [u],
(a :: u) sh (b :: v) = a :: (u sh (b :: v)) + b :: ((a :: u) sh v).
```
This is the shuffle product of words, which governs products of iterated
integrals: `∫ ω_u · ∫ ω_v = ∑_{w ∈ u sh v} ∫ ω_w`. For instance `[0, 1] sh [0, 1]` consists of
`[0, 0, 1, 1]` four times and `[0, 1, 0, 1]` twice; identifying repeated words would lose the
multiplicities.

## Main definitions

* `List.shuffles u v`: the shuffles of `u` and `v`, with multiplicity.

## Main statements

* `List.shuffles_induction`: induction on two words along the recursion for shuffles.
* `List.length_shuffles`: there are `(u.length + v.length).choose u.length` shuffles, one for each
  set of positions carrying the entries of `u`.
* `List.perm_append_of_mem_shuffles`: a shuffle of `u` and `v` is a permutation of `u ++ v`.
* `List.perm_shuffles_comm`: the shuffle product is commutative, with multiplicities.

## References

* R. Ree, *Lie elements and an algebra associated with shuffles*, Ann. of Math. 68 (1958),
  210–220.
* K.-T. Chen, *Iterated path integrals*, Bull. Amer. Math. Soc. 83 (1977), 831–879.
-/

public section

namespace List

variable {α : Type*}

/-- The shuffles of two lists, with multiplicity: the interleavings of `u` and `v` that keep the
order of the entries of each, defined by `[] sh v = [v]`, `u sh [] = [u]` and
`(a :: u) sh (b :: v) = a :: (u sh (b :: v)) + b :: ((a :: u) sh v)`. -/
def shuffles : List α → List α → List (List α)
  | [], v => [v]
  | a :: u, [] => [a :: u]
  | a :: u, b :: v => (shuffles u (b :: v)).map (a :: ·) ++ (shuffles (a :: u) v).map (b :: ·)

@[simp]
theorem shuffles_nil_left (v : List α) : shuffles [] v = [v] := by
  simp [shuffles]

@[simp]
theorem shuffles_nil_right (u : List α) : shuffles u [] = [u] := by
  cases u <;> simp [shuffles]

@[simp]
theorem shuffles_cons_cons (a b : α) (u v : List α) :
    shuffles (a :: u) (b :: v) =
      (shuffles u (b :: v)).map (a :: ·) ++ (shuffles (a :: u) v).map (b :: ·) := by
  simp [shuffles]

/-- Induction on two words along the recursion for shuffles. -/
@[elab_as_elim]
theorem shuffles_induction {motive : List α → List α → Prop} (nil_left : ∀ v, motive [] v)
    (nil_right : ∀ a u, motive (a :: u) [])
    (cons_cons : ∀ a u b v, motive u (b :: v) → motive (a :: u) v → motive (a :: u) (b :: v))
    (u v : List α) : motive u v :=
  shuffles.induct motive nil_left nil_right cons_cons u v

/-- A shuffle of `u` and `v` is a permutation of `u ++ v`. -/
theorem perm_append_of_mem_shuffles {u v w : List α} (hw : w ∈ shuffles u v) : w ~ u ++ v := by
  induction u, v using shuffles.induct generalizing w with
  | case1 v => simp_all
  | case2 a u => simp_all
  | case3 a u b v ih₁ ih₂ =>
    simp only [shuffles_cons_cons, mem_append, mem_map] at hw
    rcases hw with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact (ih₁ hw).cons a
    · exact ((ih₂ hw).cons b).trans perm_middle.symm

/-- Every shuffle of `u` and `v` has length `u.length + v.length`. -/
theorem length_of_mem_shuffles {u v w : List α} (hw : w ∈ shuffles u v) :
    w.length = u.length + v.length := by
  simpa using (perm_append_of_mem_shuffles hw).length_eq

/-- There are `(u.length + v.length).choose u.length` shuffles of `u` and `v`, counted with
multiplicity: one for each choice of the positions carrying the entries of `u`. -/
@[simp]
theorem length_shuffles (u v : List α) :
    (shuffles u v).length = (u.length + v.length).choose u.length := by
  induction u, v using shuffles.induct with
  | case1 v => simp
  | case2 a u => simp
  | case3 a u b v ih₁ ih₂ =>
    simp only [shuffles_cons_cons, length_append, length_map, ih₁, ih₂, length_cons]
    grind

/-- The shuffle product is commutative, with multiplicities: `u sh v` and `v sh u` agree up to
order. -/
theorem perm_shuffles_comm (u v : List α) : shuffles u v ~ shuffles v u := by
  induction u, v using shuffles.induct with
  | case1 v => simp
  | case2 a u => simp
  | case3 a u b v ih₁ ih₂ =>
    rw [shuffles_cons_cons, shuffles_cons_cons]
    exact ((ih₁.map _).append (ih₂.map _)).trans perm_append_comm

end List
