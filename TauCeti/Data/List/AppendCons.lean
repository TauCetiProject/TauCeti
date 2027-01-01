/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Basic

/-!
# Lists around an entry

The lists `u ++ a :: v` and `u ++ a' :: v` differ at most in the position `u.length`, and the lists
`u ++ a :: b :: c :: v` and `u ++ a' :: b' :: c' :: v` differ at most in the three positions
`u.length`, `u.length + 1` and `u.length + 2`. They agree at every other position.
The entries of `u ++ a :: v` after `a` are those of `v` (`List.getElem_append_cons_add_succ`).

The first occurrence of `a` splits a list uniquely as `x ++ a :: z` with `a ∉ x`
(`List.append_cons_inj_of_notMem_of_notMem`). So the lists `g x` can be read off from their
concatenation when each of them is followed by an entry `a` that none of them contains
(`List.eq_of_flatMap_append_singleton_eq`).

A list with entries `a` and `b` only that starts with `a` and contains `b` later has an `a` followed
immediately by a `b` (`List.exists_cons_eq_append_cons_cons_of_mem`).

If every nonempty list has a splitting `u ++ m :: v` with a property `P u m v`, then a statement
about all lists can be proved by induction along these splittings
(`List.induction_on_append_cons`).

## References

* `List.induction_on_append_cons` generalises `nodup_induction` in
  `EnumerativeCombinatorics/Permutation/IncreasingTree.lean` of AxiomMath/EnumerativeCombinatorics
  by Colin Defant (Apache-2.0), commit 21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, which splits a list
  of distinct natural numbers at its least entry.
-/

public section

namespace List

variable {α : Type*}

/-- The entry `j + 1` places after the entry `a` of `u ++ a :: v` is the entry `j` of `v`. The
position is a variable `i` with a hypothesis, so that the lemma also rewrites at positions which are
not written as `u.length + j + 1`. -/
theorem getElem_append_cons_add_succ (u v : List α) (a : α) {i j : ℕ}
    (hi : i = u.length + j + 1) (hj : j < v.length) :
    (u ++ a :: v)[i]'(by simp; omega) = v[j] := by
  subst hi
  simp [getElem_append_right, Nat.add_assoc]

/-- Two lists which differ only in the entry following `u` have the same entry at every other
position. -/
theorem getElem?_append_cons_of_ne (u v : List α) (a a' : α) {k : ℕ} (h : k ≠ u.length) :
    (u ++ a :: v)[k]? = (u ++ a' :: v)[k]? := by
  rcases Nat.lt_or_ge k u.length with hk | hk
  · rw [getElem?_append_left hk, getElem?_append_left hk]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [getElem?_append_right hk, getElem?_append_right hk, Nat.add_sub_cancel_left]
    match m, h with
    | m + 1, _ => simp

/-- Two lists which differ only in the three entries following `u` have the same entry at every
other position. -/
theorem getElem?_append_cons_cons_cons_of_ne (u v : List α) (a b c a' b' c' : α) {k : ℕ}
    (h₀ : k ≠ u.length) (h₁ : k ≠ u.length + 1) (h₂ : k ≠ u.length + 2) :
    (u ++ a :: b :: c :: v)[k]? = (u ++ a' :: b' :: c' :: v)[k]? := by
  rcases Nat.lt_or_ge k u.length with hk | hk
  · rw [getElem?_append_left hk, getElem?_append_left hk]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [getElem?_append_right hk, getElem?_append_right hk, Nat.add_sub_cancel_left]
    match m, h₀, h₁, h₂ with
    | m + 3, _, _, _ => simp

/-- The first occurrence of `a` splits a list uniquely. -/
theorem append_cons_inj_of_notMem_of_notMem {x₁ x₂ z₁ z₂ : List α} {a : α} (h₁ : a ∉ x₁)
    (h₂ : a ∉ x₂) : x₁ ++ a :: z₁ = x₂ ++ a :: z₂ ↔ x₁ = x₂ ∧ z₁ = z₂ := by
  constructor
  · simp only [append_eq_append_iff, cons_eq_append_iff, cons_eq_cons]
    rintro (⟨c, rfl, ⟨rfl, h⟩ | ⟨d, rfl, rfl⟩⟩ | ⟨c, rfl, ⟨rfl, h⟩ | ⟨d, rfl, rfl⟩⟩) <;> simp_all
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A list `l` is determined by the list obtained by writing `a` after each `g x` for `x ∈ l`, if no
`g x` contains `a` and `g` separates distinct entries. It is enough to ask this for the entries of
the two lists that are compared. -/
theorem eq_of_flatMap_append_singleton_eq {β : Type*} {g : β → List α} {a : α} {l l' : List β}
    (ha : ∀ x ∈ l ++ l', a ∉ g x) (hg : ∀ x ∈ l, ∀ y ∈ l', g x = g y → x = y)
    (h : (l.flatMap fun x ↦ g x ++ [a]) = l'.flatMap fun x ↦ g x ++ [a]) : l = l' := by
  induction l generalizing l' with
  | nil => cases l' <;> simp_all
  | cons x l ih =>
    cases l' with
    | nil => simp at h
    | cons y l' =>
      simp only [flatMap_cons, append_assoc, singleton_append] at h
      obtain ⟨h₁, h₂⟩ :=
        (append_cons_inj_of_notMem_of_notMem (ha x (by simp)) (ha y (by simp))).1 h
      rw [hg x mem_cons_self y mem_cons_self h₁, ih (fun z hz ↦ ha z (by grind))
        (fun z hz w hw ↦ hg z (mem_cons_of_mem _ hz) w (mem_cons_of_mem _ hw)) h₂]

/-- If all entries of `l` are `a` or `b`, and `b` is one of them, then `a :: l` has an entry `a`
followed immediately by an entry `b`. -/
theorem exists_cons_eq_append_cons_cons_of_mem {a b : α} {l : List α}
    (hl : ∀ x ∈ l, x = a ∨ x = b) (hb : b ∈ l) : ∃ u v, a :: l = u ++ a :: b :: v := by
  obtain ⟨u, v, rfl, hu⟩ := eq_append_cons_of_mem hb
  have h : u = replicate u.length a := eq_replicate_of_mem fun x hx ↦
    (hl x (mem_append_left _ hx)).resolve_right fun h ↦ hu (h ▸ hx)
  refine ⟨u, v, ?_⟩
  rw [h, ← cons_append, ← replicate_succ, replicate_succ', append_assoc, singleton_append]

/-- Induction on lists by splitting: if every nonempty list can be written as `u ++ m :: v` with
`P u m v`, then to prove a statement for every list, prove it for the empty list, and for
`u ++ m :: v` with `P u m v` from the statements for `u` and `v`. -/
@[elab_as_elim]
theorem induction_on_append_cons {P : List α → α → List α → Prop}
    (split : ∀ l : List α, l ≠ [] → ∃ u m v, l = u ++ m :: v ∧ P u m v) {motive : List α → Prop}
    (l : List α) (nil : motive [])
    (append_cons : ∀ u m v, P u m v → motive u → motive v → motive (u ++ m :: v)) : motive l := by
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | _ n ih =>
    rcases eq_or_ne l [] with rfl | hl
    · exact nil
    obtain ⟨u, m, v, rfl, h⟩ := split l hl
    simp only [length_append, length_cons] at hn
    exact append_cons u m v h (ih _ (by omega) u rfl) (ih _ (by omega) v rfl)

end List
