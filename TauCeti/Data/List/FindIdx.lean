/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.GetD

/-!
# The row of an entry in a list of rows

The index of the first row containing an entry, `rows.findIdx? (fun row => a ∈ row)`, does not
change when every entry is relabelled by an injective map. Similarly, the first occurrence index of
a member of a list is preserved by a map that is injective on the list, and that of any list in a
list of lists by prepending an entry (`List.idxOf_map_cons_cons`). An injective map preserves the
index of the `n`-th occurrence of every entry (`List.idxOfNth_map_of_injective`). The first
occurrence of the entry at an index is not after this index (`List.idxOf_getElem_le`). If the
entries of a list are pairwise related, then a member occurs before every other element that is not
related to it (`List.Pairwise.idxOf_lt_idxOf`). If at most one entry of a list satisfies a
predicate, then the first index whose entry satisfies it is the only one. For instance, in a list
of pairwise disjoint rows, the first row containing an entry is the only one
(`List.mem_getD_iff_findIdx?_eq_some`).
-/

public section

namespace List

variable {α β : Type*}

/-- A map that is injective on a list preserves the first occurrence index of each member. -/
theorem idxOf_map_eq_of_injectiveOn [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (w : List α) (f : α → β)
    (hf : ∀ ⦃x y⦄, x ∈ w → y ∈ w → f x = f y → x = y) {x : α} (hx : x ∈ w) :
    (w.map f).idxOf (f x) = w.idxOf x := by
  induction w with
  | nil => simp at hx
  | cons a w ih =>
    by_cases hxa : x = a
    · subst x
      simp
    · have hfa : f x ≠ f a := fun h => hxa (hf hx (by simp) h)
      have hx' : x ∈ w := (mem_cons.mp hx).resolve_left hxa
      have hf' : ∀ ⦃x y⦄, x ∈ w → y ∈ w → f x = f y → x = y := by
        intro x y hx' hy' hxy
        exact hf (by simp [hx']) (by simp [hy']) hxy
      rw [map_cons, idxOf_cons_ne _ (Ne.symm hxa),
        idxOf_cons_ne _ (Ne.symm hfa)]
      exact congrArg Nat.succ (ih hf' hx')

/-- Prepending the same entry to every list of a list of lists, and to the list `u`, does not
change the first occurrence index of `u`. -/
@[simp] theorem idxOf_map_cons_cons [BEq α] [LawfulBEq α] (a : α) (l : List (List α))
    (u : List α) : (l.map (a :: ·)).idxOf (a :: u) = l.idxOf u := by
  by_cases hu : u ∈ l
  · exact idxOf_map_eq_of_injectiveOn l (a :: ·) (by simp) hu
  · rw [idxOf_of_notMem hu, idxOf_of_notMem (by simpa using hu), length_map]

/-- The `n`-th entry of `l.map f` satisfying `p` is at the index of the `n`-th entry of `l`
satisfying `p ∘ f`. -/
@[simp]
theorem findIdxNth_map (f : α → β) (p : β → Bool) (l : List α) (n : ℕ) :
    (l.map f).findIdxNth p n = l.findIdxNth (p ∘ f) n := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih => simp only [map_cons, findIdxNth_cons, ih, Function.comp_apply]

/-- An injective map preserves the index of the `n`-th occurrence of each entry. -/
theorem idxOfNth_map_of_injective [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {f : α → β}
    (hf : Function.Injective f) (l : List α) (x : α) (n : ℕ) :
    (l.map f).idxOfNth (f x) n = l.idxOfNth x n := by
  simp only [idxOfNth, findIdxNth_map, Function.comp_def, hf.beq_eq]

/-- The first occurrence of the entry at the index `i` is not after `i`. -/
theorem idxOf_getElem_le [BEq α] [ReflBEq α] {l : List α} {i : ℕ} (hi : i < l.length) :
    l.idxOf l[i] ≤ i :=
  Nat.le_of_not_lt fun h ↦ by simpa using not_of_lt_findIdx h

/-- In a list whose entries are pairwise related by `R`, the first occurrence of a member `a` is
before that of every `b ≠ a` that is not related to `a`; if `b` is not in the list, its index is the
length of the list. For instance, in a strictly increasing list a smaller member occurs first. -/
theorem Pairwise.idxOf_lt_idxOf [BEq α] [LawfulBEq α] {R : α → α → Prop} {l : List α}
    (hl : l.Pairwise R) {a b : α} (ha : a ∈ l) (hne : a ≠ b) (hab : ¬ R b a) :
    l.idxOf a < l.idxOf b := by
  have ha' := idxOf_lt_length_of_mem ha
  refine Nat.lt_of_le_of_ne (Nat.le_of_not_lt fun h ↦ hab ?_) fun h ↦
    hne ((idxOf_inj ha).1 h)
  simpa only [getElem_idxOf] using pairwise_iff_getElem.1 hl _ _ (Nat.lt_trans h ha') ha' h

variable [DecidableEq α] [DecidableEq β]

/-- Relabelling the entries of a list of rows by an injective map does not move the row in which
an entry first appears. -/
theorem findIdx?_mem_map_map {f : α → β} (hf : Function.Injective f) (rows : List (List α))
    (a : α) :
    (rows.map (map f)).findIdx? (fun row => f a ∈ row) = rows.findIdx? (fun row => a ∈ row) := by
  rw [findIdx?_map]
  congr 1
  funext row
  simp [mem_map_of_injective hf]

omit [DecidableEq α] in
/-- If at most one entry of a list satisfies the predicate `p`, and the default value `d` does not
satisfy it, then entry `i`, read with default `d`, satisfies `p` exactly when `i` is the index of
the first entry satisfying `p`. For instance, if `a` lies in at most one row of a list of rows,
then it lies in row `i` exactly when row `i` is the first row containing it. -/
theorem apply_getD_iff_findIdx?_eq_some {l : List α} {p : α → Bool} {d : α}
    (h : l.Pairwise fun x y => p x → ¬ p y) (hd : ¬ p d) {i : ℕ} :
    p (l.getD i d) ↔ l.findIdx? p = some i := by
  rw [findIdx?_eq_some_iff_getElem]
  constructor
  · intro hp
    have hi : i < l.length := Nat.lt_of_not_le fun hi => hd (by rwa [getD_eq_default l d hi] at hp)
    rw [getD_eq_getElem l d hi] at hp
    exact ⟨hi, hp, fun j hj hpj =>
      pairwise_iff_getElem.mp h j i (Nat.lt_trans hj hi) hi hj hpj hp⟩
  · rintro ⟨hi, hp, -⟩
    rwa [getD_eq_getElem l d hi]

/-- In a list of pairwise disjoint rows, the entry `a` lies in row `i` exactly when row `i` is the
first row containing it. Rows beyond the last one are read as empty. -/
theorem mem_getD_iff_findIdx?_eq_some {rows : List (List α)} (h : rows.Pairwise Disjoint) {a : α}
    {i : ℕ} : a ∈ rows.getD i [] ↔ rows.findIdx? (fun row => a ∈ row) = some i := by
  simpa using apply_getD_iff_findIdx?_eq_some (p := fun row => decide (a ∈ row)) (d := [])
    (h.imp fun h => by simpa using @h a) (by simp) (i := i)

end List
