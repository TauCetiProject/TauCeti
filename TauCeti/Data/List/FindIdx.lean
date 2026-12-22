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
change when every entry is relabelled by an injective map. Similarly, the first occurrence index
of a member of a list is preserved by a map that is injective on the list, and that of any list in
a list of lists by prepending an entry (`List.idxOf_map_cons_cons`). If at most one entry of
a list satisfies a predicate, then the first index whose entry satisfies it is the only one. For
instance, in a list of pairwise disjoint rows, the first row containing an entry is the only one.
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

end List
