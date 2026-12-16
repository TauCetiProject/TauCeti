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
of a member of a list is preserved by a map that is injective on the list. For an entry that lies
in at most one row, for instance in a list of pairwise disjoint rows, this first row is the only
row containing the entry.
-/

public section

namespace List

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A map that is injective on a list preserves the first occurrence index of each member. -/
theorem idxOf_map_eq_of_injectiveOn (w : List α) (f : α → β)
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

/-- Relabelling the entries of a list of rows by an injective map does not move the row in which
an entry first appears. -/
theorem findIdx?_mem_map_map {f : α → β} (hf : Function.Injective f) (rows : List (List α))
    (a : α) :
    (rows.map (map f)).findIdx? (fun row => f a ∈ row) = rows.findIdx? (fun row => a ∈ row) := by
  rw [findIdx?_map]
  congr 1
  funext row
  simp [mem_map_of_injective hf]

omit [DecidableEq β] in
/-- **The row of an entry**: an entry that lies in at most one row of a list of rows lies in row
`i` exactly when row `i` is the first row containing it. -/
theorem mem_getD_iff_findIdx?_eq_some {rows : List (List α)} {a : α}
    (h : rows.Pairwise fun r s => a ∈ r → a ∉ s) {i : ℕ} :
    a ∈ rows.getD i [] ↔ rows.findIdx? (fun row => a ∈ row) = some i := by
  rw [findIdx?_eq_some_iff_getElem]
  constructor
  · intro ha
    have hi : i < rows.length := Nat.lt_of_not_le fun hi => by
      rw [getD_eq_default rows [] hi] at ha
      simp at ha
    rw [getD_eq_getElem rows [] hi] at ha
    refine ⟨hi, by simpa using ha, fun j hj haj => ?_⟩
    exact pairwise_iff_getElem.mp h j i (Nat.lt_trans hj hi) hi hj
      (by simpa using haj) ha
  · rintro ⟨hi, ha, -⟩
    rw [getD_eq_getElem rows [] hi]
    simpa using ha

end List
