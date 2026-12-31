/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

/-!
# Lattice folds over `Finset` and `List`

The maximum `s.sup' hs f` over a nonempty `Finset` equals the maximum of `f` over all elements of
the subtype `↥s` (`Finset.sup'_coe_sort`), and dually for the minimum `s.inf' hs f`
(`Finset.inf'_coe_sort`). These are the `sup'` and `inf'` analogues of Mathlib's
`Finset.prod_coe_sort`, and they let a maximum over a finite subset of an index set be read as a
maximum over a finite type, for instance as a maximum of the coordinates of a vector indexed
by `↥s`.

For a list `l : List α` and a function `f : α → β`, folding `⊔` or `max` from the right over
`l.map f` with base `⊥` equals `l.toFinset.sup f` (`List.foldr_sup_map_eq_sup_toFinset`,
`List.foldr_max_map_eq_sup_toFinset`).
-/

public section

namespace Finset

/-- The maximum of `f` over all elements of the subtype `↥s` is its maximum over `s`. -/
theorem sup'_coe_sort {α β : Type*} [SemilatticeSup α] {s : Finset β} (hs : s.Nonempty)
    (f : β → α) :
    univ.sup' (univ_nonempty_iff.2 hs.to_subtype) (fun i : s ↦ f i) = s.sup' hs f :=
  le_antisymm (sup'_le _ _ fun i _ ↦ le_sup' f i.prop)
    (sup'_le _ _ fun t ht ↦ le_sup' (fun i : s ↦ f i) (mem_univ ⟨t, ht⟩))

/-- The minimum of `f` over all elements of the subtype `↥s` is its minimum over `s`. -/
theorem inf'_coe_sort {α β : Type*} [SemilatticeInf α] {s : Finset β} (hs : s.Nonempty)
    (f : β → α) :
    univ.inf' (univ_nonempty_iff.2 hs.to_subtype) (fun i : s ↦ f i) = s.inf' hs f :=
  sup'_coe_sort (α := αᵒᵈ) hs f

end Finset

namespace List

/-- Folding `⊔` from the right over `l.map f` with base `⊥` equals `l.toFinset.sup f`. -/
theorem foldr_sup_map_eq_sup_toFinset {α β : Type*} [DecidableEq α] [SemilatticeSup β]
    [OrderBot β] (l : List α) (f : α → β) :
    (l.map f).foldr (· ⊔ ·) ⊥ = l.toFinset.sup f := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- Folding `max` from the right over `l.map f` with base `⊥` equals `l.toFinset.sup f`. -/
theorem foldr_max_map_eq_sup_toFinset {α β : Type*} [DecidableEq α] [LinearOrder β]
    [OrderBot β] (l : List α) (f : α → β) :
    (l.map f).foldr max ⊥ = l.toFinset.sup f := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

end List
