/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fin.Tuple.Sort
public import TauCeti.GroupTheory.BranchTuple.Hurwitz.Basic

/-!
# Sorting the orders of a branch tuple by Hurwitz moves

A braid `b : BraidGroup r` acts on a branch tuple `t` by Hurwitz moves, and the order of the entry
at position `k` after the action is the order of the entry at position `(permHom r b)⁻¹ k` before
it (`TauCeti.BranchTuple.orderOf_hurwitzAction_apply_eq`). Thus a braid sorts the list of orders of
a branch tuple exactly when the permuted order tuple is nondecreasing.

Every branch tuple has such a sorting braid: the stable sorting permutation `Tuple.sort` of its
order tuple is realised by a braid because `TauCeti.BraidGroup.permHom_surjective` is surjective.
The sorted order list is unique, so it is the merge sort of the original list of orders, and any two
sorting braids give the same sorted order list.

## Main results

* `TauCeti.BranchTuple.orderOf_hurwitzAction_eq_mergeSort`: a braid whose Hurwitz action makes the
  orders nondecreasing produces exactly the merge-sorted order list.
* `TauCeti.BranchTuple.exists_hurwitzAction_orderOf_eq_mergeSort`: every branch tuple has a
  sorting braid.
* `TauCeti.BranchTuple.orderOf_hurwitzAction_eq_of_monotone`: any two sorting braids give the same
  sorted order list.
-/

public section

namespace TauCeti

namespace BranchTuple

open BraidGroup Function

variable {G : Type*} [Group G] {r : ℕ}

/-- A braid whose Hurwitz action makes the orders nondecreasing produces exactly the merge-sorted
order list. -/
theorem orderOf_hurwitzAction_eq_mergeSort (b : BraidGroup r) (t : BranchTuple r G)
    (hb : Monotone fun k => orderOf (hurwitzAction b t k)) :
    (List.ofFn fun k => orderOf (hurwitzAction b t k)) =
      (List.ofFn fun k => orderOf (t k)).mergeSort (· ≤ ·) := by
  let f : Fin r → ℕ := fun k => orderOf (t k)
  have hg : (fun k => orderOf (hurwitzAction b t k)) = f ∘ ⇑((permHom r b)⁻¹) := by
    funext k
    rw [Function.comp_apply, orderOf_hurwitzAction_apply_eq]
  have hmono : Monotone (f ∘ ⇑((permHom r b)⁻¹)) := by
    rw [← hg]
    exact hb
  have hsort : f ∘ ⇑((permHom r b)⁻¹) = f ∘ Tuple.sort f :=
    Tuple.comp_sort_eq_comp_iff_monotone.mpr hmono
  rw [hg, hsort, Tuple.ofFn_comp_sort f]

/-- Every branch tuple has a braid that makes the orders nondecreasing. -/
theorem exists_hurwitzAction_orderOf_eq_mergeSort (t : BranchTuple r G) :
    ∃ b : BraidGroup r,
      (List.ofFn fun k => orderOf (hurwitzAction b t k)) =
        (List.ofFn fun k => orderOf (t k)).mergeSort (· ≤ ·) := by
  classical
  let f : Fin r → ℕ := fun k => orderOf (t k)
  obtain ⟨b, hb⟩ := permHom_surjective r (Tuple.sort f)⁻¹
  refine ⟨b, orderOf_hurwitzAction_eq_mergeSort b t ?_⟩
  have hfun : (fun k => orderOf (hurwitzAction b t k)) = f ∘ Tuple.sort f := by
    funext k
    rw [Function.comp_apply, orderOf_hurwitzAction_apply_eq, hb]
    simp [f]
  rw [hfun]
  exact Tuple.monotone_sort f

/-- Any two sorting braids give the same sorted order list. -/
theorem orderOf_hurwitzAction_eq_of_monotone {b₁ b₂ : BraidGroup r} {t : BranchTuple r G}
    (h₁ : Monotone fun k => orderOf (hurwitzAction b₁ t k))
    (h₂ : Monotone fun k => orderOf (hurwitzAction b₂ t k)) :
    (List.ofFn fun k => orderOf (hurwitzAction b₁ t k)) =
      (List.ofFn fun k => orderOf (hurwitzAction b₂ t k)) := by
  rw [orderOf_hurwitzAction_eq_mergeSort b₁ t h₁, orderOf_hurwitzAction_eq_mergeSort b₂ t h₂]

end BranchTuple

end TauCeti
