/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Branch-and-bound search for the least cost of a labelling

Each vertex `i : Fin k` gets a label `β i` from a finite list. The label of `i` costs
`w i (β i)`, and each pair `i < j` costs `c i j (β i) (β j)`, with all costs in `ℕ`.
`TauCeti.costSearch` decides whether every labelling costs at least a given bound `D`. It labels one
vertex at a time and leaves a branch as soon as the least label costs of the remaining vertices
already reach what is missing to the bound.

The definition is exposed and uses structural recursion, so that `decide +kernel` can evaluate it
on explicit costs.

## Main definitions

* `TauCeti.costSearch`: the search.

## Main statements

* `TauCeti.costSearch_eq_true_iff`: the search returns `true` exactly when every labelling costs at
  least `D`.
-/

public section

open Finset

namespace TauCeti

variable {G : Type*}

/-- A branch-and-bound search. Each vertex in `Fin k` gets a label from `elems`: the label `a` at
`i` costs `w i a`, and the labels `a` at `i` and `b` at `j > i` cost `c i j a b` together. The
search returns `true` exactly when every labelling costs at least `D` (`costSearch_eq_true_iff`).

A step ends the branch if the least costs `min_a w i a` of the vertices sum to at least `D`.
Otherwise it tries every label at the vertex `0`, takes its cost off `D`, and adds the costs of the
pairs at `0` to the costs of the other vertices. -/
@[expose] def costSearch (elems : List G) :
    (k D : ℕ) → (Fin k → G → ℕ) → (Fin k → Fin k → G → G → ℕ) → Bool
  | 0, D, _, _ => D == 0
  | k + 1, D, w, c =>
    decide (D ≤ ∑ i, (elems.map (w i)).min?.getD 0) ||
      elems.all fun a => costSearch elems k (D - w 0 a)
        (fun j b => w j.succ b + c 0 j.succ a b) fun i j => c i.succ j.succ

/-- `costSearch` returns `true` if and only if every labelling `β` with labels from `elems` costs at
least `D`. -/
theorem costSearch_eq_true_iff {elems : List G} :
    ∀ {k D : ℕ} {w : Fin k → G → ℕ} {c : Fin k → Fin k → G → G → ℕ},
      costSearch elems k D w c = true ↔ ∀ β : Fin k → G, (∀ i, β i ∈ elems) →
        D ≤ ∑ i, w i (β i) + ∑ i, ∑ j ∈ Ioi i, c i j (β i) (β j)
  | 0, D, w, c => by simp [costSearch]
  | k + 1, D, w, c => by
    simp only [costSearch, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      costSearch_eq_true_iff]
    refine ⟨fun h β hβ => ?_, fun h => Or.inr fun a ha β hβ => ?_⟩
    · rcases h with h | h
      · exact h.trans <| le_add_right <| sum_le_sum fun i _ =>
          List.min?_getD_le_of_mem (List.mem_map_of_mem (hβ i))
      · have := h (β 0) (hβ 0) (fun i => β i.succ) fun i => hβ i.succ
        simp only [Fin.sum_univ_succ, Fin.sum_Ioi_zero, Fin.sum_Ioi_succ, sum_add_distrib] at this ⊢
        omega
    · have := h (Fin.cons a β) (Fin.cases ha hβ)
      simp only [Fin.sum_univ_succ, Fin.sum_Ioi_zero, Fin.sum_Ioi_succ, sum_add_distrib,
        Fin.cons_zero, Fin.cons_succ] at this ⊢
      omega

end TauCeti
