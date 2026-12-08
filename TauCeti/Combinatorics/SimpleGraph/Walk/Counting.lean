/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-!
# Walks from a vertex, sorted by length and second vertex

A walk that starts at `x` and ends anywhere is an element of `Σ z, G.Walk x z`. These lemmas
describe sets of such walks: the walks of length `0`, and the walks of length `n + 1` sorted by
their second vertex `q.2.getVert 1`, which is a neighbour of `x`. They are the versions for a free
end point of `SimpleGraph.Walk.setOfPred_length_eq_zero` and
`SimpleGraph.Walk.setOfPred_length_eq_add_one` of Mathlib.

## Main results

* `SimpleGraph.Walk.setOfPred_sigma_length_eq_zero`: the only walk of length `0` from `x` is the
  empty walk at `x`.
* `SimpleGraph.Walk.setOfPred_sigma_getVert_one_eq_empty_of_not_adj`: no walk of length `n + 1`
  from `x` has a second vertex `y` that is not a neighbour of `x`.
* `SimpleGraph.Walk.setOfPred_sigma_length_eq_add_one`: in a locally finite graph, the walks of
  length `n + 1` from `y` are the union, over the neighbours `z` of `y`, of the walks with second
  vertex `z`.
-/

public section

namespace SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V}

/-- The only walk of length `0` from `x` is the empty walk at `x`. -/
theorem setOfPred_sigma_length_eq_zero (x : V) :
    {q : Σ z, G.Walk x z | q.2.length = 0} = {⟨x, .nil⟩} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro ⟨z, _ | _⟩ hp
    · rfl
    · simp at hp
  · rintro _ rfl
    exact Walk.length_nil

/-- No walk of length `n + 1` from `x` has a second vertex `y` that is not a neighbour of `x`. -/
theorem setOfPred_sigma_getVert_one_eq_empty_of_not_adj {x y : V} (h : ¬G.Adj x y)
    (P : (Σ z, G.Walk x z) → Prop) (n : ℕ) :
    {q : Σ z, G.Walk x z | P q ∧ q.2.length = n + 1 ∧ q.2.getVert 1 = y} = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro ⟨z, p⟩ ⟨-, hlen, hy⟩
  exact h (by simpa [hy] using p.adj_getVert_succ (i := 0) (lt_of_lt_of_eq n.succ_pos hlen.symm))

/-- In a locally finite graph, the walks of length `n + 1` from `y` that satisfy `P` are the union,
over the neighbours `z` of `y`, of those walks with second vertex `z`. -/
theorem setOfPred_sigma_length_eq_add_one [G.LocallyFinite] (y : V)
    (P : (Σ z, G.Walk y z) → Prop) (n : ℕ) : {q : Σ z, G.Walk y z | P q ∧ q.2.length = n + 1} =
      ⋃ z ∈ G.neighborFinset y, {q | P q ∧ q.2.length = n + 1 ∧ q.2.getVert 1 = z} := by
  refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun _ _ _ hq => ⟨hq.1, hq.2.1⟩)
  rintro ⟨w, q⟩ ⟨hP, hlen⟩
  refine Set.mem_biUnion (x := q.getVert 1) ?_ ⟨hP, hlen, rfl⟩
  simpa using q.adj_getVert_succ (i := 0) (lt_of_lt_of_eq n.succ_pos hlen.symm)

end SimpleGraph.Walk
