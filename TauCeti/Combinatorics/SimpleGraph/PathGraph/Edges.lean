/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# The edges of a path graph

The path `SimpleGraph.pathGraph (m + 1)` has the `m` edges `s(k, k + 1)` for `k : Fin m`.

## Main results

* `SimpleGraph.edgeFinset_pathGraph_add_one`: the edges of `pathGraph (m + 1)` as an image of
  `Fin m`.
* `SimpleGraph.sum_edgeFinset_pathGraph_add_one`, `SimpleGraph.prod_edgeFinset_pathGraph_add_one`:
  sums and products over these edges.
-/

public section

namespace SimpleGraph

/-- **Edges of a path graph**: the edges of `pathGraph (m + 1)` are the pairs of consecutive
vertices `k` and `k + 1`, for `k : Fin m`. -/
theorem edgeFinset_pathGraph_add_one (m : ℕ) [Fintype (pathGraph (m + 1)).edgeSet] :
    (pathGraph (m + 1)).edgeFinset = Finset.univ.image fun k : Fin m ↦ s(k.castSucc, k.succ) := by
  ext e
  induction e using Sym2.ind with | _ x y => ?_
  simp only [mem_edgeFinset, mem_edgeSet, pathGraph_adj, Finset.mem_image, Finset.mem_univ,
    true_and, Sym2.eq_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  refine ⟨fun h ↦ ?_, by grind⟩
  rcases h with h | h
  · exact ⟨⟨x, by omega⟩, .inl ⟨rfl, h⟩⟩
  · exact ⟨⟨y, by omega⟩, .inr ⟨rfl, h⟩⟩

/-- **Product over the edges of a path graph**: a product over the edges of `pathGraph (m + 1)` is
the product over `k : Fin m` of the factors at the edges joining `k` and `k + 1`. -/
@[to_additive sum_edgeFinset_pathGraph_add_one
/-- **Sum over the edges of a path graph**: a sum over the edges of `pathGraph (m + 1)` is the sum
over `k : Fin m` of the terms at the edges joining `k` and `k + 1`. -/]
theorem prod_edgeFinset_pathGraph_add_one {M : Type*} [CommMonoid M] {m : ℕ}
    [Fintype (pathGraph (m + 1)).edgeSet] (f : Sym2 (Fin (m + 1)) → M) :
    ∏ e ∈ (pathGraph (m + 1)).edgeFinset, f e = ∏ k : Fin m, f s(k.castSucc, k.succ) := by
  rw [edgeFinset_pathGraph_add_one, Finset.prod_image]
  intro k _ l _ h
  simp only [Sym2.eq_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h
  omega

end SimpleGraph
