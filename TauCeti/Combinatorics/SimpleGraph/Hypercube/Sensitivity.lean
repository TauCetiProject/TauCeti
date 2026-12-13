/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Combinatorics.SimpleGraph.Hamming
import TauCeti.Combinatorics.DecisionTree.Huang

/-!
# The sensitivity theorem for induced subgraphs of the hypercube

Huang's theorem: every induced subgraph of the hypercube `Q_d` on more than half of its `2 ^ d`
vertices has maximum degree at least `√d`. This file translates the form proved for sets of
Boolean inputs (`TauCeti.exists_sqrt_le_card_flipBlock_mem`) to the graph `hypercube d` and
`SimpleGraph.maxDegree`: the inputs that differ from `x` in exactly one variable are the
neighbours of `x` in the hypercube, so their number inside `s` is at most the degree of `x` in the
subgraph induced on `s`.

## Main results

* `SimpleGraph.sqrt_le_maxDegree_induce_hypercube_of_two_pow_lt`: if `2 ^ d < 2 * #s`, the
  subgraph of `Q_d` induced on `s` has maximum degree at least `√d`.
* `SimpleGraph.sqrt_le_maxDegree_induce_hypercube`: every induced subgraph of `Q_d` on
  `2 ^ (d - 1) + 1` vertices has maximum degree at least `√d`. For `d = 0` there is no such
  subgraph, since `Q_0` has one vertex.

## References

* H. Huang, *Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture*, Annals
  of Mathematics 190 (2019), 949–955; arXiv:1907.00847, Theorem 1.1, p. 1.
* K. Naderi and K. Pankrashkin, *Introduction to Spectral Graph Theory*, Compact Textbooks in
  Mathematics, Birkhäuser, 2025, Exercise 2.4.6, pp. 80–81.
-/

public section

open Finset

namespace SimpleGraph

variable {d : ℕ}

/-- **Huang's theorem, graph form.** If `s` contains more than half of the vertices of the
`d`-cube, that is `2 ^ d < 2 * #s`, then the subgraph of `hypercube d` induced on `s` has maximum
degree at least `√d`. -/
theorem sqrt_le_maxDegree_induce_hypercube_of_two_pow_lt (s : Finset (Fin d → Bool))
    (hs : 2 ^ d < 2 * #s) :
    √d ≤ ((hypercube d).induce (s : Set (Fin d → Bool))).maxDegree := by
  obtain ⟨x, hx, hle⟩ := TauCeti.exists_sqrt_le_card_flipBlock_mem s hs
  refine hle.trans (Nat.cast_le.2 ?_)
  refine le_trans ?_ (degree_le_maxDegree _ ⟨x, hx⟩)
  rw [← card_neighborFinset_eq_degree, ← card_map (Function.Embedding.subtype _)]
  refine card_le_card_of_injOn (fun i ↦ TauCeti.bitFlip i x) (fun i hi ↦ ?_) fun i _ j _ h ↦ ?_
  · rw [mem_coe, mem_filter, TauCeti.flipBlock_singleton] at hi
    refine mem_map.2 ⟨⟨_, hi.2⟩, ?_, rfl⟩
    rw [mem_neighborFinset, comap_adj, Function.Embedding.subtype_apply,
      hypercube_adj_iff_exists_update_not]
    exact ⟨i, TauCeti.bitFlip_apply i x⟩
  · by_contra hij
    have hi : TauCeti.bitFlip i x i = TauCeti.bitFlip j x i := congr_fun h i
    rw [TauCeti.bitFlip_apply_self, TauCeti.bitFlip_apply_of_ne hij] at hi
    exact Bool.not_ne_self _ hi

/-- **The sensitivity theorem, graph form.** Every induced subgraph of the `d`-cube on
`2 ^ (d - 1) + 1` vertices has maximum degree at least `√d`. For `d = 0` the hypothesis is never
satisfied, since `Q_0` has one vertex. -/
theorem sqrt_le_maxDegree_induce_hypercube (s : Finset (Fin d → Bool))
    (hs : #s = 2 ^ (d - 1) + 1) :
    √d ≤ ((hypercube d).induce (s : Set (Fin d → Bool))).maxDegree := by
  refine sqrt_le_maxDegree_induce_hypercube_of_two_pow_lt s ?_
  rcases d with _ | d
  · have := s.card_le_univ
    simp [hs] at this
  · rw [hs, Nat.add_sub_cancel, pow_succ]
    omega

end SimpleGraph
