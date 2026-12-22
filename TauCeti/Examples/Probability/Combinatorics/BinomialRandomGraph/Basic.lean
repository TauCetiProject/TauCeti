/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic

/-!
# Regression examples: finite edge patterns and restriction laws of binomial random graphs

* On `Fin 3`, the pattern with the pair `s(0, 1)` present and `s(0, 2)` absent has probability
  `p (1 - p)`, which is `1/4` at `p = 1/2`; the empty pattern has probability `1`.
* At `p = 0` a prescribed edge and at `p = 1` a prescribed non-edge have probability `0`.
* Restricting `G(Fin 3, p)` along `Fin 2 ↪ Fin 3` gives `G(Fin 2, p)`: the edge `s(0, 1)` has
  probability `p` on both sides.
* The edgeless graph on zero vertices and on one vertex is induced with probability `1`.
* Two distinct vertices are adjacent in the complement of `G(V, p)` with probability `1 - p`.
* In `G(ℕ, p)`, the induced graphs on `{0, 1}` and on `{2, 3}` are independent.
-/

open MeasureTheory ProbabilityTheory unitInterval SimpleGraph

-- The pattern with `s(0, 1)` present and `s(0, 2)` absent has probability `p (1 - p)`.
example (p : I) :
    G(Fin 3, p).real {G | (({s(0, 1)} : Finset (Sym2 (Fin 3))) : Set _) ⊆ G.edgeSet ∧
      Disjoint (({s(0, 2)} : Finset (Sym2 (Fin 3))) : Set _) G.edgeSet} =
      p * (1 - p) := by
  simpa using binomialRandom_real_setOf_subset_and_disjoint_edgeSet p
    (A := {s(0, 1)}) (B := {s(0, 2)}) (by simp) (by simp) (by simp)

-- At `p = 1/2` the same pattern has probability `1/4`.
example (p : I) (hp : (p : ℝ) = 1 / 2) :
    G(Fin 3, p).real {G | (({s(0, 1)} : Finset (Sym2 (Fin 3))) : Set _) ⊆ G.edgeSet ∧
      Disjoint (({s(0, 2)} : Finset (Sym2 (Fin 3))) : Set _) G.edgeSet} =
      1 / 4 := by
  rw [binomialRandom_real_setOf_subset_and_disjoint_edgeSet p (by simp) (by simp) (by simp), hp]
  norm_num

-- The empty pattern has probability `1`.
example (p : I) :
    G(ℕ, p) {G | ((∅ : Finset (Sym2 ℕ)) : Set (Sym2 ℕ)) ⊆ G.edgeSet ∧
      Disjoint ((∅ : Finset (Sym2 ℕ)) : Set (Sym2 ℕ)) G.edgeSet} = 1 := by
  rw [binomialRandom_setOf_subset_and_disjoint_edgeSet p (by simp) (by simp) (by simp)]
  simp

-- At `p = 0` a prescribed edge, and at `p = 1` a prescribed non-edge, has probability `0`.
example : G(Fin 2, 0).real {G | G.Adj 0 1} = 0 := by
  rw [binomialRandom_real_setOf_adj 0 (by decide)]
  simp

example : G(Fin 2, 1).real {G | ¬ G.Adj 0 1} = 0 := by
  rw [binomialRandom_real_setOf_not_adj 1 (by decide)]
  simp

-- Restricting `G(Fin 3, p)` along `Fin 2 ↪ Fin 3` gives `G(Fin 2, p)`.
example (p : I) : G(Fin 3, p).map (SimpleGraph.comap Fin.castSuccEmb) = G(Fin 2, p) :=
  binomialRandom_map_comap p Fin.castSuccEmb

-- The edge `s(0, 1)` has probability `p` on both sides.
example (p : I) :
    G(Fin 3, p).real {G | G.Adj 0 1} = p ∧
      (G(Fin 3, p).map (SimpleGraph.comap Fin.castSuccEmb)).real {H | H.Adj 0 1} = p := by
  rw [binomialRandom_map_comap]
  exact ⟨binomialRandom_real_setOf_adj p (by decide),
    binomialRandom_real_setOf_adj p (by decide)⟩

-- The edgeless graph on zero vertices, and on one vertex, is induced with probability `1`.
example (p : I) : G(ℕ, p) {G | G.comap (Fin.valEmbedding : Fin 0 ↪ ℕ) = ⊥} = 1 := by
  rw [binomialRandom_setOf_comap_eq]
  simp

example (p : I) : G(ℕ, p) {G | G.comap (Fin.valEmbedding : Fin 1 ↪ ℕ) = ⊥} = 1 := by
  rw [binomialRandom_setOf_comap_eq]
  simp

-- Two distinct vertices are adjacent in the complement of `G(V, p)` with probability `1 - p`.
example (p : I) : (G(Fin 2, p).map compl).real {G | G.Adj 0 1} = 1 - p := by
  rw [binomialRandom_map_compl, binomialRandom_real_setOf_adj _ (by decide), coe_symm_eq]

-- In `G(ℕ, p)` the induced graphs on `{0, 1}` and on `{2, 3}` are independent.
example (p : I) :
    IndepFun (SimpleGraph.comap (Fin.valEmbedding : Fin 2 ↪ ℕ))
      (SimpleGraph.comap ((Fin.valEmbedding : Fin 2 ↪ ℕ).trans (addRightEmbedding 2)))
      G(ℕ, p) := by
  refine indepFun_comap_binomialRandom p (Sym2.disjoint_range_map (Set.disjoint_left.mpr ?_))
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  simp only [Function.Embedding.trans_apply, Fin.valEmbedding_apply, addRightEmbedding_apply]
    at hj
  omega
