/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Matrix.Eigenvalues.Inertia
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Biclique partitions and the Graham–Pollak inequality

A *biclique partition* of a simple graph `G` (`SimpleGraph.IsBicliquePartition`) by two families
`X Y : ι → Finset V` is a decomposition of the edges of `G` into the complete bipartite graphs with
sides `X k` and `Y k`: each such biclique is a subgraph of `G`, and each edge of `G` is joined by
exactly one of them.

Writing `a k` and `b k` for the characteristic vectors of `X k` and `Y k`, a biclique partition
writes the adjacency matrix as `A = ∑ k, (a k b kᵀ + b k a kᵀ)`, so the quadratic form of `A` is
`x ↦ 2 ∑ k, (∑ v ∈ X k, x v) (∑ v ∈ Y k, x v)`. This form vanishes on the subspace where every
sum `∑ v ∈ X k, x v` vanishes, a subspace of codimension at most the number of bicliques. Hence
the number of bicliques is at least the number of positive and at least the number of negative
adjacency eigenvalues. Together with the fact that the complete graph `Kₙ` has `n - 1` negative
eigenvalues, which is not formalised here, this implies the Graham–Pollak theorem that the edges
of `Kₙ` cannot be partitioned into fewer than `n - 1` complete bipartite graphs.

## Main definitions

* `SimpleGraph.IsBicliquePartition`: a partition of the edges of a graph into complete bipartite
  subgraphs, indexed by a type `ι`.

## Main results

* `SimpleGraph.IsBicliquePartition.adjMatrix_eq_sum`: the adjacency matrix is the sum of the
  adjacency matrices `a k b kᵀ + b k a kᵀ` of the bicliques;
* `SimpleGraph.IsBicliquePartition.dotProduct_mulVec_adjMatrix_self`: the quadratic form of the
  adjacency matrix in terms of the sums over the sides of the bicliques;
* `SimpleGraph.IsBicliquePartition.card_le`: the number of bicliques is at least the number of
  positive and at least the number of negative adjacency eigenvalues.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §1.5.2,
  Proposition 1.5.1, p. 12.
* R. L. Graham and H. O. Pollak, *On the addressing problem for loop switching*, Bell System
  Tech. J. 50 (1971), 2495–2519.
-/

public section

open Finset Matrix Module

namespace SimpleGraph

variable {V ι : Type*}

/-- A *biclique partition* of `G` by the families `X Y : ι → Finset V`: the `k`-th biclique joins
each vertex of `X k` to each vertex of `Y k`, every biclique is a subgraph of `G`, and every edge
of `G` is joined by exactly one biclique. The sides `X k` and `Y k` are then disjoint
(`SimpleGraph.IsBicliquePartition.disjoint`). -/
structure IsBicliquePartition (G : SimpleGraph V) (X Y : ι → Finset V) : Prop where
  /-- Every biclique is a subgraph of `G`. -/
  adj {k : ι} {u v : V} : u ∈ X k → v ∈ Y k → G.Adj u v
  /-- Every edge of `G` is joined by exactly one biclique. -/
  existsUnique_of_adj {u v : V} : G.Adj u v → ∃! k, (u ∈ X k ∧ v ∈ Y k) ∨ (v ∈ X k ∧ u ∈ Y k)

namespace IsBicliquePartition

variable {G : SimpleGraph V} {X Y : ι → Finset V}

/-- The two sides of each biclique of a biclique partition are disjoint. -/
theorem disjoint (h : G.IsBicliquePartition X Y) (k : ι) : Disjoint (X k) (Y k) :=
  Finset.disjoint_left.2 fun _ hX hY => (h.adj hX hY).ne rfl

/-- The `(u, v)` entry of the `k`-th summand of `IsBicliquePartition.adjMatrix_eq_sum` is the
indicator of the biclique joining `u` and `v`. -/
private theorem indicator_mul_add_indicator_mul (h : G.IsBicliquePartition X Y) {R : Type*}
    [NonAssocSemiring R] (k : ι) (u v : V)
    [Decidable ((u ∈ X k ∧ v ∈ Y k) ∨ (v ∈ X k ∧ u ∈ Y k))] :
    (X k : Set V).indicator 1 u * (Y k : Set V).indicator 1 v +
        (Y k : Set V).indicator 1 u * (X k : Set V).indicator 1 v =
      if (u ∈ X k ∧ v ∈ Y k) ∨ (v ∈ X k ∧ u ∈ Y k) then (1 : R) else 0 := by
  have hu : ¬(u ∈ X k ∧ u ∈ Y k) := fun ⟨hX, hY⟩ => Finset.disjoint_left.1 (h.disjoint k) hX hY
  by_cases h₁ : u ∈ X k <;> by_cases h₂ : v ∈ Y k <;> by_cases h₃ : v ∈ X k <;>
    by_cases h₄ : u ∈ Y k <;> simp_all

/-- The dot product of `x` with the characteristic vector of `s` is the sum of `x` over `s`. -/
private theorem dotProduct_indicator_one [Fintype V] {R : Type*} [NonAssocSemiring R]
    (x : V → R) (s : Finset V) : x ⬝ᵥ (s : Set V).indicator 1 = ∑ v ∈ s, x v := by
  classical
  simp [dotProduct, Set.indicator_apply, Finset.sum_ite_mem]

/-- **Biclique decomposition of the adjacency matrix.** For a biclique partition of `G`, the
adjacency matrix is `∑ k, (a k b kᵀ + b k a kᵀ)`, where `a k` and `b k` are the characteristic
vectors of `X k` and `Y k`. -/
theorem adjMatrix_eq_sum [Fintype ι] [DecidableRel G.Adj] (h : G.IsBicliquePartition X Y)
    (R : Type*) [NonAssocSemiring R] :
    G.adjMatrix R = ∑ k, (vecMulVec ((X k : Set V).indicator 1) ((Y k : Set V).indicator 1) +
      vecMulVec ((Y k : Set V).indicator 1) ((X k : Set V).indicator 1)) := by
  classical
  ext u v
  simp only [adjMatrix_apply, Matrix.sum_apply, Matrix.add_apply, vecMulVec_apply,
    h.indicator_mul_add_indicator_mul, Finset.sum_boole]
  split_ifs with huv
  · obtain ⟨k, hk, huniq⟩ := h.existsUnique_of_adj huv
    have hfilter : ({j | (u ∈ X j ∧ v ∈ Y j) ∨ (v ∈ X j ∧ u ∈ Y j)} : Finset ι) = {k} := by
      ext j
      grind
    rw [hfilter, card_singleton, Nat.cast_one]
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k _ hk => huv ?_), Nat.cast_zero]
    rcases hk with ⟨hu, hv⟩ | ⟨hv, hu⟩
    exacts [h.adj hu hv, (h.adj hv hu).symm]

/-- **The quadratic form of a biclique partition.** For a biclique partition of `G`, the quadratic
form of the adjacency matrix is `x ↦ 2 ∑ k, (∑ v ∈ X k, x v) (∑ v ∈ Y k, x v)`. -/
theorem dotProduct_mulVec_adjMatrix_self [Fintype V] [Fintype ι] [DecidableRel G.Adj]
    (h : G.IsBicliquePartition X Y) {R : Type*} [CommSemiring R] (x : V → R) :
    x ⬝ᵥ G.adjMatrix R *ᵥ x = 2 * ∑ k, (∑ v ∈ X k, x v) * ∑ v ∈ Y k, x v := by
  classical
  simp only [h.adjMatrix_eq_sum, Matrix.sum_mulVec, dotProduct_sum, add_mulVec, dotProduct_add,
    dotProduct_mulVec, vecMul_vecMulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_comm _ x, dotProduct_indicator_one, Finset.sum_add_distrib]
  rw [two_mul]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- **Graham–Pollak inequality** (Brouwer–Haemers, Proposition 1.5.1). The number of bicliques
in a biclique partition of `G` is at least the number of positive and at least the number of
negative adjacency eigenvalues of `G`. -/
theorem card_le [Fintype V] [DecidableEq V] [Fintype ι] [DecidableRel G.Adj]
    (h : G.IsBicliquePartition X Y) :
    #{i | 0 < G.adjEigenvalues i} ≤ Fintype.card ι ∧
      #{i | G.adjEigenvalues i < 0} ≤ Fintype.card ι := by
  classical
  have hA := G.isHermitian_adjMatrix ℝ
  -- The form of `A` vanishes on the kernel of `x ↦ (∑ v ∈ X k, x v)ₖ`.
  let M : Matrix ι V ℝ := Matrix.of fun k => (X k : Set V).indicator 1
  have hform (x : V → ℝ) (hx : x ∈ LinearMap.ker M.mulVecLin) :
      x ⬝ᵥ G.adjMatrix ℝ *ᵥ x = 0 := by
    have hX (k : ι) : ∑ v ∈ X k, x v = 0 := by
      rw [← dotProduct_indicator_one, dotProduct_comm]
      exact congrFun (LinearMap.mem_ker.1 hx) k
    simp [h.dotProduct_mulVec_adjMatrix_self, hX]
  -- This kernel has codimension at most the number of bicliques.
  have hW : Fintype.card V ≤ Fintype.card ι + finrank ℝ (LinearMap.ker M.mulVecLin) := by
    have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [finrank_fintype_fun_eq_card] at this
    have := (LinearMap.range M.mulVecLin).finrank_le
    rw [finrank_fintype_fun_eq_card] at this
    omega
  -- The counts of positive and negative eigenvalues do not depend on the indexing.
  have hcard (p : ℝ → Prop) [DecidablePred p] :
      #{i | p (G.adjEigenvalues i)} = Fintype.card {i // p (hA.eigenvalues i)} := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr ((Fintype.equivOfCardEq (Fintype.card_fin _)).subtypeEquiv fun i => by
      rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq, adjEigenvalues_def])
  have hpos := hA.card_pos_eigenvalues_add_finrank_le (W := LinearMap.ker M.mulVecLin)
    fun x hx => by simp [hform x hx]
  have hneg := hA.card_neg_eigenvalues_add_finrank_le (W := LinearMap.ker M.mulVecLin)
    fun x hx => by simp [hform x hx]
  rw [hcard (0 < ·), hcard (· < 0)]
  omega

end IsBicliquePartition

end SimpleGraph
