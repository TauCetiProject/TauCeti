/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.IsolatedCount
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.Order.Field.Power
import TauCeti.Analysis.SpecialFunctions.Exp.BinomialApproximation
import TauCeti.Analysis.SpecificLimits.OneSubDivPow
import TauCeti.Combinatorics.SimpleGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.NeighborSetWindow
import TauCeti.MeasureTheory.Integral.Bochner.Finset
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.ExtensionWitness
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.IsolatedCount
import TauCeti.Probability.Moments.Covariance.Basic

/-!
# Neighbourhoods in `G(V, p)` and second moments of vertex counts

This file computes the joint law of the neighbourhoods of two vertices of the binomial random graph
`G(V, p)` on a finite vertex type with `n` vertices, and from it and the law of one neighbourhood
the first two moments of the counts of isolated vertices and of vertices of degree one.

* The neighbourhood of a vertex `u` is a prescribed set `S ∌ u` with probability
  `p ^ #S * (1 - p) ^ (n - 1 - #S)` (`SimpleGraph.binomialRandom_real_setOf_neighborSet_eq`).
  For two distinct vertices `u, w` and sets `S, T` containing
  neither, `u, w` are nonadjacent with neighbourhoods `S, T` with probability
  `p ^ (#S + #T) * (1 - p) ^ ((n - 2 - #S) + (n - 2 - #T) + 1)`, and adjacent with neighbourhoods
  `S ∪ {w}, T ∪ {u}` with probability `p ^ (#S + #T + 1) * (1 - p) ^ ((n - 2 - #S) + (n - 2 - #T))`.
  Each of these events prescribes the status of every pair at `u` or `w`, so these are finite edge
  pattern probabilities. Both cases are also stated at once: for `S ∌ u` and `T ∌ w` that agree on
  whether `u` and `w` are adjacent, the neighbourhoods are `S` and `T` with probability
  `p ^ k * (1 - p) ^ (2 n - 3 - k)`, where `k` is the number of pairs joining `u` to `S` or `w` to
  `T`. This is read off the window of the `2 n - 3` pairs containing `u` or `w`, see
  `TauCeti.Combinatorics.SimpleGraph.NeighborSetWindow`.
* The number `X` of isolated vertices has mean `μ = n (1 - p) ^ (n - 1)` and variance
  `μ (1 - (1 - p) ^ (n - 1)) + n (n - 1) p (1 - p) ^ (2 n - 3)`.
* The number `D_v` of neighbours of degree one of a vertex `v`, that is the number of vertices whose
  only neighbour is `v`, has mean `e₁ = (n - 1) p (1 - p) ^ (n - 2)` and second moment
  `e₁ + (n - 1) (n - 2) p ^ 2 (1 - p) ^ (2 n - 5)`.
* The number `Y = ∑ᵥ D_v` of vertices of degree one has variance
  `n e₁ (1 - e₁) + n (n - 1) (c - e₁ ^ 2)`, where
  `c = p (1 - p) ^ (2 n - 4) + (n - 2) ^ 2 p ^ 2 (1 - p) ^ (2 n - 5)` is the probability that two
  given vertices both have degree one.

These are the moments that enter the normal approximation of the number of isolated vertices by its
size-bias coupling, which erases the edges at a uniformly chosen vertex `I`: the difference of the
two counts is `D_I` plus the indicator that `I` is not isolated.

## Main results

* `SimpleGraph.binomialRandom_real_setOf_neighborSet_eq_and_neighborSet_eq` and
  `SimpleGraph.binomialRandom_real_setOf_neighborSet_eq_insert_and_neighborSet_eq_insert`: the
  joint law of two neighbourhoods, of nonadjacent and of adjacent vertices;
* `SimpleGraph.binomialRandom_real_setOf_neighborSet_eq_and_neighborSet_eq_of_mem_iff_mem`: the
  joint law of two neighbourhoods that agree on whether the two vertices are adjacent;
* `SimpleGraph.integral_sum_indicator_isIsolated` and
  `SimpleGraph.variance_sum_indicator_isIsolated`: the mean and the variance of the number of
  isolated vertices;
* `SimpleGraph.variance_isolatedCount` and `SimpleGraph.variance_isolatedCount_pos`: the factored
  form of this variance on at least two vertices, stated for `SimpleGraph.isolatedCount`, and its
  positivity for `0 < p < 1`;
* `SimpleGraph.isEquivalent_variance_isolatedCount`: this variance is asymptotic to `2 n² p` when
  `n → ∞` and `n p → 0`;
* `SimpleGraph.variance_isolatedCount_le` and
  `SimpleGraph.exp_neg_one_mul_min_le_variance_isolatedCount`: for `n ≥ 2`, up to constant factors
  this variance is the smaller of the mean `μ` and `n ^ 2 p`;
* `SimpleGraph.tendsto_variance_isolatedCount_atTop_iff`: it tends to infinity exactly when both
  `μ` and `n ^ 2 p` do;
* `SimpleGraph.isTheta_variance_isolatedCount`: it is of order `n ^ (2 - α)` when `n ^ α p` tends
  to a positive constant and `α ≥ 1`;
* `SimpleGraph.card_sq_mul_le_variance_isolatedCount`: the lower bound
  `n² p (1 - p) ^ (2 n - 3)` on this variance;
* `SimpleGraph.integral_sum_indicator_neighborSet_eq_singleton` and
  `SimpleGraph.integral_sq_sum_indicator_neighborSet_eq_singleton`: the first two moments of the
  number of neighbours of degree one of a vertex;
* `SimpleGraph.variance_sum_sum_indicator_neighborSet_eq_singleton`: the variance of the number of
  vertices of degree one.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, Example 3.9 and
  Theorem 3.17.
-/

public section

open MeasureTheory Measure ProbabilityTheory unitInterval Filter Asymptotics
open scoped Finset Topology

namespace SimpleGraph

variable {V : Type*}

section Pair

variable [DecidableEq V] {u w : V} {S T : Finset V}

/-- The pairs other than `s(u, w)` that join `u` to `S` or `w` to `T`. -/
private def pairIn (u w : V) (S T : Finset V) : Finset (Sym2 V) :=
  S.image (s(u, ·)) ∪ T.image (s(w, ·))

private theorem coe_pairIn_subset_compl_diagSet (huS : u ∉ S) (hwT : w ∉ T) :
    (pairIn u w S T : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
  rw [pairIn, Finset.coe_union]
  exact Set.union_subset (Sym2.coe_image_mk_right_subset_compl_diagSet huS)
    (Sym2.coe_image_mk_right_subset_compl_diagSet hwT)

private theorem mk_notMem_pairIn (hwS : w ∉ S) (huT : u ∉ T) : s(u, w) ∉ pairIn u w S T := by
  rw [pairIn, Finset.mem_union, not_or]
  exact ⟨(Sym2.mkEmbedding u).injective.mem_finset_image.not.2 hwS,
    Sym2.eq_swap ▸ (Sym2.mkEmbedding w).injective.mem_finset_image.not.2 huT⟩

private theorem coe_pairIn_subset_edgeSet {G : SimpleGraph V} :
    (pairIn u w S T : Set (Sym2 V)) ⊆ G.edgeSet ↔ (∀ x ∈ S, G.Adj u x) ∧ ∀ x ∈ T, G.Adj w x := by
  rw [pairIn, Finset.coe_union, Set.union_subset_iff, coe_image_mk_subset_edgeSet,
    coe_image_mk_subset_edgeSet]

private theorem card_pairIn (huw : u ≠ w) (hwS : w ∉ S) : #(pairIn u w S T) = #S + #T := by
  rw [pairIn, Finset.card_union_of_disjoint (Sym2.disjoint_image_mk_image_mk huw hwS),
    Finset.card_image_of_injective (f := (s(u, ·))) _ (Sym2.mkEmbedding u).injective,
    Finset.card_image_of_injective (f := (s(w, ·))) _ (Sym2.mkEmbedding w).injective]

variable [Fintype V]

/-- The pairs other than `s(u, w)` that join `u` to a vertex outside `S` or `w` to a vertex
outside `T`. -/
private def pairOut (u w : V) (S T : Finset V) : Finset (Sym2 V) :=
  (Finset.univ \ insert u (insert w S)).image (s(u, ·)) ∪
    (Finset.univ \ insert w (insert u T)).image (s(w, ·))

private theorem disjoint_coe_pairOut_edgeSet {G : SimpleGraph V} :
    Disjoint (pairOut u w S T : Set (Sym2 V)) G.edgeSet ↔
      (∀ x, ¬x = u ∧ ¬x = w ∧ x ∉ S → ¬ G.Adj u x) ∧
        ∀ x, ¬x = w ∧ ¬x = u ∧ x ∉ T → ¬ G.Adj w x := by
  simp only [pairOut, Finset.coe_union, Set.disjoint_union_left, disjoint_coe_image_mk_edgeSet,
    Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]

/-- Two vertices `u ≠ w` are nonadjacent with neighbourhoods `S` and `T` exactly when the pairs of
`pairIn` are edges and neither `s(u, w)` nor a pair of `pairOut` is one. -/
private theorem neighborSet_eq_and_neighborSet_eq_iff {G : SimpleGraph V} (hwS : w ∉ S) :
    G.neighborSet u = S ∧ G.neighborSet w = T ↔
      (pairIn u w S T : Set (Sym2 V)) ⊆ G.edgeSet ∧
        Disjoint ((insert s(u, w) (pairOut u w S T) : Finset (Sym2 V)) : Set (Sym2 V))
          G.edgeSet := by
  rw [Finset.coe_insert, Set.disjoint_insert_left, coe_pairIn_subset_edgeSet,
    disjoint_coe_pairOut_edgeSet, mem_edgeSet]
  simp only [Set.ext_iff, mem_neighborSet, Finset.mem_coe]
  grind [adj_comm]

/-- Two vertices `u ≠ w` are adjacent with neighbourhoods `insert w S` and `insert u T` exactly
when `s(u, w)` and the pairs of `pairIn` are edges and no pair of `pairOut` is one. -/
private theorem neighborSet_eq_insert_and_neighborSet_eq_insert_iff {G : SimpleGraph V} :
    G.neighborSet u = ↑(insert w S) ∧ G.neighborSet w = ↑(insert u T) ↔
      ((insert s(u, w) (pairIn u w S T) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet ∧
        Disjoint (pairOut u w S T : Set (Sym2 V)) G.edgeSet := by
  simp only [Finset.coe_insert, Set.insert_subset_iff, coe_pairIn_subset_edgeSet,
    disjoint_coe_pairOut_edgeSet, mem_edgeSet, Set.ext_iff, mem_neighborSet,
    Set.mem_insert_iff, Finset.mem_coe]
  grind [adj_comm]

private theorem coe_pairOut_subset_compl_diagSet :
    (pairOut u w S T : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
  rw [pairOut, Finset.coe_union]
  exact Set.union_subset (Sym2.coe_image_mk_right_subset_compl_diagSet (by simp))
    (Sym2.coe_image_mk_right_subset_compl_diagSet (by simp))

private theorem disjoint_pairIn_pairOut (huw : u ≠ w) (hwS : w ∉ S) (huT : u ∉ T) :
    Disjoint (pairIn u w S T) (pairOut u w S T) := by
  rw [pairIn, pairOut, Finset.disjoint_union_left, Finset.disjoint_union_right,
    Finset.disjoint_union_right]
  have hS : Disjoint S (Finset.univ \ insert u (insert w S)) :=
    Finset.disjoint_sdiff.mono_right (Finset.sdiff_subset_sdiff le_rfl
      ((Finset.subset_insert w S).trans (Finset.subset_insert u _)))
  have hT : Disjoint T (Finset.univ \ insert w (insert u T)) :=
    Finset.disjoint_sdiff.mono_right (Finset.sdiff_subset_sdiff le_rfl
      ((Finset.subset_insert u T).trans (Finset.subset_insert w _)))
  exact ⟨⟨(Finset.disjoint_image (Sym2.mkEmbedding u).injective).2 hS,
    Sym2.disjoint_image_mk_image_mk huw hwS⟩, Sym2.disjoint_image_mk_image_mk huw.symm huT,
    (Finset.disjoint_image (Sym2.mkEmbedding w).injective).2 hT⟩

private theorem mk_notMem_pairOut : s(u, w) ∉ pairOut u w S T := by
  rw [pairOut, Finset.mem_union, not_or]
  exact ⟨(Sym2.mkEmbedding u).injective.mem_finset_image.not.2 (by simp),
    Sym2.eq_swap ▸ (Sym2.mkEmbedding w).injective.mem_finset_image.not.2 (by simp)⟩

private theorem card_pairOut (huw : u ≠ w) (huS : u ∉ S) (hwS : w ∉ S) (huT : u ∉ T)
    (hwT : w ∉ T) :
    #(pairOut u w S T) = Fintype.card V - 2 - #S + (Fintype.card V - 2 - #T) := by
  rw [pairOut, Finset.card_union_of_disjoint (Sym2.disjoint_image_mk_image_mk huw (by simp)),
    Finset.card_image_of_injective (f := (s(u, ·))) _ (Sym2.mkEmbedding u).injective,
    Finset.card_image_of_injective (f := (s(w, ·))) _ (Sym2.mkEmbedding w).injective,
    Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_insert_of_notMem (by simp [huw, huS]), Finset.card_insert_of_notMem hwS,
    Finset.card_insert_of_notMem (by simp [huw.symm, hwT]), Finset.card_insert_of_notMem huT]
  omega

end Pair

variable [Fintype V] (p : I)

/-- Two vertices `u ≠ w` of `G(V, p)` are nonadjacent with prescribed neighbourhoods `S` and `T`,
neither of which contains `u` or `w`, with probability
`p ^ (#S + #T) * (1 - p) ^ ((|V| - 2 - #S) + (|V| - 2 - #T) + 1)`. -/
theorem binomialRandom_real_setOf_neighborSet_eq_and_neighborSet_eq {u w : V} (huw : u ≠ w)
    {S T : Finset V} (huS : u ∉ S) (hwS : w ∉ S) (huT : u ∉ T) (hwT : w ∉ T) :
    G(V, p).real {G | G.neighborSet u = S ∧ G.neighborSet w = T} =
      (p : ℝ) ^ (#S + #T) *
        (1 - p : ℝ) ^ (Fintype.card V - 2 - #S + (Fintype.card V - 2 - #T) + 1) := by
  classical
  have hB : ((insert s(u, w) (pairOut u w S T) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆
      Sym2.diagSetᶜ := by
    rw [Finset.coe_insert]
    exact Set.insert_subset (by simpa using huw) coe_pairOut_subset_compl_diagSet
  simp_rw [neighborSet_eq_and_neighborSet_eq_iff hwS]
  rw [binomialRandom_real_setOf_subset_and_disjoint_edgeSet p
      (coe_pairIn_subset_compl_diagSet huS hwT) hB
      (Finset.disjoint_insert_right.2 ⟨mk_notMem_pairIn hwS huT,
        disjoint_pairIn_pairOut huw hwS huT⟩),
    card_pairIn huw hwS, Finset.card_insert_of_notMem mk_notMem_pairOut,
    card_pairOut huw huS hwS huT hwT]

/-- Two vertices `u ≠ w` of `G(V, p)` are adjacent with prescribed neighbourhoods `insert w S` and
`insert u T`, where neither `S` nor `T` contains `u` or `w`, with probability
`p ^ (#S + #T + 1) * (1 - p) ^ ((|V| - 2 - #S) + (|V| - 2 - #T))`. -/
theorem binomialRandom_real_setOf_neighborSet_eq_insert_and_neighborSet_eq_insert [DecidableEq V]
    {u w : V} (huw : u ≠ w) {S T : Finset V} (huS : u ∉ S) (hwS : w ∉ S) (huT : u ∉ T)
    (hwT : w ∉ T) :
    G(V, p).real {G | G.neighborSet u = ↑(insert w S) ∧ G.neighborSet w = ↑(insert u T)} =
      (p : ℝ) ^ (#S + #T + 1) *
        (1 - p : ℝ) ^ (Fintype.card V - 2 - #S + (Fintype.card V - 2 - #T)) := by
  have hA : ((insert s(u, w) (pairIn u w S T) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆
      Sym2.diagSetᶜ := by
    rw [Finset.coe_insert]
    exact Set.insert_subset (by simpa using huw) (coe_pairIn_subset_compl_diagSet huS hwT)
  simp_rw [neighborSet_eq_insert_and_neighborSet_eq_insert_iff]
  rw [binomialRandom_real_setOf_subset_and_disjoint_edgeSet p hA coe_pairOut_subset_compl_diagSet
      (Finset.disjoint_insert_left.2 ⟨mk_notMem_pairOut, disjoint_pairIn_pairOut huw hwS huT⟩),
    Finset.card_insert_of_notMem (mk_notMem_pairIn hwS huT), card_pairIn huw hwS,
    card_pairOut huw huS hwS huT hwT]

/-- The pairs containing `u` are non-diagonal. -/
private theorem coe_incidenceFinset_top_subset [DecidableEq V] (u : V) :
    ((⊤ : SimpleGraph V).incidenceFinset u : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
  rw [coe_incidenceFinset]
  exact (incidenceSet_subset _ u).trans (edgeSet_subset_compl_diagSet _)

/-- The pairs joining `u` to a finite set `s ∌ u` contain `u`. -/
private theorem map_mkEmbedding_subset_incidenceFinset_top [DecidableEq V] {u : V} {s : Finset V}
    (hu : u ∉ s) : s.map (Sym2.mkEmbedding u) ⊆ (⊤ : SimpleGraph V).incidenceFinset u := by
  rw [← Finset.coe_subset, Finset.coe_map, coe_incidenceFinset]
  exact image_mkEmbedding_subset_incidenceSet_top hu

/-- **Joint neighbourhood laws.** In `G(V, p)` the neighbour sets of two distinct vertices `u` and
`v` are given finite sets `s ∌ u` and `t ∌ v`, which agree on whether `u` and `v` are adjacent,
with probability `p ^ k * (1 - p) ^ (2 |V| - 3 - k)`, where `k` is the number of pairs joining `u`
to `s` or `v` to `t`. -/
theorem binomialRandom_real_setOf_neighborSet_eq_and_neighborSet_eq_of_mem_iff_mem [DecidableEq V]
    {u v : V} (huv : u ≠ v) {s t : Finset V} (hu : u ∉ s) (hv : v ∉ t) (hst : v ∈ s ↔ u ∈ t) :
    G(V, p).real {G | G.neighborSet u = s ∧ G.neighborSet v = t} =
      (p : ℝ) ^ #(s.map (Sym2.mkEmbedding u) ∪ t.map (Sym2.mkEmbedding v)) *
        (1 - p : ℝ) ^ (2 * Fintype.card V - 3 -
          #(s.map (Sym2.mkEmbedding u) ∪ t.map (Sym2.mkEmbedding v))) := by
  have hS : (((⊤ : SimpleGraph V).incidenceFinset u ∪ (⊤ : SimpleGraph V).incidenceFinset v :
      Finset (Sym2 V)) : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
    rw [Finset.coe_union]
    exact Set.union_subset (coe_incidenceFinset_top_subset u) (coe_incidenceFinset_top_subset v)
  have hI : (⊤ : SimpleGraph V).incidenceSet u ∪ (⊤ : SimpleGraph V).incidenceSet v =
      ↑((⊤ : SimpleGraph V).incidenceFinset u ∪ (⊤ : SimpleGraph V).incidenceFinset v) := by
    rw [Finset.coe_union, coe_incidenceFinset, coe_incidenceFinset]
  have hA : Sym2.mkEmbedding u '' ↑s ∪ Sym2.mkEmbedding v '' ↑t =
      ↑(s.map (Sym2.mkEmbedding u) ∪ t.map (Sym2.mkEmbedding v)) := by
    rw [Finset.coe_union, Finset.coe_map, Finset.coe_map]
  simp_rw [neighborSet_eq_and_neighborSet_eq_iff_edgeSet_inter_incidenceSet_top _ huv
    (s := s) (t := t) (by simpa only [Finset.mem_coe] using hst), hI, hA]
  rw [binomialRandom_real_setOf_edgeSet_inter_eq p hS
    (Finset.union_subset_union (map_mkEmbedding_subset_incidenceFinset_top hu)
      (map_mkEmbedding_subset_incidenceFinset_top hv)),
    card_incidenceFinset_top_union huv]

/-! ### Isolated vertices -/

/-- Two distinct vertices of `G(V, p)` on `n` vertices are both isolated with probability
`(1 - p) ^ (2 n - 3)`. -/
private theorem binomialRandom_real_setOf_isIsolated_inter {v w : V} (hvw : v ≠ w) :
    G(V, p).real ({G | G.IsIsolated v} ∩ {G | G.IsIsolated w}) =
      (1 - p : ℝ) ^ (2 * Fintype.card V - 3) := by
  classical
  have hn : 1 < Fintype.card V := Fintype.one_lt_card_iff.2 ⟨v, w, hvw⟩
  have h := binomialRandom_real_setOf_neighborSet_eq_and_neighborSet_eq p hvw
    (Finset.notMem_empty v) (Finset.notMem_empty w) (Finset.notMem_empty v)
    (Finset.notMem_empty w)
  simp only [Finset.coe_empty, neighborSet_eq_empty, Finset.card_empty, add_zero, pow_zero,
    one_mul, Nat.sub_zero] at h
  rw [← Set.ofPred_and, h]
  congr 1
  omega

/-- **The mean number of isolated vertices.** The number of isolated vertices of `G(V, p)` on `n`
vertices has mean `μ = n (1 - p) ^ (n - 1)`. -/
theorem integral_sum_indicator_isIsolated :
    ∫ G, ∑ v, {H : SimpleGraph V | H.IsIsolated v}.indicator (1 : SimpleGraph V → ℝ) G
        ∂G(V, p) =
      Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1) := by
  rw [integral_finsetSum_indicator_one _ _ fun _ _ ↦ .of_discrete]
  simp_rw [binomialRandom_real_setOf_isIsolated, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The variance of the number of isolated vertices.** For the number `X` of isolated vertices of
`G(V, p)` on `n` vertices, with mean `μ = n (1 - p) ^ (n - 1)`,
`Var X = μ (1 - (1 - p) ^ (n - 1)) + n (n - 1) p (1 - p) ^ (2 n - 3)`. -/
theorem variance_sum_indicator_isIsolated :
    Var[fun G ↦ ∑ v, {H : SimpleGraph V | H.IsIsolated v}.indicator (1 : SimpleGraph V → ℝ) G;
        G(V, p)] =
      Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1) *
          (1 - (1 - p : ℝ) ^ (Fintype.card V - 1)) +
        Fintype.card V * ((Fintype.card V : ℝ) - 1) * p *
          (1 - p : ℝ) ^ (2 * Fintype.card V - 3) := by
  rw [variance_fun_sum fun _ ↦ .of_discrete]
  simp_rw [TauCeti.covariance_indicator_one MeasurableSet.of_discrete.nullMeasurableSet
    MeasurableSet.of_discrete.nullMeasurableSet]
  rw [Finset.sum_sum_eq_of_forall_ne
      (fun v _ ↦ by rw [Set.inter_self, binomialRandom_real_setOf_isIsolated])
      fun v _ w _ hvw ↦ by
        rw [binomialRandom_real_setOf_isIsolated_inter p hvw,
          binomialRandom_real_setOf_isIsolated, binomialRandom_real_setOf_isIsolated],
    Finset.card_univ]
  -- for `n ≥ 2` the square of `(1 - p) ^ (n - 1)` is `(1 - p) ^ (2 n - 3) (1 - p)`
  have key : ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) *
      ((1 - p : ℝ) ^ (Fintype.card V - 1) * (1 - p : ℝ) ^ (Fintype.card V - 1) -
        (1 - p : ℝ) ^ (2 * Fintype.card V - 3) * (1 - p : ℝ)) = 0 := by
    generalize Fintype.card V = n
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [← pow_add, ← pow_succ, show n + 2 - 1 + (n + 2 - 1) = 2 * (n + 2) - 3 + 1 by omega,
        sub_self, mul_zero]
  linear_combination -key

/-- **The variance of the isolated-vertex count**, factored: on `n ≥ 2` vertices, with mean
`μ = n (1 - p) ^ (n - 1)`, the number of isolated vertices of `G(V, p)` has variance
`μ (1 + (n p - 1) (1 - p) ^ (n - 2))`. -/
theorem variance_isolatedCount [Nontrivial V] :
    Var[fun G ↦ (G.isolatedCount : ℝ); G(V, p)] =
      Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1) *
        (1 + (Fintype.card V * p - 1) * (1 - p : ℝ) ^ (Fintype.card V - 2)) := by
  simp_rw [isolatedCount_eq_sum_indicator]
  rw [variance_sum_indicator_isIsolated]
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (Fintype.one_lt_card (α := V))
  rw [hn, show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega,
    show 2 * (n + 2) - 3 = n + 1 + n by omega]
  push_cast
  ring

/-- The number of isolated vertices of `G(V, p)` has positive variance when there are at least two
vertices and `0 < p < 1`. -/
theorem variance_isolatedCount_pos [Nontrivial V] (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    0 < Var[fun G ↦ (G.isolatedCount : ℝ); G(V, p)] := by
  simp_rw [isolatedCount_eq_sum_indicator]
  rw [variance_sum_indicator_isIsolated]
  have hn : (1 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.one_lt_card (α := V)
  have hr : (1 - p : ℝ) ^ (Fintype.card V - 1) < 1 :=
    pow_lt_one₀ (sub_nonneg.2 hp₁.le) (sub_lt_self 1 hp₀)
      (Nat.sub_ne_zero_of_lt Fintype.one_lt_card)
  have := sub_pos.2 hp₁
  have := sub_pos.2 hn
  have := sub_pos.2 hr
  positivity

/-- **The variance of the number of isolated vertices of a sparse random graph.** If `n → ∞` and
`n p → 0`, the number of isolated vertices of `G(V, p)` on `n` vertices has variance asymptotic to
`2 n² p`, and so to four times the mean number `n (n - 1) p / 2` of edges. -/
theorem isEquivalent_variance_isolatedCount {ι : Type*} {l : Filter ι} {V : ι → Type*}
    [∀ i, Fintype (V i)] {p : ι → I} (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i) l (𝓝 0)) :
    (fun i ↦ Var[fun G ↦ (G.isolatedCount : ℝ); G(V i, p i)]) ~[l]
      fun i ↦ 2 * ((Fintype.card (V i) : ℝ) ^ 2 * p i) := by
  have hpow := TauCeti.isEquivalent_one_sub_one_sub_pow_sub hV h
  have hone (k : ℕ) :
      Tendsto (fun i ↦ (1 - p i : ℝ) ^ (Fintype.card (V i) - k)) l (𝓝 1) := by
    simpa using ((hpow k).symm.tendsto_nhds h).const_sub 1
  -- `1 + (n p - 1) (1 - p) ^ (n - 2) = (1 + φ) n p` with `φ → 1`
  obtain ⟨φ, hφ, hφeq⟩ := (hpow 2).exists_eq_mul
  have hlim : Tendsto (fun i ↦ (1 - p i : ℝ) ^ (Fintype.card (V i) - 1) *
      ((φ i + (1 - p i : ℝ) ^ (Fintype.card (V i) - 2)) / 2)) l (𝓝 1) := by
    simpa using (hone 1).mul ((hφ.add (hone 2)).div_const 2)
  refine isEquivalent_iff_exists_eq_mul.2 ⟨_, hlim, ?_⟩
  filter_upwards [hφeq, hV.eventually_ge_atTop 2] with i hi hcard
  have : Nontrivial (V i) := Fintype.one_lt_card_iff_nontrivial.1 hcard
  simp only [Pi.mul_apply] at hi ⊢
  rw [variance_isolatedCount]
  linear_combination (Fintype.card (V i) * (1 - p i : ℝ) ^ (Fintype.card (V i) - 1)) * hi

/-- A lower bound on the variance of the number of isolated vertices of `G(V, p)` on `n ≥ 2`
vertices: `n² p (1 - p) ^ (2 n - 3) ≤ Var X`. -/
theorem card_sq_mul_le_variance_isolatedCount [Nontrivial V] :
    (Fintype.card V : ℝ) ^ 2 * p * (1 - p : ℝ) ^ (2 * Fintype.card V - 3) ≤
      Var[fun G ↦ (G.isolatedCount : ℝ); G(V, p)] := by
  rw [variance_isolatedCount]
  have hr₀ : 0 ≤ 1 - (p : ℝ) := one_sub_nonneg p
  have hr : 0 ≤ 1 - (1 - p : ℝ) ^ (Fintype.card V - 2) :=
    sub_nonneg.2 (pow_le_one₀ hr₀ (sub_le_self 1 (unitInterval.nonneg p)))
  have hexp : 2 * Fintype.card V - 3 = Fintype.card V - 1 + (Fintype.card V - 2) := by
    have := Fintype.one_lt_card (α := V)
    omega
  rw [hexp, pow_add]
  have h : 0 ≤ (Fintype.card V : ℝ) * (1 - p : ℝ) ^ (Fintype.card V - 1) *
      (1 - (1 - p : ℝ) ^ (Fintype.card V - 2)) := by positivity
  linear_combination h

/-- On at most one vertex there is only one graph, so the number of isolated vertices has variance
zero. -/
@[simp]
theorem variance_isolatedCount_of_subsingleton [Subsingleton V] :
    Var[fun G ↦ (G.isolatedCount : ℝ); G(V, p)] = 0 := by
  rw [eq_const_of_subsingleton (fun G : SimpleGraph V ↦ (G.isolatedCount : ℝ)) ⊥,
    ← Function.const_def, variance_eq_integral aemeasurable_const]
  simp

/-- The variance of the number of isolated vertices of `G(V, p)` is at most twice the mean
`n (1 - p) ^ (n - 1)`, and at most twice `n ^ 2 p`. -/
theorem variance_isolatedCount_le :
    Var[fun G ↦ (G.isolatedCount : ℝ); G(V, p)] ≤
      2 * min (Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) (Fintype.card V ^ 2 * p) := by
  have hp₀ : (0 : ℝ) ≤ p := unitInterval.nonneg p
  have hr₀ : (0 : ℝ) ≤ 1 - p := one_sub_nonneg p
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [variance_isolatedCount_of_subsingleton]
    positivity
  rw [variance_isolatedCount]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Fintype.one_lt_card (α := V))
  rw [hm, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  push_cast
  have hρ₀ : (0 : ℝ) ≤ (1 - p) ^ m := pow_nonneg hr₀ m
  have hρ₁ : (1 - p : ℝ) ^ m ≤ 1 := pow_le_one₀ hr₀ (sub_le_self 1 hp₀)
  have hμ₁ : (1 - p : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ hr₀ (sub_le_self 1 hp₀)
  have hone : ((m : ℝ) + 1) * p * (1 - p) ^ m ≤ 1 := by
    simpa using TauCeti.natCast_mul_mul_one_sub_pow_le_one (unitInterval.le_one p) (m + 1)
  have hbern : 1 - (m : ℝ) * p ≤ (1 - p) ^ m := by
    have h := one_add_mul_le_pow (a := -(p : ℝ)) (by linarith [unitInterval.le_one p]) m
    rw [← sub_eq_add_neg] at h
    linarith
  rw [mul_min_of_nonneg _ _ zero_le_two]
  refine le_min ?_ ?_
  · rw [mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (unitInterval.le_one p) hρ₀]
  · calc ((m : ℝ) + 2) * (1 - p) ^ (m + 1) * (1 + ((m + 2) * p - 1) * (1 - p) ^ m)
        ≤ ((m : ℝ) + 2) * 1 * (2 * ((m + 2) * p)) := by
          have h2 : 1 + (((m : ℝ) + 2) * p - 1) * (1 - p) ^ m ≤ 2 * ((m + 2) * p) := by
            nlinarith [mul_le_of_le_one_right (by positivity : 0 ≤ ((m : ℝ) + 2) * p) hρ₁]
          have h0 : 0 ≤ 1 + (((m : ℝ) + 2) * p - 1) * (1 - p) ^ m := by
            nlinarith [mul_nonneg (by positivity : 0 ≤ ((m : ℝ) + 2) * p) hρ₀]
          gcongr
      _ = 2 * (((m : ℝ) + 2) ^ 2 * p) := by ring

/-- The variance of the number of isolated vertices of `G(V, p)` on `n ≥ 2` vertices is, up to the
factor `exp (-1)`, at least the smaller of the mean `n (1 - p) ^ (n - 1)` and `n ^ 2 p`. Together
with `SimpleGraph.variance_isolatedCount_le` this gives its order of magnitude for every `p`. -/
theorem exp_neg_one_mul_min_le_variance_isolatedCount [Nontrivial V] :
    Real.exp (-1) *
        min (Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) (Fintype.card V ^ 2 * p) ≤
      Var[fun G ↦ (G.isolatedCount : ℝ); G(V, p)] := by
  have hp₀ : (0 : ℝ) ≤ p := unitInterval.nonneg p
  have hr₀ : (0 : ℝ) ≤ 1 - p := one_sub_nonneg p
  have hn : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.one_lt_card (α := V)
  have hρ₀ : (0 : ℝ) ≤ (1 - p) ^ (Fintype.card V - 2) := pow_nonneg hr₀ _
  have hρ₁ : (1 - p : ℝ) ^ (Fintype.card V - 2) ≤ 1 := pow_le_one₀ hr₀ (sub_le_self 1 hp₀)
  have hμ₀ : (0 : ℝ) ≤ Fintype.card V * (1 - p) ^ (Fintype.card V - 1) := by positivity
  rw [variance_isolatedCount]
  rcases le_total 1 ((Fintype.card V : ℝ) * p) with h | h
  · -- for `n p ≥ 1` the variance is at least the mean
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_nonneg _)).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hμ₀
    exact (Real.exp_le_one_iff.2 (by norm_num)).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 h) hρ₀))
  · -- for `n p ≤ 1` it is at least `n p` times the mean, and `(1 - p) ^ (n - 1) ≥ exp (-1)`
    have hp₁ : (p : ℝ) < 1 := by nlinarith
    have hexp : Real.exp (-1) ≤ (1 - p : ℝ) ^ (Fintype.card V - 1) := by
      refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_))
        (Real.exp_neg_mul_div_one_sub_le_one_sub_pow hp₁ _)
      rw [Nat.cast_sub (by exact_mod_cast hn.trans' one_le_two), Nat.cast_one, ← mul_div_assoc,
        div_le_one (sub_pos.2 hp₁)]
      linarith
    calc _ ≤ Real.exp (-1) * (Fintype.card V ^ 2 * p) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_nonneg _)
      _ ≤ (1 - p : ℝ) ^ (Fintype.card V - 1) * (Fintype.card V ^ 2 * p) := by gcongr
      _ = Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1) * (Fintype.card V * p) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hμ₀
        nlinarith

/-- **When the isolated-vertex count has large variance.** Along any filter, the variance of the
number of isolated vertices of `G(V, p)` on `n` vertices tends to infinity exactly when both
`n ^ 2 p` and the mean `n (1 - p) ^ (n - 1)` do. -/
theorem tendsto_variance_isolatedCount_atTop_iff {ι : Type*} {l : Filter ι} {V : ι → Type*}
    [∀ i, Fintype (V i)] {p : ι → I} :
    Tendsto (fun i ↦ Var[fun G ↦ (G.isolatedCount : ℝ); G(V i, p i)]) l atTop ↔
      Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) ^ 2 * p i) l atTop ∧
        Tendsto (fun i ↦ Fintype.card (V i) * (1 - p i : ℝ) ^ (Fintype.card (V i) - 1))
          l atTop := by
  constructor
  · intro h
    have h' := (tendsto_atTop_mono (fun i ↦ variance_isolatedCount_le (V := V i) (p i)) h)
      |>.const_mul_atTop (r := 1 / 2) (by norm_num)
    simp_rw [← mul_assoc, one_div, inv_mul_cancel₀ (two_ne_zero (α := ℝ)), one_mul] at h'
    exact ⟨tendsto_atTop_mono (fun _ ↦ min_le_right _ _) h',
      tendsto_atTop_mono (fun _ ↦ min_le_left _ _) h'⟩
  · rintro ⟨h₁, h₂⟩
    refine tendsto_atTop_mono' l ?_
      ((tendsto_inf_atTop l h₂ h₁).const_mul_atTop (Real.exp_pos (-1)))
    filter_upwards [h₁.eventually_gt_atTop 1] with i hi
    -- `n ^ 2 p > 1` forces `n ≥ 2`
    have : Nontrivial (V i) := by
      rw [← Fintype.one_lt_card_iff_nontrivial]
      by_contra! hc
      have hc' : (Fintype.card (V i) : ℝ) ≤ 1 := by exact_mod_cast hc
      exact hi.not_ge ((mul_le_of_le_one_left (unitInterval.nonneg (p i))
        (pow_le_one₀ (Nat.cast_nonneg _) hc')).trans (unitInterval.le_one (p i)))
    exact exp_neg_one_mul_min_le_variance_isolatedCount (p i)

/-- **The variance of the isolated-vertex count at `p` of order `n ^ (-α)`.** If `n ^ α p` tends to
a positive constant for some `α ≥ 1`, then the variance of the number of isolated vertices of
`G(n, p)` is of order `n ^ (2 - α)`. In particular it tends to infinity when `α < 2`. -/
theorem isTheta_variance_isolatedCount {α c : ℝ} (hα : 1 ≤ α) (hc : 0 < c) {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α * p n) atTop (𝓝 c)) :
    (fun n : ℕ ↦ Var[fun G ↦ (G.isolatedCount : ℝ); G(Fin n, p n)]) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (2 - α) := by
  have hsplit {n : ℕ} (hn : 0 < n) :
      (n : ℝ) ^ 2 * p n = (n : ℝ) ^ (2 - α) * ((n : ℝ) ^ α * p n) := by
    rw [← mul_assoc, ← Real.rpow_add (by exact_mod_cast hn), sub_add_cancel, Real.rpow_two]
  have hub : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ α * p n < 2 * c := hp.eventually_lt_const (by linarith)
  constructor
  · refine .of_bound (4 * c) ?_
    filter_upwards [hub, eventually_gt_atTop 0] with n hn hn₀
    rw [Real.norm_of_nonneg (variance_nonneg _ _), Real.norm_of_nonneg (by positivity)]
    have h := (variance_isolatedCount_le (V := Fin n) (p n)).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two)
    rw [Fintype.card_fin, hsplit hn₀] at h
    nlinarith [mul_le_mul_of_nonneg_left hn.le (by positivity : 0 ≤ (n : ℝ) ^ (2 - α))]
  · set a : ℝ := min (Real.exp (-(4 * c))) (c / 2)
    have _ : 0 < a := lt_min (Real.exp_pos _) (by linarith)
    refine .of_bound (Real.exp (-1) * a)⁻¹ ?_
    filter_upwards [hub, hp.eventually_const_lt (show c / 2 < c by linarith),
      eventually_ge_atTop 2, eventually_ge_atTop ⌈4 * c⌉₊] with n hn hn' hn₂ hnc
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn₂
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast one_le_two.trans hn₂
    have _ : (0 : ℝ) < n := one_pos.trans_le hn₁
    have hp₀ : (0 : ℝ) ≤ p n := unitInterval.nonneg (p n)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (variance_nonneg _ _),
      ← div_eq_inv_mul, le_div_iff₀' (by positivity), mul_assoc]
    refine le_trans ?_ (exp_neg_one_mul_min_le_variance_isolatedCount (V := Fin n) (p n))
    rw [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (Real.exp_nonneg _)
    · -- `n p ≤ 2 c`, so `(1 - p) ^ (n - 1)` stays away from `0`
      have hnp : (n : ℝ) * p n ≤ 2 * c :=
        (mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hn₁ hα) hp₀).trans hn.le
      have hp₂ : (p n : ℝ) ≤ 1 / 2 := by
        have : 4 * c ≤ n := Nat.ceil_le.1 hnc
        nlinarith
      have hexp : Real.exp (-(4 * c)) ≤ (1 - p n : ℝ) ^ (n - 1) := by
        refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_))
          (Real.exp_neg_mul_div_one_sub_le_one_sub_pow (by linarith) _)
        rw [← mul_div_assoc, div_le_iff₀ (by linarith), Nat.cast_sub (one_le_two.trans hn₂),
          Nat.cast_one]
        nlinarith
      have hpow : (n : ℝ) ^ (2 - α) ≤ n := by
        simpa using Real.rpow_le_rpow_of_exponent_le hn₁ (show 2 - α ≤ 1 by linarith)
      rw [mul_comm (n : ℝ)]
      exact mul_le_mul ((min_le_left _ _).trans hexp) hpow (by positivity)
        ((Real.exp_nonneg _).trans hexp)
    · rw [hsplit (by omega), mul_comm a]
      exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hn'.le) (by positivity)

/-! ### Vertices of degree one -/

omit [Fintype V] in
/-- No vertex is its own only neighbour. -/
private theorem setOf_neighborSet_eq_singleton_self (v : V) :
    {G : SimpleGraph V | G.neighborSet v = {v}} = ∅ :=
  Set.eq_empty_of_forall_notMem fun G h ↦ G.notMem_neighborSet_self (h.symm ▸ Set.mem_singleton v)

omit [Fintype V] in
/-- A vertex has at most one only neighbour. -/
private theorem setOf_neighborSet_eq_singleton_inter_of_ne {w v v' : V} (hvv' : v ≠ v') :
    {G : SimpleGraph V | G.neighborSet w = {v}} ∩ {G | G.neighborSet w = {v'}} = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨h, h'⟩ ↦ hvv' (Set.singleton_eq_singleton_iff.1 (h ▸ h'))

omit [Fintype V] in
/-- If the only neighbour of `w` is `w'`, then the only neighbour of `w'`, if it has one, is
`w`. -/
private theorem setOf_neighborSet_eq_singleton_inter_eq_empty {w w' v' : V} (hv' : v' ≠ w) :
    {G : SimpleGraph V | G.neighborSet w = {w'}} ∩ {G | G.neighborSet w' = {v'}} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun G ⟨h, h'⟩ ↦ hv' ?_
  rw [Set.mem_ofPred_eq] at h h'
  have hadj : G.Adj w' w := by
    rw [adj_comm, ← mem_neighborSet, h]
    exact Set.mem_singleton w'
  rw [← mem_neighborSet, h', Set.mem_singleton_iff] at hadj
  exact hadj.symm

/-- Two distinct vertices `w, w'` have single neighbours `v, v'` outside `{w, w'}` with probability
`p ^ 2 (1 - p) ^ (2 n - 5)`. -/
private theorem measureReal_setOf_neighborSet_eq_singleton_inter {w w' v v' : V} (hww' : w ≠ w')
    (hvw : v ≠ w) (hvw' : v ≠ w') (hv'w : v' ≠ w) (hv'w' : v' ≠ w') :
    G(V, p).real ({G | G.neighborSet w = {v}} ∩ {G | G.neighborSet w' = {v'}}) =
      p ^ 2 * (1 - p : ℝ) ^ (2 * Fintype.card V - 5) := by
  classical
  have hn : 2 < Fintype.card V := Fintype.two_lt_card_iff.2 ⟨w, w', v, hww', hvw.symm, hvw'.symm⟩
  have h := binomialRandom_real_setOf_neighborSet_eq_and_neighborSet_eq p hww'
    (Finset.notMem_singleton.2 hvw.symm) (Finset.notMem_singleton.2 hvw'.symm)
    (Finset.notMem_singleton.2 hv'w.symm) (Finset.notMem_singleton.2 hv'w'.symm)
  simp only [Finset.coe_singleton, Finset.card_singleton] at h
  rw [← Set.ofPred_and, h]
  congr 2
  omega

/-- Two distinct vertices are each other's only neighbour with probability
`p (1 - p) ^ (2 n - 4)`. -/
private theorem measureReal_setOf_neighborSet_eq_singleton_inter_swap {w w' : V} (hww' : w ≠ w') :
    G(V, p).real ({G | G.neighborSet w = {w'}} ∩ {G | G.neighborSet w' = {w}}) =
      p * (1 - p : ℝ) ^ (2 * Fintype.card V - 4) := by
  classical
  have h := binomialRandom_real_setOf_neighborSet_eq_insert_and_neighborSet_eq_insert p hww'
    (Finset.notMem_empty w) (Finset.notMem_empty w') (Finset.notMem_empty w)
    (Finset.notMem_empty w')
  simp only [Finset.insert_empty, Finset.coe_singleton, Finset.card_empty, zero_add, pow_one,
    Nat.sub_zero] at h
  rw [← Set.ofPred_and, h]
  congr 2
  omega

/-- A vertex `w` has degree one with probability `(n - 1) p (1 - p) ^ (n - 2)`, as a sum over its
possible neighbours. -/
private theorem sum_measureReal_setOf_neighborSet_eq_singleton (w : V) :
    ∑ v, G(V, p).real {G | G.neighborSet w = {v}} =
      ((Fintype.card V : ℝ) - 1) * (p * (1 - p : ℝ) ^ (Fintype.card V - 2)) := by
  rw [Finset.sum_eq_add_mul_of_forall_ne (Finset.mem_univ w) fun _ _ hv ↦
      binomialRandom_real_setOf_neighborSet_eq_singleton (p := p) hv.symm,
    setOf_neighborSet_eq_singleton_self, measureReal_empty, zero_add, Finset.card_univ]

/-- The probability that two distinct vertices `w, w'` both have degree one, as a double sum over
their possible neighbours: `p (1 - p) ^ (2 n - 4)` if they are joined, and
`(n - 2) ^ 2 p ^ 2 (1 - p) ^ (2 n - 5)` if not. -/
private theorem sum_sum_measureReal_setOf_neighborSet_eq_singleton_inter {w w' : V}
    (hww' : w ≠ w') :
    ∑ v, ∑ v', G(V, p).real ({G | G.neighborSet w = {v}} ∩ {G | G.neighborSet w' = {v'}}) =
      p * (1 - p : ℝ) ^ (2 * Fintype.card V - 4) +
        ((Fintype.card V : ℝ) - 2) *
          (((Fintype.card V : ℝ) - 2) * (p ^ 2 * (1 - p : ℝ) ^ (2 * Fintype.card V - 5))) := by
  -- the neighbour `v` of `w` is `w'` (then `w` is the neighbour of `w'`) or lies outside `{w, w'}`
  -- (then so does the neighbour `v'` of `w'`)
  have hF : ∀ v ∈ Finset.univ, v ≠ w → v ≠ w' →
      ∑ v', G(V, p).real ({G | G.neighborSet w = {v}} ∩ {G | G.neighborSet w' = {v'}}) =
        ((Fintype.card V : ℝ) - 2) * (p ^ 2 * (1 - p : ℝ) ^ (2 * Fintype.card V - 5)) := by
    intro v _ hvw hvw'
    have h₀ : G(V, p).real ({G | G.neighborSet w = {v}} ∩ {G | G.neighborSet w' = {w}}) = 0 := by
      rw [Set.inter_comm, setOf_neighborSet_eq_singleton_inter_eq_empty hvw', measureReal_empty]
    rw [Finset.sum_eq_add_add_mul_of_forall_ne (Finset.mem_univ w) (Finset.mem_univ w') hww'
        fun v' _ hv'w hv'w' ↦ measureReal_setOf_neighborSet_eq_singleton_inter p hww' hvw hvw'
          hv'w hv'w',
      h₀, setOf_neighborSet_eq_singleton_self, Set.inter_empty, measureReal_empty, zero_add,
      zero_add, Finset.card_univ]
  rw [Finset.sum_eq_add_add_mul_of_forall_ne (Finset.mem_univ w) (Finset.mem_univ w') hww' hF,
    setOf_neighborSet_eq_singleton_self]
  simp only [Set.empty_inter, measureReal_empty, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single w (fun v' _ hv' ↦ by
      rw [setOf_neighborSet_eq_singleton_inter_eq_empty hv', measureReal_empty]) (by simp),
    measureReal_setOf_neighborSet_eq_singleton_inter_swap p hww', Finset.card_univ]

/-- **The mean number of neighbours of degree one.** The number of neighbours of degree one of a
vertex `v` of `G(V, p)` on `n` vertices has mean `e₁ = (n - 1) p (1 - p) ^ (n - 2)`. -/
theorem integral_sum_indicator_neighborSet_eq_singleton (v : V) :
    ∫ G, ∑ w, {H : SimpleGraph V | H.neighborSet w = {v}}.indicator (1 : SimpleGraph V → ℝ) G
        ∂G(V, p) =
      ((Fintype.card V : ℝ) - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2) := by
  rw [integral_finsetSum_indicator_one _ _ fun _ _ ↦ .of_discrete,
    Finset.sum_eq_add_mul_of_forall_ne (Finset.mem_univ v) fun w _ hw ↦
      binomialRandom_real_setOf_neighborSet_eq_singleton (p := p) hw,
    setOf_neighborSet_eq_singleton_self, measureReal_empty, zero_add, Finset.card_univ, mul_assoc]

/-- **The second moment of the number of neighbours of degree one.** The number of neighbours of
degree one of a vertex of `G(V, p)` on `n` vertices has second moment
`e₂ = e₁ + (n - 1) (n - 2) p ^ 2 (1 - p) ^ (2 n - 5)`, where `e₁ = (n - 1) p (1 - p) ^ (n - 2)` is
its mean. -/
theorem integral_sq_sum_indicator_neighborSet_eq_singleton (v : V) :
    ∫ G, (∑ w, {H : SimpleGraph V | H.neighborSet w = {v}}.indicator (1 : SimpleGraph V → ℝ) G)
        ^ 2 ∂G(V, p) =
      ((Fintype.card V : ℝ) - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2) +
        ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) * p ^ 2 *
          (1 - p : ℝ) ^ (2 * Fintype.card V - 5) := by
  simp_rw [sq]
  rw [integral_finsetSum_indicator_one_mul_finsetSum_indicator_one _ _ _
    (fun _ _ ↦ .of_discrete) fun _ _ ↦ .of_discrete]
  -- the two vertices whose only neighbour is `v` coincide or are distinct, and differ from `v`
  have hw : ∀ w ∈ Finset.univ, w ≠ v →
      ∑ w', G(V, p).real ({G : SimpleGraph V | G.neighborSet w = {v}} ∩
          {G | G.neighborSet w' = {v}}) =
        p * (1 - p : ℝ) ^ (Fintype.card V - 2) +
          ((Fintype.card V : ℝ) - 2) * (p ^ 2 * (1 - p : ℝ) ^ (2 * Fintype.card V - 5)) := by
    intro w _ hwv
    rw [Finset.sum_eq_add_add_mul_of_forall_ne (Finset.mem_univ w) (Finset.mem_univ v) hwv
        fun w' _ hw'w hw'v ↦ measureReal_setOf_neighborSet_eq_singleton_inter p hw'w.symm
          hwv.symm hw'v.symm hwv.symm hw'v.symm,
      Set.inter_self, binomialRandom_real_setOf_neighborSet_eq_singleton (p := p) hwv,
      setOf_neighborSet_eq_singleton_self, Set.inter_empty, measureReal_empty, add_zero,
      Finset.card_univ]
  rw [Finset.sum_eq_add_mul_of_forall_ne (Finset.mem_univ v) hw, Finset.card_univ]
  simp only [setOf_neighborSet_eq_singleton_self, Set.empty_inter, measureReal_empty,
    Finset.sum_const_zero, zero_add]
  ring

/-- **The variance of the number of vertices of degree one.** For the number `Y` of vertices of
degree one of `G(V, p)` on `n` vertices, counted as the sum over the vertices `v` of the number of
vertices whose only neighbour is `v`, and with `e₁ = (n - 1) p (1 - p) ^ (n - 2)`,
`Var Y = n e₁ (1 - e₁) + n (n - 1) (p (1 - p) ^ (2 n - 4) + (n - 2) ^ 2 p ^ 2 (1 - p) ^ (2 n - 5) -
e₁ ^ 2)`. -/
theorem variance_sum_sum_indicator_neighborSet_eq_singleton :
    Var[fun G ↦ ∑ v, ∑ w,
        {H : SimpleGraph V | H.neighborSet w = {v}}.indicator (1 : SimpleGraph V → ℝ) G;
        G(V, p)] =
      Fintype.card V * (((Fintype.card V : ℝ) - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2)) *
          (1 - ((Fintype.card V : ℝ) - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2)) +
        Fintype.card V * ((Fintype.card V : ℝ) - 1) *
          (p * (1 - p : ℝ) ^ (2 * Fintype.card V - 4) +
            ((Fintype.card V : ℝ) - 2) ^ 2 * p ^ 2 * (1 - p : ℝ) ^ (2 * Fintype.card V - 5) -
            (((Fintype.card V : ℝ) - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2)) ^ 2) := by
  -- `Y` is the sum of the indicators of the events `{N(w) = {v}}` over the pairs `(w, v)`
  have hY : (fun G ↦ ∑ v, ∑ w,
        {H : SimpleGraph V | H.neighborSet w = {v}}.indicator (1 : SimpleGraph V → ℝ) G) =
      fun G ↦ ∑ x : V × V,
        {H : SimpleGraph V | H.neighborSet x.1 = {x.2}}.indicator (1 : SimpleGraph V → ℝ) G := by
    funext G
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hdiag : ∀ w ∈ Finset.univ, ∑ v, ∑ v', G(V, p).real
      ({G : SimpleGraph V | G.neighborSet w = {v}} ∩ {G | G.neighborSet w = {v'}}) =
        ((Fintype.card V : ℝ) - 1) * (p * (1 - p : ℝ) ^ (Fintype.card V - 2)) := fun w _ ↦ by
    rw [← sum_measureReal_setOf_neighborSet_eq_singleton p w]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_eq_single v (fun v' _ hv' ↦ by
      rw [setOf_neighborSet_eq_singleton_inter_of_ne hv'.symm, measureReal_empty]) (by simp),
      Set.inter_self]
  rw [hY, variance_eq_sub .of_discrete]
  simp only [Pi.pow_apply, sq]
  rw [integral_finsetSum_indicator_one_mul_finsetSum_indicator_one _ _ _
      (fun _ _ ↦ .of_discrete) fun _ _ ↦ .of_discrete,
    integral_finsetSum_indicator_one _ _ fun _ _ ↦ .of_discrete]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm,
    Finset.sum_sum_eq_of_forall_ne hdiag fun _ _ _ _ ↦
      sum_sum_measureReal_setOf_neighborSet_eq_singleton_inter p]
  simp_rw [sum_measureReal_setOf_neighborSet_eq_singleton, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

end SimpleGraph
