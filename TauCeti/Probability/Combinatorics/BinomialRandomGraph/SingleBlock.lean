/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.SingleBlock
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Components of binomial random graphs and the cut sum

A vertex set `A` is the support of a component of a graph exactly when it induces a connected graph
and no edge leaves it. In `G(V, p)` these two conditions read disjoint sets of pairs, so on a finite
vertex type the probability is `(1 - p) ^ (#A * (|V| - #A))` times the probability that `G(A, p)`
is connected. A connected graph on `k` vertices has at least `k - 1` edges, which bounds the last
factor by `C(C(k, 2), k - 1) * p ^ (k - 1)`.

If two components contain edges, the smaller has between `2` and `|V| / 2` vertices. Summing over
the sets of these sizes bounds the probability that `G(V, p)` has more than one nontrivial component
by `TauCeti.RandomGraph.cutSum |V| p`. Apart from isolated vertices, this sum controls the
disconnectedness of the random graph near the connectivity threshold.

## Main results

* `SimpleGraph.binomialRandom_real_setOf_exists_supp_eq`: the probability that a prescribed set of
  vertices is the support of a component.
* `SimpleGraph.binomialRandom_real_setOf_connected_le`: the union bound for connectivity.
* `SimpleGraph.binomialRandom_real_setOf_not_singleBlock_le`: the cut sum bounds the probability of
  more than one nontrivial component.

## References

* N. Curien, *A random walk among random graphs*, arXiv:2412.19752v1, Lemma 5.3. The bound here
  counts sets of edges instead of enumerating spanning trees.
-/

public section

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped Finset

namespace TauCeti.RandomGraph

/-- The expected number of pairs of a vertex set of size `k` with `2 ≤ k ≤ n / 2` and a set of
`k - 1` edges inside it, such that no edge leaves the vertex set, in the binomial random graph on
`n` vertices with parameter `p`. -/
noncomputable def cutSum (n : ℕ) (p : I) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n / 2), (n.choose k : ℝ) * ((k.choose 2).choose (k - 1) : ℝ) *
    (p : ℝ) ^ (k - 1) * (1 - p : ℝ) ^ (k * (n - k))

/-- The cut sum as a finite sum over the sizes of the vertex sets. -/
theorem cutSum_def (n : ℕ) (p : I) :
    cutSum n p = ∑ k ∈ Finset.Icc 2 (n / 2), (n.choose k : ℝ) * ((k.choose 2).choose (k - 1) : ℝ) *
      (p : ℝ) ^ (k - 1) * (1 - p : ℝ) ^ (k * (n - k)) := (rfl)

/-- The cut sum is nonnegative. -/
theorem cutSum_nonneg (n : ℕ) (p : I) : 0 ≤ cutSum n p := by
  rw [cutSum_def]
  have hp₀ := nonneg p
  have hp₁ := one_sub_nonneg p
  exact Finset.sum_nonneg fun k _ ↦ by positivity

end TauCeti.RandomGraph

namespace SimpleGraph

variable {V : Type*} [Finite V] (p : I)

/-- **Component probability.** A set `A` of vertices is the support of a component of `G(V, p)`
with probability `(1 - p) ^ (#A * (|V| - #A))` times the probability that `G(A, p)` is connected.
Both sides vanish for the empty set. -/
theorem binomialRandom_real_setOf_exists_supp_eq (A : Finset V) :
    G(V, p).real {G | ∃ C : G.ConnectedComponent, C.supp = (A : Set V)} =
      (1 - p : ℝ) ^ (#A * (Nat.card V - #A)) * G(A, p).real {G | G.Connected} := by
  classical
  have := Fintype.ofFinite V
  have h := binomialRandom_real_setOf_induce_mem_and_forall_not_adj p
    (disjoint_compl_right (a := A))
    (Set.toFinite {G : SimpleGraph (A : Set V) | G.Connected}).measurableSet
  rw [Finset.card_compl, ← Nat.card_eq_fintype_card, mul_comm] at h
  -- `A` is the support of a component when it induces a connected graph and no edge leaves it.
  have hA (G : SimpleGraph V) : (∃ C : G.ConnectedComponent, C.supp = (A : Set V)) ↔
      (G.induce (A : Set V)).Connected ∧ ∀ x ∈ A, ∀ y ∈ Aᶜ, ¬ G.Adj x y := by
    refine ⟨?_, fun ⟨hconn, hcut⟩ ↦ ?_⟩
    · rintro ⟨C, hC⟩
      refine ⟨hC ▸ C.connected_toSimpleGraph, fun x hx y hy hxy ↦ Finset.mem_compl.1 hy ?_⟩
      rw [← Finset.mem_coe, ← hC] at hx ⊢
      exact C.mem_supp_of_adj_mem_supp hx hxy
    · obtain ⟨⟨a, ha⟩⟩ := hconn.nonempty
      refine ⟨G.connectedComponentMk a, Set.ext fun v ↦ ?_⟩
      rw [ConnectedComponent.mem_supp_connectedComponentMk_iff]
      refine ⟨fun hav ↦ hav.imp_of_adj (fun x y hxy hx ↦ ?_) ha, fun hv ↦ ?_⟩
      · exact by_contra fun hy ↦ hcut x hx y (Finset.mem_compl.2 hy) hxy
      · exact (hconn.preconnected ⟨a, ha⟩ ⟨v, hv⟩).map (Embedding.induce (A : Set V)).toHom
  simp only [hA]
  simpa using h

/-- **Union bound for connectivity.** A connected graph has at least `|V| - 1` edges, so `G(V, p)`
is connected with probability at most `C(C(|V|, 2), |V| - 1) * p ^ (|V| - 1)`. -/
theorem binomialRandom_real_setOf_connected_le :
    G(V, p).real {G | G.Connected} ≤
      (((Nat.card V).choose 2).choose (Nat.card V - 1) : ℝ) * (p : ℝ) ^ (Nat.card V - 1) := by
  refine (measureReal_mono (fun _ hG ↦ ?_)).trans
    (binomialRandom_real_setOf_le_ncard_edgeSet_le p (Nat.card V - 1))
  exact Nat.sub_le_of_le_add (Connected.card_vert_le_card_edgeSet_add_one hG)

/-- **The cut bound.** The probability that `G(V, p)` has more than one component containing an edge
is at most the cut sum. -/
theorem binomialRandom_real_setOf_not_singleBlock_le :
    G(V, p).real {G | ¬ G.SingleBlock} ≤ TauCeti.RandomGraph.cutSum (Nat.card V) p := by
  classical
  have := Fintype.ofFinite V
  have hp := one_sub_nonneg p
  have hcover : {G : SimpleGraph V | ¬ G.SingleBlock} ⊆
      ⋃ k ∈ Finset.Icc 2 (Nat.card V / 2), ⋃ A ∈ (Finset.univ : Finset V).powersetCard k,
        {G | ∃ C : G.ConnectedComponent, C.supp = (A : Set V)} := by
    intro G hG
    obtain ⟨C, hC₂, hC⟩ := exists_two_le_ncard_supp_of_not_singleBlock hG
    refine Set.mem_iUnion₂.2 ⟨_, Finset.mem_Icc.2 ⟨hC₂, hC⟩, Set.mem_iUnion₂.2
      ⟨C.supp.toFinset, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩, C, by simp⟩⟩
    rw [Set.ncard_eq_toFinset_card']
  refine (measureReal_mono hcover (measure_ne_top _ _)).trans <|
    (measureReal_biUnion_finset_le _ _).trans ?_
  rw [TauCeti.RandomGraph.cutSum_def]
  refine Finset.sum_le_sum fun k _ ↦ (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _A ∈ (Finset.univ : Finset V).powersetCard k, ((k.choose 2).choose (k - 1) : ℝ) *
        (p : ℝ) ^ (k - 1) * (1 - p : ℝ) ^ (k * (Nat.card V - k)) := by
      refine Finset.sum_le_sum fun A hA ↦ ?_
      rw [binomialRandom_real_setOf_exists_supp_eq, mul_comm, (Finset.mem_powersetCard.1 hA).2]
      gcongr
      simpa [(Finset.mem_powersetCard.1 hA).2] using
        binomialRandom_real_setOf_connected_le (V := A) p
    _ = _ := by simp [Finset.card_powersetCard, mul_assoc]

end SimpleGraph
