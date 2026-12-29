/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.AtMostOneNontrivialComponent
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Components of binomial random graphs and the cut sum

A vertex set `A` is the support of a component of a graph exactly when it induces a connected graph
and no edge leaves it. In `G(V, p)` these two conditions read disjoint sets of pairs, so on a finite
vertex type the probability is `(1 - p) ^ (#A * (|V| - #A))` times the probability that `G(A, p)`
is connected. A connected graph on `k` vertices has at least `k - 1` edges, which bounds the last
factor by `C(C(k, 2), k - 1) * p ^ (k - 1)`. For two disjoint sets `A` and `B`, only the pairs
joining `A` to `B` are read by both events, so the joint probability is the product of the two
probabilities divided by `(1 - p) ^ (#A * #B)`, for `p < 1`.

If two components contain edges, the smaller has between `2` and `|V| / 2` vertices. Summing over
the sets of these sizes bounds the probability that `G(V, p)` has more than one nontrivial component
by `TauCeti.RandomGraph.cutSum |V| p`. Apart from isolated vertices, this sum controls the
disconnectedness of the random graph near the connectivity threshold.

## Main results

* `SimpleGraph.binomialRandom_real_setOf_exists_supp_eq`: the probability that a prescribed set of
  vertices is the support of a component.
* `SimpleGraph.binomialRandom_real_setOf_exists_supp_eq_and_mul`: the joint probability that two
  disjoint sets of vertices are supports of components, compared with the product.
* `SimpleGraph.binomialRandom_real_setOf_connected_le`: the union bound for connectivity.
* `SimpleGraph.binomialRandom_real_setOf_not_atMostOneNontrivialComponent_le`: the cut sum bounds
  the probability of more than one nontrivial component.
* `SimpleGraph.binomialRandom_real_setOf_forall_not_isIsolated_sub_connected_le`: the probability
  of no isolated vertex exceeds that of connectivity by at most the cut sum.

## References

* N. Curien, *A random walk among random graphs*, arXiv:2412.19752v1, Lemma 5.3. The bound here
  counts sets of edges instead of enumerating spanning trees.
-/

public section

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval TauCeti.Probability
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
    (disjoint_compl_right (a := A)) {G | G.Connected}
  rw [Finset.card_compl, ← Nat.card_eq_fintype_card, mul_comm] at h
  have hcut (G : SimpleGraph V) : (∀ x ∈ A, ∀ y ∉ A, ¬ G.Adj x y) ↔
      ∀ ⦃v w⦄, G.Adj v w → v ∈ A → w ∈ A :=
    ⟨fun h v w hvw hv ↦ by_contra fun hw ↦ h v hv w hw hvw, fun h x hx y hy hxy ↦ hy (h hxy hx)⟩
  simpa [exists_supp_eq_iff, hcut] using h

/-- For disjoint `S` and `T`, the event that `S` induces a connected graph and that no edge joins
`S` to a vertex outside `S` and `T` reads the pairs that meet `S` but not `T`. -/
private theorem measurableSet_blockSigma_setOf_induce_connected_and {S T : Finset V}
    (hST : Disjoint S T) :
    MeasurableSet[blockSigma (fun (e : Sym2 V) (G : SimpleGraph V) ↦ e ∈ G.edgeSet)
        {e | (∃ x ∈ e, x ∈ S) ∧ ∀ x ∈ e, x ∉ T}]
      {G | (G.induce (S : Set V)).Connected ∧ ∀ ⦃x y⦄, G.Adj x y → x ∈ S → y ∉ T → y ∈ S} := by
  have hd := Finset.disjoint_left.1 hST
  refine measurableSet_blockSigma_of_determined (Set.toFinite _) fun G G' h hG ↦ ?_
  have hadj {x y : V} (hx : x ∈ S) (hy : y ∉ T) : G.Adj x y ↔ G'.Adj x y :=
    iff_of_eq (h s(x, y) (by simp [hx, hy, hd hx]))
  have hind : G.induce (S : Set V) = G'.induce (S : Set V) := by
    ext x y
    exact hadj x.property (hd y.property)
  exact ⟨hind ▸ hG.1, fun x y hxy hx hy ↦ hG.2 ((hadj hx hy).2 hxy) hx hy⟩

/-- **Two disjoint components.** Let `A` and `B` be disjoint sets of vertices. The events that `A`
and that `B` is the support of a component of `G(V, p)` both ask that no edge joins `A` to `B`, and
are otherwise independent: the probability that both occur, times the probability
`(1 - p) ^ (#A * #B)` that no edge joins `A` to `B`, is the product of their probabilities. -/
theorem binomialRandom_real_setOf_exists_supp_eq_and_mul {A B : Finset V} (hAB : Disjoint A B) :
    G(V, p).real {G | (∃ C : G.ConnectedComponent, C.supp = (A : Set V)) ∧
        ∃ C : G.ConnectedComponent, C.supp = (B : Set V)} * (1 - p : ℝ) ^ (#A * #B) =
      G(V, p).real {G | ∃ C : G.ConnectedComponent, C.supp = (A : Set V)} *
        G(V, p).real {G | ∃ C : G.ConnectedComponent, C.supp = (B : Set V)} := by
  classical
  have hd := Finset.disjoint_left.1 hAB
  -- `E S T` is what remains of the event that `S` is a component without the pairs joining `S` to
  -- `T`: it reads the pairs in `P S T`. The event `F` reads the pairs in `Q`, joining `A` to `B`.
  let E (S T : Finset V) : Set (SimpleGraph V) :=
    {G | (G.induce (S : Set V)).Connected ∧ ∀ ⦃x y⦄, G.Adj x y → x ∈ S → y ∉ T → y ∈ S}
  let F : Set (SimpleGraph V) := {G | ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y}
  let P (S T : Finset V) : Set (Sym2 V) := {e | (∃ x ∈ e, x ∈ S) ∧ ∀ x ∈ e, x ∉ T}
  let Q : Set (Sym2 V) := {e | (∃ x ∈ e, x ∈ A) ∧ ∃ x ∈ e, x ∈ B}
  let m (R : Set (Sym2 V)) : MeasurableSpace (SimpleGraph V) :=
    blockSigma (fun (e : Sym2 V) (G : SimpleGraph V) ↦ e ∈ G.edgeSet) R
  have hE {S T : Finset V} (hST : Disjoint S T) : MeasurableSet[m (P S T)] (E S T) :=
    measurableSet_blockSigma_setOf_induce_connected_and hST
  have hF : MeasurableSet[m Q] F :=
    measurableSet_blockSigma_of_determined (Set.toFinite _) fun G G' h hG x hx y hy hxy ↦
      hG x hx y hy ((iff_of_eq (h s(x, y) (by simp [Q, hx, hy]))).2 hxy)
  have hind {R R' : Set (Sym2 V)} (hR : ∀ e ∈ R, e ∉ R') {U U' : Set (SimpleGraph V)}
      (hU : MeasurableSet[m R] U) (hU' : MeasurableSet[m R'] U') :
      G(V, p).real (U ∩ U') = G(V, p).real U * G(V, p).real U' := by
    simp [measureReal_def, (Indep_iff _ _ _).1 (indep_blockSigma_of_disjoint
      (iIndepFun_mem_edgeSet_binomialRandom p) measurable_mem_edgeSet_apply
      (Set.disjoint_left.2 hR)) U U' hU hU']
  have hA (G : SimpleGraph V) :
      (∃ C : G.ConnectedComponent, C.supp = (A : Set V)) ↔ G ∈ E A B ∩ F := by
    simp only [exists_supp_eq_iff, E, F, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_coe]
    grind
  have hB (G : SimpleGraph V) :
      (∃ C : G.ConnectedComponent, C.supp = (B : Set V)) ↔ G ∈ E B A ∩ F := by
    simp only [exists_supp_eq_iff, E, F, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_coe]
    grind [G.adj_comm]
  have hFp : G(V, p).real F = (1 - p : ℝ) ^ (#A * #B) := by
    simpa [F] using binomialRandom_real_setOf_induce_mem_and_forall_not_adj p hAB Set.univ
  have hEF : MeasurableSet[m (P B A ∪ Q)] (E B A ∩ F) :=
    (blockSigma_mono Set.subset_union_left _ (hE hAB.symm)).inter
      (blockSigma_mono Set.subset_union_right _ hF)
  simp only [hA, hB, Set.ofPred_and, Set.ofPred_mem_eq]
  rw [← Set.inter_inter_distrib_right, Set.inter_assoc,
    hind (R' := P B A ∪ Q) ?_ (hE hAB) hEF,
    hind (by grind) (hE hAB) hF, hind (by grind) (hE hAB.symm) hF, hFp]
  · ring
  · rintro e ⟨-, h⟩ (⟨⟨x, hx, hxB⟩, -⟩ | ⟨-, x, hx, hxB⟩) <;> exact h x hx hxB

/-- **Union bound for connectivity.** A connected graph has at least `|V| - 1` edges, so `G(V, p)`
is connected with probability at most `C(C(|V|, 2), |V| - 1) * p ^ (|V| - 1)`. -/
theorem binomialRandom_real_setOf_connected_le :
    G(V, p).real {G | G.Connected} ≤
      (((Nat.card V).choose 2).choose (Nat.card V - 1) : ℝ) * (p : ℝ) ^ (Nat.card V - 1) := by
  refine (measureReal_mono (fun G hG ↦ ?_)).trans
    (binomialRandom_real_setOf_le_ncard_edgeSet_le p (Nat.card V - 1))
  have h := Connected.card_vert_le_card_edgeSet_add_one hG
  rw [Nat.card_coe_set_eq] at h
  exact Nat.sub_le_of_le_add h

/-- **The cut bound.** The probability that `G(V, p)` has more than one component containing an edge
is at most the cut sum. -/
theorem binomialRandom_real_setOf_not_atMostOneNontrivialComponent_le :
    G(V, p).real {G | ¬ G.AtMostOneNontrivialComponent} ≤
      TauCeti.RandomGraph.cutSum (Nat.card V) p := by
  classical
  have := Fintype.ofFinite V
  have hp := one_sub_nonneg p
  have hcover : {G : SimpleGraph V | ¬ G.AtMostOneNontrivialComponent} ⊆
      ⋃ k ∈ Finset.Icc 2 (Nat.card V / 2), ⋃ A ∈ (Finset.univ : Finset V).powersetCard k,
        {G | ∃ C : G.ConnectedComponent, C.supp = (A : Set V)} := by
    intro G hG
    obtain ⟨C, hC₂, hC⟩ := exists_two_le_ncard_supp_of_not_atMostOneNontrivialComponent hG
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
      have hcard := (Finset.mem_powersetCard.1 hA).2
      rw [binomialRandom_real_setOf_exists_supp_eq, mul_comm, hcard]
      gcongr
      simpa [hcard] using binomialRandom_real_setOf_connected_le (V := A) p
    _ = _ := by simp [Finset.card_powersetCard, mul_assoc]

omit [Finite V] in
/-- On at least two vertices, `G(V, p)` is connected with at most the probability that it has no
isolated vertex. -/
theorem binomialRandom_real_setOf_connected_le_forall_not_isIsolated [Countable V] [Nontrivial V] :
    G(V, p).real {G | G.Connected} ≤ G(V, p).real {G | ∀ v, ¬ G.IsIsolated v} :=
  measureReal_mono fun _ hG ↦ Connected.preconnected hG |>.not_isIsolated

/-- The probability that `G(V, p)` has no isolated vertex exceeds the probability that it is
connected by at most the cut sum. Without vertices the difference is `1` and the cut sum is `0`. -/
theorem binomialRandom_real_setOf_forall_not_isIsolated_sub_connected_le [Nonempty V] :
    G(V, p).real {G | ∀ v, ¬ G.IsIsolated v} - G(V, p).real {G | G.Connected} ≤
      TauCeti.RandomGraph.cutSum (Nat.card V) p := by
  have hsub : {G : SimpleGraph V | ∀ v, ¬ G.IsIsolated v} ⊆
      {G | G.Connected} ∪ {G | ¬ G.AtMostOneNontrivialComponent} := by
    intro G hG
    rcases subsingleton_or_nontrivial V with hV | hV
    · exact .inl (.mk .of_subsingleton)
    · by_cases h : G.AtMostOneNontrivialComponent
      · exact .inl (connected_iff_atMostOneNontrivialComponent_and_forall_not_isIsolated.2 ⟨h, hG⟩)
      · exact .inr h
  rw [sub_le_iff_le_add']
  exact (measureReal_mono hsub).trans <| (measureReal_union_le _ _).trans <|
    add_le_add_right (binomialRandom_real_setOf_not_atMostOneNontrivialComponent_le p) _

end SimpleGraph
