/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
public import TauCeti.Probability.ConditionalProbability

/-!
# The binomial random graph conditioned on containing a graph

For a graph `H` on the vertices of the binomial random graph `G(V, p)`, the event `H ≤ G` that
every edge of `H` is an edge of `G` reads only the pairs that are edges of `H`, while the graph
`G ⊔ H`, obtained from `G` by adding the edges of `H`, reads only the other pairs. The edge
indicators of `G(V, p)` are independent, so the event and the graph `G ⊔ H` are independent; and
on the event the graphs `G` and `G ⊔ H` agree. Hence, given that `G` contains `H`, the binomial
random graph has the law of `G ⊔ H`.

Since `G ≤ G ⊔ H`, the pair `(G, G ⊔ H)` couples `G(V, p)` with `G(V, p)` conditioned on
containing `H`, and the second coordinate lies above the first. Pushed forward along a family
`F` of indicators of graph events, for instance the indicators of the copies of a fixed
subgraph, this is a coupling of the law of the indicators with their law given that a chosen
indicator is `true`; when the indicators are increasing in the graph, the coupling is increasing.
This is the coupling that Poisson approximation by increasing couplings consumes for counts of
copies of a fixed subgraph in `G(V, p)`, such as the number of triangles.

## Main results

* `SimpleGraph.binomialRandom_restrict_Ici`: restricted to the event that `G` contains `H`, the
  binomial random graph is the probability of that event times the law of `G ⊔ H`;
* `SimpleGraph.binomialRandom_cond_Ici`: the conditional form;
* `SimpleGraph.binomialRandom_Ici`: `G(V, p)` contains a graph with finitely many edges `e(H)`
  with probability `p ^ e(H)`;
* `SimpleGraph.isCoupling_binomialRandom_map_sup`: the pair `(G, G ⊔ H)` couples `G(V, p)` with
  `G(V, p)` conditioned on containing `H`;
* `SimpleGraph.isCoupling_map_binomialRandom_map_sup`: the same coupling pushed forward along a
  measurable map `F` for which containing `H` is the event that `F G` lies in a measurable set;
* `SimpleGraph.exists_isCoupling_cond_decide_le`: the joint law of the indicators that `G(V, p)`
  contains each member of a countable family of graphs has, for each index, an increasing coupling
  with its law given that the indicator of that index is `true`.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Theorem 4.15 and its proof.
* A. D. Barbour, L. Holst and S. Janson, *Poisson approximation*, Oxford University Press (1992).
-/

public section

open MeasureTheory Measure ProbabilityTheory unitInterval TauCeti TauCeti.Probability
open scoped ENNReal

namespace SimpleGraph

variable {V : Type*} (p : I)

/-- Adding the edges of `H` gives a graph determined by the pairs that are not edges of `H`. -/
private theorem measurable_blockSigma_sup (H : SimpleGraph V) :
    Measurable[blockSigma (fun (e : Sym2 V) (G : SimpleGraph V) ↦ e ∈ G.edgeSet) H.edgeSetᶜ]
      fun G : SimpleGraph V ↦ G ⊔ H := by
  refine measurable_iff_adj.2 fun a b ↦ ?_
  simp only [sup_adj]
  by_cases hab : H.Adj a b
  · simp only [hab, or_true]
    exact measurable_const
  · simp only [hab, or_false]
    simp only [← mem_edgeSet]
    exact measurable_blockSigma_of_mem
      (Z := fun (e : Sym2 V) (G : SimpleGraph V) ↦ e ∈ G.edgeSet) (by simpa using hab)

section Countable

variable [Countable V]

/-- The event that `G` contains `H` is determined by the pairs that are edges of `H`. -/
private theorem measurableSet_blockSigma_Ici (H : SimpleGraph V) :
    MeasurableSet[blockSigma (fun (e : Sym2 V) (G : SimpleGraph V) ↦ e ∈ G.edgeSet) H.edgeSet]
      (Set.Ici H) := by
  have : Set.Ici H = ⋂ e ∈ H.edgeSet, {G : SimpleGraph V | e ∈ G.edgeSet} := by
    ext G
    simp only [Set.mem_Ici, ← edgeSet_subset_edgeSet, Set.subset_def, Set.mem_iInter₂,
      Set.mem_ofPred_eq]
  rw [this]
  exact MeasurableSet.biInter (Set.to_countable _) fun e he ↦
    (@measurableSet_setOfPred _ (blockSigma _ _) _).2 (measurable_blockSigma_of_mem
      (Z := fun (e : Sym2 V) (G : SimpleGraph V) ↦ e ∈ G.edgeSet) he)

/-- **The law given a subgraph.** Restricted to the event that `G` contains `H`, the binomial
random graph is the probability of that event times the law of the graph `G ⊔ H` obtained by
adding the edges of `H`. -/
theorem binomialRandom_restrict_Ici (H : SimpleGraph V) :
    G(V, p).restrict (Set.Ici H) = G(V, p) (Set.Ici H) • G(V, p).map (· ⊔ H) := by
  have hind := indep_blockSigma_of_disjoint (iIndepFun_mem_edgeSet_binomialRandom p)
    measurable_mem_edgeSet_apply (disjoint_compl_right (a := H.edgeSet))
  ext S hS
  rw [restrict_apply hS, smul_apply, map_apply (measurable_sup_const H) hS, smul_eq_mul]
  -- On the event that `G` contains `H`, adding the edges of `H` changes nothing.
  have hS' : S ∩ Set.Ici H = Set.Ici H ∩ (· ⊔ H) ⁻¹' S := by
    ext G
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage]
    constructor
    · rintro ⟨hG, hHG⟩
      exact ⟨hHG, by rwa [sup_eq_left.2 hHG]⟩
    · rintro ⟨hHG, hG⟩
      exact ⟨by rwa [sup_eq_left.2 hHG] at hG, hHG⟩
  rw [hS']
  exact (Indep_iff _ _ _).1 hind _ _ (measurableSet_blockSigma_Ici H)
    (measurable_blockSigma_sup H hS)

/-- **The law given a subgraph.** Given that `G` contains `H`, an event of positive probability,
the binomial random graph has the law of the graph `G ⊔ H` obtained by adding the edges of `H`. -/
theorem binomialRandom_cond_Ici {H : SimpleGraph V} (hH : G(V, p) (Set.Ici H) ≠ 0) :
    G(V, p)[|Set.Ici H] = G(V, p).map (· ⊔ H) := by
  rw [ProbabilityTheory.cond, binomialRandom_restrict_Ici, smul_smul,
    ENNReal.inv_mul_cancel hH (measure_ne_top _ _), one_smul]

/-- The binomial random graph contains a graph `H` with finitely many edges with probability
`p ^ e(H)`, where `e(H)` is the number of edges of `H`. -/
@[simp]
theorem binomialRandom_Ici {H : SimpleGraph V} (hH : H.edgeSet.Finite) :
    G(V, p) (Set.Ici H) = (toNNReal p : ℝ≥0∞) ^ H.edgeSet.ncard := by
  have hset : Set.Ici H = {G : SimpleGraph V | ((hH.toFinset : Finset (Sym2 V)) : Set (Sym2 V)) ⊆
      G.edgeSet ∧ Disjoint ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) G.edgeSet} := by
    ext G
    simp
  rw [hset, binomialRandom_setOf_subset_and_disjoint_edgeSet p
    (by simp) (by simp) (Finset.disjoint_empty_right _),
    Set.ncard_eq_toFinset_card H.edgeSet hH]
  simp

/-- The binomial random graph contains a graph `H` with finitely many edges with probability
`p ^ e(H)`, where `e(H)` is the number of edges of `H`. -/
@[simp]
theorem binomialRandom_real_Ici {H : SimpleGraph V} (hH : H.edgeSet.Finite) :
    G(V, p).real (Set.Ici H) = (p : ℝ) ^ H.edgeSet.ncard := by
  simp [measureReal_def, binomialRandom_Ici p hH]

/-- For a positive edge probability, the binomial random graph contains a graph with finitely
many edges with positive probability. -/
theorem binomialRandom_Ici_ne_zero (hp : p ≠ 0) {H : SimpleGraph V} (hH : H.edgeSet.Finite) :
    G(V, p) (Set.Ici H) ≠ 0 := by
  rw [binomialRandom_Ici p hH]
  exact pow_ne_zero _ (by simpa [← NNReal.coe_eq_zero] using hp)

/-- **The increasing coupling.** If the binomial random graph contains `H` with positive
probability, the pair `(G, G ⊔ H)` couples `G(V, p)` with `G(V, p)` conditioned on containing `H`;
its second coordinate always lies above the first, as `G ≤ G ⊔ H`. -/
theorem isCoupling_binomialRandom_map_sup {H : SimpleGraph V} (hH : G(V, p) (Set.Ici H) ≠ 0) :
    IsCoupling (G(V, p).map fun G ↦ (G, G ⊔ H)) G(V, p) (G(V, p)[|Set.Ici H]) :=
  isCoupling_map_prodMk_of_aemeasurable aemeasurable_id' (measurable_sup_const H).aemeasurable
    Measure.map_id' (binomialRandom_cond_Ici p hH).symm

/-- **The increasing coupling, pushed forward.** Let `F` be a measurable map out of the graphs and
`s` a measurable set such that `G` contains `H` exactly when `F G ∈ s`, an event of positive
probability. Then the pair `(F G, F (G ⊔ H))` couples the law of `F` under `G(V, p)` with that law
conditioned on `s`. When `F` is monotone, `F G ≤ F (G ⊔ H)` for every graph `G`. -/
theorem isCoupling_map_binomialRandom_map_sup {β : Type*} [MeasurableSpace β]
    {F : SimpleGraph V → β} (hF : Measurable F) {s : Set β} (hs : MeasurableSet s)
    {H : SimpleGraph V} (hFs : F ⁻¹' s = Set.Ici H) (hH : G(V, p) (Set.Ici H) ≠ 0) :
    IsCoupling (G(V, p).map fun G ↦ (F G, F (G ⊔ H))) (G(V, p).map F)
      ((G(V, p).map F)[|s]) := by
  have h := (isCoupling_binomialRandom_map_sup p hH).map hF hF
  rwa [Measure.map_map (hF.prodMap hF) (measurable_id'.prodMk (measurable_sup_const H)),
    ← hFs, map_cond_preimage hF.aemeasurable hs.nullMeasurableSet] at h

open Classical in
/-- The indicators that a graph contains each member of a family of graphs depend measurably on
the graph. -/
theorem measurable_decide_le {ι : Type*} (K : ι → SimpleGraph V) :
    Measurable fun (G : SimpleGraph V) (j : ι) ↦ decide (K j ≤ G) :=
  measurable_pi_iff.2 fun j ↦ measurable_to_bool <| by
    convert measurableSet_Ici (K j) using 1
    ext G
    simp

open Classical in
/-- **Increasing couplings for containment indicators.** Let `K` be a countable family of graphs
and `ξ` the joint law under `G(V, p)` of the indicators that `G` contains `K j`. For each index `i`
whose indicator is `true` with positive probability, some coupling of `ξ` with `ξ` conditioned on
the `i`-th indicator being `true` has, almost surely, its first coordinate below its second: the
law of the indicators of `G` and of `G ⊔ K i`. -/
theorem exists_isCoupling_cond_decide_le {ι : Type*} [Countable ι] (K : ι → SimpleGraph V)
    {i : ι} (hi : (G(V, p).map fun G j ↦ decide (K j ≤ G)) {x | x i = true} ≠ 0) :
    ∃ γ : Measure ((ι → Bool) × (ι → Bool)),
      IsCoupling γ (G(V, p).map fun G j ↦ decide (K j ≤ G))
        ((G(V, p).map fun G j ↦ decide (K j ≤ G))[|{x | x i = true}]) ∧
      ∀ᵐ z ∂γ, z.1 ≤ z.2 := by
  have hY := measurable_decide_le K
  have hs : MeasurableSet {x : ι → Bool | x i = true} :=
    measurableSet_setOfPred.2 (measurable_of_countable (· = true) |>.comp (measurable_pi_apply i))
  have hpre : (fun (G : SimpleGraph V) (j : ι) ↦ decide (K j ≤ G)) ⁻¹' {x | x i = true} =
      Set.Ici (K i) := by
    ext G
    simp
  rw [map_apply hY hs, hpre] at hi
  refine ⟨_, isCoupling_map_binomialRandom_map_sup p hY hs hpre hi, ?_⟩
  -- The set of ordered pairs is a countable intersection of conditions on two coordinates.
  have hle : MeasurableSet {z : (ι → Bool) × (ι → Bool) | z.1 ≤ z.2} := by
    simp only [Pi.le_def, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_setOfPred.2 <| Measurable.comp (g := fun q : Bool × Bool ↦ q.1 ≤ q.2)
        (f := fun z : (ι → Bool) × (ι → Bool) ↦ (z.1 j, z.2 j)) (measurable_of_countable _)
        (by fun_prop)
  refine (ae_map_iff (hY.prodMk (hY.comp (measurable_sup_const (K i)))).aemeasurable hle).2
    (ae_of_all _ fun G j ↦ ?_)
  simp only [Function.comp_apply, Bool.le_iff_imp, decide_eq_true_eq]
  exact fun h ↦ le_sup_of_le_left h

end Countable

end SimpleGraph
