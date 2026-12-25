/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import TauCeti.Probability.ConditionalProbability

/-!
# Conditioning the binomial random graph on the presence of edges

Let `S` be a set of pairs of vertices. The event that every pair of `S` is an edge of the
binomial random graph `G(V, p)` reads only the edge indicators of the pairs in `S`, while the
graph `G ⊔ fromEdgeSet S`, obtained from `G` by adding the pairs of `S` as edges, reads only the
other indicators. The edge indicators are independent, so the two are independent; and on the
event the two graphs agree. Hence, given that every pair of `S` is an edge, `G(V, p)` has the law
of `G ⊔ fromEdgeSet S`.

Adding edges can only make a graph larger, so `G ↦ (G, G ⊔ fromEdgeSet S)` is a monotone coupling
of `G(V, p)` with its conditioning on the presence of `S`. Read through the indicators that
prescribed edge sets `A j` are present, for instance the indicators of the triangles of the graph,
this is an *increasing coupling* of the indicator family with its conditioning on one indicator:
the coupling behind the Poisson approximation of subgraph counts by increasing couplings.

## Main results

* `SimpleGraph.binomialRandom_restrict_setOf_subset_edgeSet`: restricted to the event that every
  pair of `S` is an edge, `G(V, p)` is the probability of that event times the law of
  `G ⊔ fromEdgeSet S`;
* `SimpleGraph.binomialRandom_cond_setOf_subset_edgeSet`: the conditional form;
* `SimpleGraph.isCoupling_map_sup_fromEdgeSet_binomialRandom`: for every measurable `X`, the law
  of `(X G, X (G ⊔ fromEdgeSet S))` couples the law of `X` with its law given that every pair of
  `S` is an edge;
* `SimpleGraph.exists_isCoupling_map_cond_ae_le_binomialRandom`: for indicators `x j` that the
  edge sets `A j` are present, the joint law `ξ` of the indicators is coupled with
  `ξ[· | x i = true]` so that no indicator decreases.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Theorem 4.15 and its proof.
* A. D. Barbour, L. Holst and S. Janson, *Poisson approximation*, Oxford Studies in Probability 2,
  Clarendon Press, 1992.
-/

public section

open MeasureTheory Measure ProbabilityTheory unitInterval TauCeti TauCeti.Probability
open scoped ENNReal

namespace SimpleGraph

variable {V : Type*}

/-- Adding the pairs of `S` as edges gives a graph that reads only the edge indicators of the
pairs outside `S`. -/
private theorem measurable_blockSigma_sup_fromEdgeSet (S : Set (Sym2 V)) :
    Measurable[blockSigma (fun (e : Sym2 V) (G : SimpleGraph V) => e ∈ G.edgeSet) Sᶜ]
      fun G : SimpleGraph V => G ⊔ fromEdgeSet S := by
  refine measurable_iff_adj.2 fun a b => ?_
  by_cases hab : s(a, b) ∈ S
  · -- A pair of `S` is an edge after adding `S` exactly when it is not diagonal.
    have h : ∀ G : SimpleGraph V, (G ⊔ fromEdgeSet S).Adj a b ↔ a ≠ b := fun G =>
      ⟨Adj.ne, fun h => (sup_adj _ _ _ _).2 (Or.inr ((fromEdgeSet_adj S).2 ⟨hab, h⟩))⟩
    simp only [h]
    exact measurable_const
  · -- A pair outside `S` is an edge after adding `S` exactly when it was one before.
    have h : ∀ G : SimpleGraph V, (G ⊔ fromEdgeSet S).Adj a b ↔ s(a, b) ∈ G.edgeSet := fun G => by
      simp [hab]
    simp only [h]
    exact measurable_blockSigma_of_mem
      (Z := fun (e : Sym2 V) (G : SimpleGraph V) => e ∈ G.edgeSet) (Set.mem_compl hab)

variable [Countable V] (p : I)

/-- The event that every pair of `S` is an edge reads only the edge indicators of the pairs
in `S`. -/
private theorem measurableSet_blockSigma_setOf_subset_edgeSet (S : Set (Sym2 V)) :
    MeasurableSet[blockSigma (fun (e : Sym2 V) (G : SimpleGraph V) => e ∈ G.edgeSet) S]
      {G : SimpleGraph V | S ⊆ G.edgeSet} :=
  (@measurableSet_setOfPred _ (blockSigma _ S) _).2 <| @Measurable.forall _ _ (blockSigma _ S) _
    _ fun e => by
      by_cases he : e ∈ S
      · simp only [he, true_imp_iff]
        exact measurable_blockSigma_of_mem
          (Z := fun (e : Sym2 V) (G : SimpleGraph V) => e ∈ G.edgeSet) he
      · simp only [he, false_imp_iff]
        exact measurable_const

/-- **The law given the presence of edges.** Restricted to the event that every pair of `S` is
an edge, the binomial random graph is the probability of that event times the law of the graph
obtained by adding the pairs of `S` as edges. -/
theorem binomialRandom_restrict_setOf_subset_edgeSet (S : Set (Sym2 V)) :
    G(V, p).restrict {G | S ⊆ G.edgeSet} =
      G(V, p) {G | S ⊆ G.edgeSet} • G(V, p).map fun G => G ⊔ fromEdgeSet S := by
  have hind := indep_blockSigma_of_disjoint (iIndepFun_mem_edgeSet_binomialRandom p)
    measurable_mem_edgeSet_apply (disjoint_compl_right (a := S))
  ext T hT
  rw [restrict_apply hT, smul_apply, map_apply (measurable_sup_const _) hT, smul_eq_mul]
  have hT' : T ∩ {G | S ⊆ G.edgeSet} =
      {G | S ⊆ G.edgeSet} ∩ (fun G => G ⊔ fromEdgeSet S) ⁻¹' T := by
    ext G
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    -- On the event, adding the pairs of `S` changes nothing.
    have hG : S ⊆ G.edgeSet → G ⊔ fromEdgeSet S = G := fun hS =>
      sup_eq_left.2 ((fromEdgeSet_le G).2 (Set.sdiff_subset.trans hS))
    exact ⟨fun ⟨hT, hS⟩ => ⟨hS, by rwa [hG hS]⟩, fun ⟨hS, hT⟩ => ⟨by rwa [hG hS] at hT, hS⟩⟩
  rw [hT']
  exact (Indep_iff _ _ _).1 hind _ _ (measurableSet_blockSigma_setOf_subset_edgeSet S)
    (measurable_blockSigma_sup_fromEdgeSet S hT)

/-- **The law given the presence of edges.** Given that every pair of `S` is an edge, an event of
positive probability, the binomial random graph has the law of the graph obtained by adding the
pairs of `S` as edges. -/
theorem binomialRandom_cond_setOf_subset_edgeSet {S : Set (Sym2 V)}
    (hS : G(V, p) {G | S ⊆ G.edgeSet} ≠ 0) :
    G(V, p)[|{G | S ⊆ G.edgeSet}] = G(V, p).map fun G => G ⊔ fromEdgeSet S := by
  rw [ProbabilityTheory.cond, binomialRandom_restrict_setOf_subset_edgeSet, smul_smul,
    ENNReal.inv_mul_cancel hS (measure_ne_top _ _), one_smul]

/-- **Adding edges is a coupling.** For every almost everywhere measurable map `X` out of graphs
and every set `S` of pairs that are all edges of `G(V, p)` with positive probability, the law of
`(X G, X (G ⊔ fromEdgeSet S))` under `G(V, p)` couples the law of `X` with its law given that
every pair of `S` is an edge. -/
theorem isCoupling_map_sup_fromEdgeSet_binomialRandom {α : Type*} [MeasurableSpace α]
    {X : SimpleGraph V → α}
    (hX : AEMeasurable X G(V, p)) {S : Set (Sym2 V)} (hS : G(V, p) {G | S ⊆ G.edgeSet} ≠ 0) :
    IsCoupling (G(V, p).map fun G => (X G, X (G ⊔ fromEdgeSet S))) (G(V, p).map X)
      ((G(V, p)[|{G | S ⊆ G.edgeSet}]).map X) := by
  have hcond := binomialRandom_cond_setOf_subset_edgeSet p hS
  -- The conditioned law is absolutely continuous with respect to `G(V, p)`, so `X` is almost
  -- everywhere measurable for the law of the graph with the pairs of `S` added.
  have hX' : AEMeasurable X (G(V, p).map fun G => G ⊔ fromEdgeSet S) :=
    hcond ▸ hX.mono_ac cond_absolutelyContinuous
  refine isCoupling_map_prodMk_of_aemeasurable (g := fun G => X (G ⊔ fromEdgeSet S))
    hX (hX'.comp_measurable (measurable_sup_const _)) rfl ?_
  rw [hcond, hX'.map_map_of_aemeasurable (measurable_sup_const _).aemeasurable]
  rfl

variable {ι : Type*} [Countable ι]

/-- **The increasing coupling of edge-set indicators.** Let `x G j` indicate that every pair of
the edge set `A j` is an edge of `G`, for instance that a triangle `A j` is present, and let
`ξ` be the joint law of the indicators under `G(V, p)`. For every `i` with `ξ {x | x i = true}`
positive there is a coupling of `ξ` with `ξ[· | x i = true]` under which, almost surely, no
indicator decreases. For an explicit coupling, apply
`isCoupling_map_sup_fromEdgeSet_binomialRandom` to `x` and `A i`. -/
theorem exists_isCoupling_map_cond_ae_le_binomialRandom {x : SimpleGraph V → ι → Bool}
    {A : ι → Set (Sym2 V)}
    (hx : ∀ G j, x G j = true ↔ A j ⊆ G.edgeSet) {i : ι}
    (hi : G(V, p).map x {y | y i = true} ≠ 0) :
    ∃ γ : Measure ((ι → Bool) × (ι → Bool)),
      IsCoupling γ (G(V, p).map x) ((G(V, p).map x)[|{y | y i = true}]) ∧
        ∀ᵐ z ∂γ, ∀ j, z.1 j ≤ z.2 j := by
  have hpre : ∀ j, x ⁻¹' {y | y j = true} = {G | A j ⊆ G.edgeSet} := fun j => by
    ext G
    exact hx G j
  have hxm : Measurable x := measurable_pi_iff.2 fun j => measurable_to_bool <| by
    simpa [Set.preimage, hx] using
      measurableSet_setOfPred.2 (measurable_const.subset measurable_edgeSet)
  have hy : MeasurableSet {y : ι → Bool | y i = true} :=
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  rw [map_apply hxm hy, hpre] at hi
  have hsup : Measurable fun G : SimpleGraph V => G ⊔ fromEdgeSet (A i) := measurable_sup_const _
  refine ⟨G(V, p).map fun G => (x G, x (G ⊔ fromEdgeSet (A i))), ?_, ?_⟩
  · rw [← map_cond_preimage hxm.aemeasurable hy.nullMeasurableSet, hpre]
    exact isCoupling_map_sup_fromEdgeSet_binomialRandom p hxm.aemeasurable hi
  · have hle : MeasurableSet {z : (ι → Bool) × (ι → Bool) | ∀ j, z.1 j ≤ z.2 j} :=
      measurableSet_setOfPred.2 <| Measurable.forall fun j =>
        (measurable_of_countable fun b : Bool × Bool => b.1 ≤ b.2).comp
          (f := fun z : (ι → Bool) × (ι → Bool) => (z.1 j, z.2 j)) (by fun_prop)
    refine (ae_map_iff (hxm.prodMk (hxm.comp hsup)).aemeasurable hle).2 (ae_of_all _ fun G j => ?_)
    -- Adding edges keeps every present edge set present.
    rw [Bool.le_iff_imp]
    intro h
    exact (hx _ j).2 (((hx G j).1 h).trans (edgeSet_mono le_sup_left))

end SimpleGraph
