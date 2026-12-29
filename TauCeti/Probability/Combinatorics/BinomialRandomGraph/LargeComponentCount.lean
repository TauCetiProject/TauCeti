/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.ComponentSize
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Finset
import TauCeti.Probability.Moments.Covariance.Basic

/-!
# The number of vertices of a binomial random graph in large components

Let `Z` be the number of vertices of `G(V, p)` on `n` vertices whose component has at least `k`
vertices. Then, for every vertex `v`,

  `E[Z] = n P(|C(v)| ≥ k)`   and   `Var(Z) ≤ n E[|C(v)|; |C(v)| ≥ k]`,

where `C(v)` is the component of `v`. Whenever the right side of the second bound is small compared
with `E[Z]²`, Chebyshev's inequality shows that `Z` is concentrated around its mean, and in
particular that `G(V, p)` has a component with at least `k` vertices with high probability.

The variance bound rests on a negative correlation: two vertices `v` and `w` lie in *different*
components of sizes at least `k` and `l` with probability at most
`P(|C(v)| ≥ k) P(|C(w)| ≥ l)`. Given that `C(v)` is a set `S` not containing `w`, no information
is gained on the pairs of vertices outside `S`, and `C(w)` is the component of `w` in the graph
without the edges that meet `S`, which can only be smaller than in the whole graph.

## Main results

* `SimpleGraph.binomialRandom_setOf_le_componentSize_and_not_reachable_le`: the negative
  correlation of large components at two vertices.
* `SimpleGraph.identDistrib_componentSize_binomialRandom`: the component sizes of any two vertices
  have the same law.
* `SimpleGraph.integral_card_componentSize_mem`: the mean number of vertices in components whose
  size lies in a given set.
* `SimpleGraph.integral_card_le_componentSize`: the mean number of vertices in components with at
  least `k` vertices.
* `SimpleGraph.variance_card_le_componentSize_le`: the bound on its variance.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Proposition 4.7.
-/

public section

open Finset MeasureTheory Measure ProbabilityTheory unitInterval TauCeti.Probability

namespace SimpleGraph

variable {V : Type*} (p : I)

/-- The component of `v` being `S` is determined by the pairs of vertices that meet `S`. -/
private theorem setOf_reachable_eq_of_mem_edgeSet_iff {G G' : SimpleGraph V} {v : V} {S : Set V}
    (h : ∀ e : Sym2 V, (∃ x ∈ e, x ∈ S) → (e ∈ G.edgeSet ↔ e ∈ G'.edgeSet))
    (hG : {x | G.Reachable v x} = S) : {x | G'.Reachable v x} = S := by
  subst hG
  ext x
  exact reachable_iff_of_forall_adj_iff
    (fun a ha b ↦ (h s(a, b) ⟨a, Sym2.mem_mk_left a b, ha⟩).symm) x

/-- **Different large components are negatively correlated.** In `G(V, p)` the vertices `v` and
`w` lie in different components, with at least `k` and at least `l` vertices, with probability at
most the product of the probabilities that the component of `v` has at least `k` vertices and that
the component of `w` has at least `l` vertices. -/
theorem binomialRandom_setOf_le_componentSize_and_not_reachable_le [Finite V] (v w : V)
    (k l : ℕ) :
    G(V, p) {G | k ≤ G.componentSize v ∧ l ≤ G.componentSize w ∧ ¬ G.Reachable v w} ≤
      G(V, p) {G | k ≤ G.componentSize v} * G(V, p) {G | l ≤ G.componentSize w} := by
  classical
  have := Fintype.ofFinite V
  -- The component of `v`, and the possible values of it in the event on the left.
  let C (G : SimpleGraph V) : Set V := {x | G.Reachable v x}
  let F : Finset (Set V) := {S | k ≤ S.ncard ∧ w ∉ S}
  -- The graph left when the edges that meet `S` are deleted.
  let D (S : Set V) (G : SimpleGraph V) := G.deleteEdges {e | ∃ x ∈ e, x ∈ S}
  have hind (S : Set V) : G(V, p) (C ⁻¹' {S} ∩ {G | l ≤ (D S G).componentSize w}) =
      G(V, p) (C ⁻¹' {S}) * G(V, p) {G | l ≤ (D S G).componentSize w} := by
    refine (Indep_iff _ _ _).1 (indep_blockSigma_of_disjoint
      (iIndepFun_mem_edgeSet_binomialRandom p) measurable_mem_edgeSet_apply
      (disjoint_compl_right (a := {e : Sym2 V | ∃ x ∈ e, x ∈ S}))) _ _
      (measurableSet_blockSigma_of_determined (Set.toFinite _) fun G G' h hG ↦
        setOf_reachable_eq_of_mem_edgeSet_iff (fun e he ↦ iff_of_eq (h e he)) hG)
      (measurableSet_blockSigma_of_determined (Set.toFinite _) fun G G' h hG ↦ ?_)
    have hD : D S G = D S G' := by
      ext a b
      simp only [D, deleteEdges_adj]
      exact and_congr_left fun hab ↦ iff_of_eq (h s(a, b) hab)
    rwa [Set.mem_ofPred_eq, ← hD]
  calc G(V, p) {G | k ≤ G.componentSize v ∧ l ≤ G.componentSize w ∧ ¬ G.Reachable v w}
      ≤ G(V, p) (⋃ S ∈ F, C ⁻¹' {S} ∩ {G | l ≤ (D S G).componentSize w}) := by
        refine measure_mono fun G ⟨hv, hw, hvw⟩ ↦ Set.mem_iUnion₂.2 ⟨C G, ?_, rfl, ?_⟩
        · exact mem_filter_univ _ |>.2 ⟨by rwa [← componentSize_eq_ncard], hvw⟩
        · exact hw.trans_eq (componentSize_deleteEdges_of_not_reachable hvw).symm
    _ ≤ ∑ S ∈ F, G(V, p) (C ⁻¹' {S}) * G(V, p) {G | l ≤ (D S G).componentSize w} := by
        simpa only [hind] using measure_biUnion_finset_le (μ := G(V, p)) F
          fun S ↦ C ⁻¹' {S} ∩ {G | l ≤ (D S G).componentSize w}
    _ ≤ ∑ S ∈ F, G(V, p) (C ⁻¹' {S}) * G(V, p) {G | l ≤ G.componentSize w} := by
        gcongr with S _ G
        exact componentSize_mono (deleteEdges_le _) w
    _ = G(V, p) (C ⁻¹' F) * G(V, p) {G | l ≤ G.componentSize w} := by
        rw [← sum_mul, sum_measure_preimage_singleton _ fun _ _ ↦ .of_discrete]
    _ ≤ _ := by
        gcongr
        intro G hG
        simpa [componentSize_eq_ncard] using ((mem_filter_univ _).1 hG).1

/-- **The component sizes of `G(V, p)` are identically distributed.** The sizes of the components
of any two vertices have the same law. -/
theorem identDistrib_componentSize_binomialRandom [Finite V] (v w : V) :
    IdentDistrib (fun G ↦ G.componentSize v) (fun G ↦ G.componentSize w) G(V, p) G(V, p) := by
  classical
  refine ⟨Measurable.of_discrete.aemeasurable, Measurable.of_discrete.aemeasurable, ?_⟩
  conv_rhs => rw [← binomialRandom_map_map_equiv p (Equiv.swap v w)]
  rw [Measure.map_map .of_discrete .of_discrete]
  congr 1
  ext G
  simpa using ((Iso.map (Equiv.swap v w) G).componentSize_eq v).symm

variable [Fintype V]

/-- The number of vertices in components with at least `k` vertices, as a sum of indicators. -/
private theorem natCast_card_le_componentSize_eq_sum (k : ℕ) (G : SimpleGraph V) :
    (#{w | k ≤ G.componentSize w} : ℝ) =
      ∑ w, {G : SimpleGraph V | k ≤ G.componentSize w}.indicator (1 : SimpleGraph V → ℝ) G := by
  simp [Set.indicator_apply, Finset.sum_boole]

/-- **The mean number of vertices in components of given sizes.** On `n` vertices, the mean number
of vertices of `G(V, p)` in components whose size lies in `s` is `n` times the probability that the
size of the component of a given vertex `v` lies in `s`. -/
theorem integral_card_componentSize_mem (v : V) (s : Set ℕ) [DecidablePred (· ∈ s)] :
    ∫ G, (#{w | G.componentSize w ∈ s} : ℝ) ∂G(V, p) =
      Fintype.card V * G(V, p).real {G | G.componentSize v ∈ s} := by
  have h (w : V) : G(V, p).real {G | G.componentSize w ∈ s} =
      G(V, p).real {G | G.componentSize v ∈ s} :=
    congrArg ENNReal.toReal
      ((identDistrib_componentSize_binomialRandom p w v).measure_mem_eq .of_discrete)
  have hsum := integral_finsetSum_indicator_one G(V, p) univ
    (A := fun w ↦ {G : SimpleGraph V | G.componentSize w ∈ s}) fun _ _ ↦ .of_discrete
  simpa [Set.indicator_apply, Finset.sum_boole, h] using hsum

/-- **The mean number of vertices in large components.** On `n` vertices, the mean number of
vertices of `G(V, p)` in components with at least `k` vertices is `n` times the probability that
the component of a given vertex `v` has at least `k` vertices. -/
theorem integral_card_le_componentSize (v : V) (k : ℕ) :
    ∫ G, (#{w | k ≤ G.componentSize w} : ℝ) ∂G(V, p) =
      Fintype.card V * G(V, p).real {G | k ≤ G.componentSize v} :=
  integral_card_componentSize_mem p v (Set.Ici k)

/-- **The variance of the number of vertices in large components.** On `n` vertices, the number of
vertices of `G(V, p)` in components with at least `k` vertices has variance at most
`n E[|C(v)|; |C(v)| ≥ k]`, where `|C(v)|` is the size of the component of a given vertex `v`. -/
theorem variance_card_le_componentSize_le (v : V) (k : ℕ) :
    Var[fun G ↦ (#{w | k ≤ G.componentSize w} : ℝ); G(V, p)] ≤
      Fintype.card V *
        ∫ G, (if k ≤ G.componentSize v then (G.componentSize v : ℝ) else 0) ∂G(V, p) := by
  classical
  let A (w : V) : Set (SimpleGraph V) := {G | k ≤ G.componentSize w}
  let R (u w : V) : Set (SimpleGraph V) := {G | k ≤ G.componentSize u ∧ G.Reachable u w}
  -- Only pairs of vertices in the same component contribute to the variance.
  have hcov (u w : V) :
      G(V, p).real (A u ∩ A w) - G(V, p).real (A u) * G(V, p).real (A w) ≤
        G(V, p).real (R u w) := by
    have hneg := ENNReal.toReal_mono (by finiteness)
      (binomialRandom_setOf_le_componentSize_and_not_reachable_le p u w k k)
    rw [ENNReal.toReal_mul] at hneg
    have hsub : A u ∩ A w ⊆ R u w ∪
        {G | k ≤ G.componentSize u ∧ k ≤ G.componentSize w ∧ ¬ G.Reachable u w} :=
      fun G ⟨hu, hw⟩ ↦ (em (G.Reachable u w)).imp (⟨hu, ·⟩) (⟨hu, hw, ·⟩)
    have := (measureReal_mono (μ := G(V, p)) hsub).trans (measureReal_union_le _ _)
    simp only [← measureReal_def] at hneg
    linarith
  -- The vertices in the component of `u` add up to its size.
  have hsum (u : V) : ∑ w, G(V, p).real (R u w) =
      ∫ G, (if k ≤ G.componentSize u then (G.componentSize u : ℝ) else 0) ∂G(V, p) := by
    rw [← integral_finsetSum_indicator_one _ _ fun _ _ ↦ .of_discrete]
    refine integral_congr_ae (ae_of_all _ fun G ↦ ?_)
    by_cases h : k ≤ G.componentSize u
    · have hcard : G.componentSize u = #{w | G.Reachable u w} := by
        simp [componentSize_eq_ncard, Set.ncard_eq_toFinset_card']
      simp [R, Set.indicator_apply, h, ← hcard]
    · simp [R, h]
  have hlaw (u : V) :
      ∫ G, (if k ≤ G.componentSize u then (G.componentSize u : ℝ) else 0) ∂G(V, p) =
        ∫ G, (if k ≤ G.componentSize v then (G.componentSize v : ℝ) else 0) ∂G(V, p) :=
    ((identDistrib_componentSize_binomialRandom p u v).comp
      (u := fun m : ℕ ↦ if k ≤ m then (m : ℝ) else 0) .of_discrete).integral_eq
  simp_rw [natCast_card_le_componentSize_eq_sum]
  rw [variance_fun_sum fun _ ↦ .of_discrete]
  simp_rw [TauCeti.covariance_indicator_one MeasurableSet.of_discrete.nullMeasurableSet
    MeasurableSet.of_discrete.nullMeasurableSet]
  calc _ ≤ ∑ u, ∑ w, G(V, p).real (R u w) :=
        sum_le_sum fun u _ ↦ sum_le_sum fun w _ ↦ hcov u w
    _ = _ := by simp [hsum, hlaw]

end SimpleGraph
