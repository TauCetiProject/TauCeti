/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Combinatorics.SimpleGraph.IsolatedCount
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Isolated vertices of the binomial random graph and their size-bias coupling

This file describes the isolated vertices of the binomial random graph `G(V, p)` through the
graph `G.deleteIncidenceSet v`, obtained from `G` by erasing the edges at a vertex `v`.

The event that `v` is isolated reads only the pairs containing `v`, while
`G.deleteIncidenceSet v` reads only the other pairs, so the two are independent; and on the event
the two graphs agree. Hence, given that `v` is isolated, `G(V, p)` has the law of
`G.deleteIncidenceSet v`. Summing over the vertices, and using that relabelling the vertices
preserves `G(V, p)`, the number `W` of isolated vertices of `G(V, p)` on `n` vertices satisfies
the size-bias identity

  `E[W f(W)] = λ E[f(Wˢ)]`,   `λ = n (1 - p)^(n - 1)`,

for every `f : ℕ → ℝ`, where `Wˢ` is the number of isolated vertices of `G.deleteIncidenceSet v`
for any fixed vertex `v`. When `λ > 0`, this says that `Wˢ` has the size-biased law of `W`;
this is the coupling that bounds the distance of `W` from the normal and Poisson laws.

## Main results

* `SimpleGraph.binomialRandom_restrict_setOf_isIsolated`: restricted to the event that `v` is
  isolated, `G(V, p)` is the probability of that event times the law of `G.deleteIncidenceSet v`;
* `SimpleGraph.binomialRandom_cond_setOf_isIsolated`: the conditional form;
* `SimpleGraph.binomialRandom_real_setOf_isIsolated`: a vertex of `G(V, p)` is isolated with
  probability `(1 - p) ^ (|V| - 1)`;
* `SimpleGraph.integral_isolatedCount`: the mean number of isolated vertices is
  `|V| (1 - p) ^ (|V| - 1)`;
* `SimpleGraph.integral_isolatedCount_mul`: the size-bias identity;
* `SimpleGraph.integral_abs_isolatedCount_add_one_sub`: the mean of `|W + 1 - Wˢ|`, the quantity
  that controls the Poisson approximation by size-bias couplings.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Corollaries 3.16 and 4.12 and Example 3.9.
* L. Goldstein and Y. Rinott, *Multivariate normal approximations by Stein's method and size bias
  couplings*, Journal of Applied Probability 33 (1996), 1–17.
-/

public section

open MeasureTheory Measure ProbabilityTheory unitInterval TauCeti.Probability
open scoped ENNReal Finset

namespace SimpleGraph

variable {V : Type*} (p : I)

/-- The edge indicators of a graph, indexed by the pairs of vertices. -/
private abbrev edgeIndicator (e : Sym2 V) (G : SimpleGraph V) : Prop := e ∈ G.edgeSet

/-- Erasing the edges at `v` gives a graph determined by the pairs not containing `v`. -/
private theorem measurable_blockSigma_deleteIncidenceSet (v : V) :
    Measurable[blockSigma edgeIndicator {e | v ∉ e}]
      fun G : SimpleGraph V ↦ G.deleteIncidenceSet v := by
  refine measurable_iff_adj.2 fun a b ↦ ?_
  simp only [deleteIncidenceSet_adj]
  by_cases hab : a ≠ v ∧ b ≠ v
  · simp only [hab, ne_eq, not_false_eq_true, and_self, and_true, ← mem_edgeSet]
    refine measurable_blockSigma_of_mem (Z := edgeIndicator) (i := s(a, b)) ?_
    simpa [Sym2.mem_iff, eq_comm] using hab
  · simp only [hab, and_false]
    exact measurable_const

section Countable

variable [Countable V]

/-- The event that `v` is isolated is determined by the pairs containing `v`. -/
private theorem measurableSet_blockSigma_setOf_isIsolated (v : V) :
    MeasurableSet[blockSigma edgeIndicator {e | v ∈ e}] {G : SimpleGraph V | G.IsIsolated v} := by
  simp only [IsIsolated, Set.ofPred_forall, ← mem_edgeSet]
  refine MeasurableSet.iInter fun w ↦ ?_
  refine MeasurableSet.compl ((@measurableSet_setOfPred _ (blockSigma edgeIndicator _) _).2 ?_)
  exact measurable_blockSigma_of_mem (Z := edgeIndicator) (Sym2.mem_mk_left v w)

/-- **The law given an isolated vertex.** Restricted to the event that `v` is isolated, the
binomial random graph is the probability of that event times the law of the graph with the edges
at `v` erased. -/
theorem binomialRandom_restrict_setOf_isIsolated (v : V) :
    G(V, p).restrict {G | G.IsIsolated v} =
      G(V, p) {G | G.IsIsolated v} • G(V, p).map fun G ↦ G.deleteIncidenceSet v := by
  have hind := indep_blockSigma_of_disjoint (iIndepFun_mem_edgeSet_binomialRandom p)
    measurable_mem_edgeSet_apply (S := {e : Sym2 V | v ∈ e}) (T := {e | v ∉ e})
    (Set.disjoint_left.2 fun _ h h' ↦ h' h)
  ext S hS
  rw [restrict_apply hS, smul_apply, map_apply (measurable_deleteIncidenceSet v) hS, smul_eq_mul]
  -- On the event that `v` is isolated, erasing the edges at `v` changes nothing.
  have hS' : S ∩ {G | G.IsIsolated v} =
      {G | G.IsIsolated v} ∩ (fun G ↦ G.deleteIncidenceSet v) ⁻¹' S := by
    ext G
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨hG, hv⟩
      exact ⟨hv, by rwa [hv.deleteIncidenceSet_eq]⟩
    · rintro ⟨hv, hG⟩
      exact ⟨by rwa [hv.deleteIncidenceSet_eq] at hG, hv⟩
  rw [hS']
  exact (Indep_iff _ _ _).1 hind _ _ (measurableSet_blockSigma_setOf_isIsolated v)
    (measurable_blockSigma_deleteIncidenceSet v hS)

/-- **The law given an isolated vertex.** Given that `v` is isolated, an event of positive
probability, the binomial random graph has the law of the graph with the edges at `v` erased. -/
theorem binomialRandom_cond_setOf_isIsolated {v : V} (hv : G(V, p) {G | G.IsIsolated v} ≠ 0) :
    G(V, p)[|{G | G.IsIsolated v}] = G(V, p).map fun G ↦ G.deleteIncidenceSet v := by
  rw [ProbabilityTheory.cond, binomialRandom_restrict_setOf_isIsolated, smul_smul,
    ENNReal.inv_mul_cancel hv (measure_ne_top _ _), one_smul]

end Countable

section Fintype

variable [Fintype V]

/-- A vertex of `G(V, p)` is isolated with probability `(1 - p) ^ (|V| - 1)`. -/
theorem binomialRandom_real_setOf_isIsolated (v : V) :
    G(V, p).real {G | G.IsIsolated v} = (1 - p : ℝ) ^ (Fintype.card V - 1) := by
  classical
  set B : Finset (Sym2 V) := (Finset.univ.erase v).image fun w ↦ s(v, w)
  have hB : (B : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
    simpa [eq_comm] using (Finset.mem_erase.1 hw).1
  have hcard : #B = Fintype.card V - 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ Sym2.congr_right.1 h,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hset : {G : SimpleGraph V | G.IsIsolated v} =
      {G | ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet ∧
        Disjoint (B : Set (Sym2 V)) G.edgeSet} := by
    ext G
    simp only [Set.mem_ofPred_eq, Finset.coe_empty, Set.empty_subset, true_and, IsIsolated,
      Set.disjoint_left, Finset.mem_coe]
    constructor
    · intro h e he
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 he
      exact h w
    · intro h w hw
      refine h (Finset.mem_image.2 ⟨w, Finset.mem_erase.2 ⟨?_, Finset.mem_univ w⟩, rfl⟩) hw
      rintro rfl
      exact G.irrefl hw
  rw [hset, binomialRandom_real_setOf_subset_and_disjoint_edgeSet p (by simp) hB
    (Finset.disjoint_empty_left B), hcard, Finset.card_empty, pow_zero, one_mul]

/-- The expectation of a function of `G(V, p)` over the event that `v` is isolated is the
probability of that event times the expectation of the function of the graph with the edges at `v`
erased. -/
theorem integral_indicator_setOf_isIsolated (v : V) (g : SimpleGraph V → ℝ) :
    ∫ G, {H : SimpleGraph V | H.IsIsolated v}.indicator g G ∂G(V, p) =
      (1 - p : ℝ) ^ (Fintype.card V - 1) * ∫ G, g (G.deleteIncidenceSet v) ∂G(V, p) := by
  rw [integral_indicator (measurableSet_setOf_isIsolated v),
    binomialRandom_restrict_setOf_isIsolated, integral_smul_measure,
    integral_map (measurable_deleteIncidenceSet v).aemeasurable
      (measurable_of_finite g).aestronglyMeasurable,
    ← measureReal_def, binomialRandom_real_setOf_isIsolated, smul_eq_mul]

omit [Fintype V] in
/-- Relabelling the vertices along a bijection preserves the law of `G(V, p)`, so it preserves
expectations. -/
private theorem integral_comp_comap_equiv [Finite V] (e : V ≃ V) (g : SimpleGraph V → ℝ) :
    ∫ G, g (G.comap e) ∂G(V, p) = ∫ G, g G ∂G(V, p) := by
  conv_rhs => rw [← binomialRandom_map_comap p e.toEmbedding]
  rw [integral_map (measurable_comap _).aemeasurable (measurable_of_finite g).aestronglyMeasurable]
  simp

/-- The law of the number of isolated vertices after erasing the edges at a vertex does not
depend on the vertex. -/
private theorem integral_isolatedCount_deleteIncidenceSet_eq (f : ℕ → ℝ) (v w : V) :
    ∫ G, f (G.deleteIncidenceSet w).isolatedCount ∂G(V, p) =
      ∫ G, f (G.deleteIncidenceSet v).isolatedCount ∂G(V, p) := by
  classical
  rw [← integral_comp_comap_equiv p (Equiv.swap v w)]
  simp [deleteIncidenceSet_comap_equiv]

/-- The mean number of isolated vertices of `G(V, p)` is `|V| (1 - p) ^ (|V| - 1)`. -/
theorem integral_isolatedCount :
    ∫ G, (G.isolatedCount : ℝ) ∂G(V, p) =
      Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1) := by
  simp_rw [isolatedCount_eq_sum_indicator]
  rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
  simp [integral_indicator_one (measurableSet_setOf_isIsolated _),
    binomialRandom_real_setOf_isIsolated]

/-- **The size-bias coupling of the isolated-vertex count.** For the number `W` of isolated
vertices of `G(V, p)`, every `f : ℕ → ℝ` and every vertex `v`,
`E[W f(W)] = λ E[f(Wˢ)]`, where `λ = |V| (1 - p) ^ (|V| - 1)` is the mean of `W` and `Wˢ` is the
number of isolated vertices of the graph with the edges at `v` erased. -/
theorem integral_isolatedCount_mul (f : ℕ → ℝ) (v : V) :
    ∫ G, (G.isolatedCount : ℝ) * f G.isolatedCount ∂G(V, p) =
      Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1) *
        ∫ G, f (G.deleteIncidenceSet v).isolatedCount ∂G(V, p) := by
  have h : ∀ G : SimpleGraph V, (G.isolatedCount : ℝ) * f G.isolatedCount =
      ∑ w, {H : SimpleGraph V | H.IsIsolated w}.indicator (fun H ↦ f H.isolatedCount) G := by
    intro G
    rw [isolatedCount_eq_sum_indicator, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : G.IsIsolated w <;> simp [hw]
  simp_rw [h]
  rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
  simp_rw [integral_indicator_setOf_isIsolated,
    integral_isolatedCount_deleteIncidenceSet_eq p f v]
  simp [mul_assoc]

/-- A vertex `w ≠ v` of `G(V, p)` has `v` as its only neighbour with probability
`p (1 - p) ^ (|V| - 2)`. -/
theorem binomialRandom_real_setOf_neighborSet_eq_singleton {v w : V} (hwv : w ≠ v) :
    G(V, p).real {G | G.neighborSet w = {v}} = p * (1 - p : ℝ) ^ (Fintype.card V - 2) := by
  classical
  set B : Finset (Sym2 V) := ((Finset.univ.erase w).erase v).image fun u ↦ s(w, u)
  have hA : (({s(w, v)} : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by simpa using hwv
  have hB : (B : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
    intro e he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
    simpa [eq_comm] using (Finset.mem_erase.1 (Finset.mem_erase.1 hu).2).1
  have hAB : Disjoint {s(w, v)} B := by
    refine Finset.disjoint_singleton_left.2 fun h ↦ ?_
    obtain ⟨u, hu, huv⟩ := Finset.mem_image.1 h
    exact (Finset.mem_erase.1 hu).1 (Sym2.congr_right.1 huv)
  have hcard : #B = Fintype.card V - 2 := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ Sym2.congr_right.1 h,
      Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hwv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Nat.sub_sub]
  have hset : {G : SimpleGraph V | G.neighborSet w = {v}} =
      {G | (({s(w, v)} : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet ∧
        Disjoint (B : Set (Sym2 V)) G.edgeSet} := by
    ext G
    simp only [Set.mem_ofPred_eq, Finset.coe_singleton, Set.singleton_subset_iff, mem_edgeSet,
      Set.disjoint_left, Finset.mem_coe, Set.ext_iff, mem_neighborSet, Set.mem_singleton_iff]
    constructor
    · intro h
      refine ⟨(h v).2 rfl, fun e he ↦ ?_⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 he
      exact fun hwu ↦ (Finset.mem_erase.1 hu).1 ((h u).1 hwu)
    · rintro ⟨hv, hB⟩ u
      refine ⟨fun hwu ↦ by_contra fun huv ↦ hB (Finset.mem_image.2 ⟨u, Finset.mem_erase.2
        ⟨huv, Finset.mem_erase.2 ⟨fun huw ↦ G.irrefl (huw ▸ hwu), Finset.mem_univ u⟩⟩, rfl⟩) hwu,
        fun huv ↦ huv ▸ hv⟩
  rw [hset, binomialRandom_real_setOf_subset_and_disjoint_edgeSet p hA hB hAB, hcard,
    Finset.card_singleton, pow_one]

/-- **The difference of the size-bias coupling.** For the number `W` of isolated vertices of
`G(V, p)` and the number `Wˢ` of isolated vertices of the graph with the edges at `v` erased,
`E|W + 1 - Wˢ| = (1 - p) ^ (|V| - 1) + (|V| - 1) p (1 - p) ^ (|V| - 2)`: the difference
`|W + 1 - Wˢ|` is the indicator that `v` is isolated plus the number of vertices whose only
neighbour is `v`. -/
theorem integral_abs_isolatedCount_add_one_sub (v : V) :
    ∫ G, |(G.isolatedCount : ℝ) + 1 - (G.deleteIncidenceSet v).isolatedCount| ∂G(V, p) =
      (1 - p : ℝ) ^ (Fintype.card V - 1) +
        ((Fintype.card V : ℝ) - 1) * p * (1 - p) ^ (Fintype.card V - 2) := by
  classical
  have hpt : ∀ G : SimpleGraph V,
      |(G.isolatedCount : ℝ) + 1 - (G.deleteIncidenceSet v).isolatedCount| =
        {H : SimpleGraph V | H.IsIsolated v}.indicator 1 G +
          ∑ w, {H : SimpleGraph V | H.neighborSet w = {v}}.indicator 1 G := by
    intro G
    have h := G.isolatedCount_deleteIncidenceSet_add_indicator v (R := ℝ)
    rw [show (G.isolatedCount : ℝ) + 1 - (G.deleteIncidenceSet v).isolatedCount =
      {H : SimpleGraph V | H.IsIsolated v}.indicator 1 G -
        ∑ w, {H : SimpleGraph V | H.neighborSet w = {v}}.indicator 1 G by linarith]
    by_cases hv : G.IsIsolated v
    · simp [hv, hv.neighborSet_ne_singleton]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hv, ite_false, zero_sub, abs_neg,
        zero_add]
      exact abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> simp)
  have hmeas : ∀ w, MeasurableSet {G : SimpleGraph V | G.neighborSet w = {v}} :=
    fun _ ↦ (Set.toFinite _).measurableSet
  simp_rw [hpt]
  rw [integral_add .of_finite .of_finite, integral_finsetSum _ fun _ _ ↦ .of_finite,
    integral_indicator_one (measurableSet_setOf_isIsolated v), binomialRandom_real_setOf_isIsolated]
  simp_rw [integral_indicator_one (hmeas _)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    Finset.sum_congr rfl fun w hw ↦ binomialRandom_real_setOf_neighborSet_eq_singleton p
      (Finset.mem_erase.1 hw).1,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨v⟩)]
  have hv : {G : SimpleGraph V | G.neighborSet v = {v}} = ∅ :=
    Set.eq_empty_of_forall_notMem fun G ↦ G.neighborSet_ne_singleton_self v
  simp [hv, mul_assoc]

end Fintype

end SimpleGraph
