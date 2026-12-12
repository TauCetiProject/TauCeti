/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.LovaszLocalLemma.VariableModel

/-!
# Two-colourings of hypergraphs with few overlapping edges

If every edge of a finite hypergraph `H` has at least `k` vertices, every edge meets at most `d`
other edges, and `Real.exp 1 * (d + 1) * 2 ≤ 2 ^ k`, then some two-colouring of the vertices
leaves no edge monochromatic, that is, `H` has property B.

## Main results

* `Finset.exists_two_colouring_of_card_nbhd_le`: the two-colouring of a hypergraph with few
  overlapping edges.

## References

* Y. Zhao, *Probabilistic Methods in Combinatorics*, MIT 18.226 lecture notes (2022),
  Theorem 6.2.1, p. 83.
* R. A. Moser and G. Tardos, *A constructive proof of the general Lovász local lemma*, J. ACM 57
  (2010), §1, p. 2.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti

open Finset

/-- In the variable model whose variables are the vertices in `U` and whose events are the edges
of `H`, an edge `e` shares a variable with at most as many edges as it meets. -/
private lemma card_dependencyNbhd_subtype_le {V : Type*} [DecidableEq V] (H : Finset (Finset V))
    (U : Finset V) (e : H) :
    #(dependencyNbhd (fun e : H ↦ (e : Finset V).subtype (· ∈ U)) e) ≤
      #{f ∈ H | f ≠ (e : Finset V) ∧ ¬Disjoint (e : Finset V) f} := by
  refine card_le_card_of_injOn Subtype.val (fun f hf ↦ ?_) Subtype.val_injective.injOn
  rw [mem_coe, mem_dependencyNbhd] at hf
  rw [mem_coe, mem_filter]
  refine ⟨f.property, Subtype.coe_injective.ne hf.1, fun hef ↦ hf.2 ?_⟩
  exact disjoint_left.2 fun u hue huf ↦
    disjoint_left.1 hef (mem_subtype.1 hue) (mem_subtype.1 huf)

end TauCeti

namespace Finset

/-- **Property B under a local condition.** If every edge of a finite hypergraph `H` has at least
`k` vertices, every edge meets at most `d` other edges, and `Real.exp 1 * (d + 1) * 2 ≤ 2 ^ k`,
then some two-colouring `c` of the vertices takes both values on every edge. -/
theorem exists_two_colouring_of_card_nbhd_le {V : Type*} [DecidableEq V]
    (H : Finset (Finset V)) (k d : ℕ) (hk : ∀ e ∈ H, k ≤ #e)
    (hd : ∀ e ∈ H, #{f ∈ H | f ≠ e ∧ ¬Disjoint e f} ≤ d)
    (h : Real.exp 1 * (d + 1) * 2 ≤ 2 ^ k) :
    ∃ c : V → Bool, ∀ e ∈ H, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v := by
  classical
  -- Independent fair coins on the vertices that lie in some edge; the edge `e` as a set of
  -- coordinates, and the event that it is monochromatic.
  set U : Finset V := H.biUnion id with hU_def
  set μ : Measure (U → Bool) := Measure.pi fun _ ↦ uniformOn Set.univ with hμ_def
  set vbl : H → Finset U := fun e ↦ (e : Finset V).subtype (· ∈ U) with hvbl_def
  set A : H → Set (U → Bool) := fun e ↦ {ω | ∀ u v : vbl e, ω u = ω v} with hA_def
  have hmem (e : H) (u : U) : u ∈ vbl e ↔ (u : V) ∈ (e : Finset V) := by
    rw [hvbl_def, mem_subtype]
  have hAσ (e : H) :
      MeasurableSet[blockSigma (fun u (ω : U → Bool) ↦ ω u) (vbl e : Set U)] (A e) := by
    rw [blockSigma_coe_eq_comap_finset_restrict]
    refine MeasurableSpace.measurableSet_comap.2
      ⟨{r | ∀ u v : vbl e, r u = r v}, (Set.toFinite _).measurableSet, ?_⟩
    ext ω
    simp [hA_def]
  -- An edge with `m ≥ k` vertices is monochromatic with probability `2 * 2⁻¹ ^ m ≤ 2 / 2 ^ k`.
  have hp (e : H) : μ.real (A e) ≤ 2 / 2 ^ k := by
    have hcard : #(vbl e) = #(e : Finset V) := by
      rw [hvbl_def, card_subtype, filter_true_of_mem fun v hv ↦ ?_]
      rw [hU_def, mem_biUnion]
      exact ⟨e, e.property, by rwa [id_eq]⟩
    calc μ.real (A e) ≤ 2 * (2⁻¹ : ℝ) ^ #(vbl e) := by
          simpa only [hμ_def, hA_def] using
            measureReal_pi_uniformOn_univ_bool_setOf_forall_eq_le (vbl e)
      _ ≤ 2 * (2⁻¹ : ℝ) ^ k := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by rw [hcard]; exact hk e e.property))
          zero_le_two
      _ = 2 / 2 ^ k := by rw [inv_pow, div_eq_mul_inv]
  -- An edge shares a coordinate with at most `d` other edges.
  have hdeg (e : H) : #(dependencyNbhd vbl e) ≤ d := by
    rw [hvbl_def]
    exact (TauCeti.card_dependencyNbhd_subtype_le H U e).trans (hd e e.property)
  -- The symmetric local lemma gives a colouring of `U` under which no edge is monochromatic.
  have hΓ : IsDependencyDigraph μ A (dependencyNbhd vbl) := by
    rw [hμ_def]; exact isDependencyDigraph_dependencyNbhd_pi hAσ
  have : IsProbabilityMeasure μ := by rw [hμ_def]; infer_instance
  have hpos := measure_iInter_compl_pos_of_isDependencyDigraph
    (fun e ↦ blockSigma_le _ (fun u _ ↦ measurable_pi_apply u) _ (hAσ e)) hΓ hdeg hp (by
      rw [show Real.exp 1 * (2 / 2 ^ k) * (d + 1) = Real.exp 1 * (d + 1) * 2 / 2 ^ k by ring,
        div_le_one (by positivity)]
      exact h)
  obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero hpos.ne'
  refine ⟨fun v ↦ if hv : v ∈ U then ω ⟨v, hv⟩ else false, fun e he ↦ ?_⟩
  have hne := Set.mem_compl_iff _ _ |>.1 (Set.mem_iInter.1 hω ⟨e, he⟩)
  simp only [hA_def, Set.mem_ofPred_eq, not_forall] at hne
  obtain ⟨u, v, huv⟩ := hne
  refine ⟨u, by simpa using (hmem _ u).1 u.property, v, by simpa using (hmem _ v).1 v.property, ?_⟩
  simpa using huv

end Finset
