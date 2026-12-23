/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Extinction
public import TauCeti.Probability.GaltonWatson.Tree
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Independence.IdenticallyDistributed

/-!
# The generation sizes of the Bienaymé–Galton–Watson tree

Let `ν` be an offspring law. The Bienaymé–Galton–Watson (BGW) tree of law
`MeasureTheory.Measure.bgwLaw ν` has a random number `Z n` of vertices at depth `n`. This file
proves that `n ↦ Z n` is the BGW process with offspring law `ν`, that is, the Markov chain on `ℕ`
started at `1` whose step from `j` is the law of a sum of `j` independent offspring numbers. Every
result on that process therefore applies to the tree.

The first consequence is the probability that the tree is finite. A locally finite tree is finite
exactly when some generation is empty, so this probability is the extinction probability of the
process: the least fixed point in `[0, 1]` of the generating function of `ν`.

## Main statements

* `MeasureTheory.Measure.bgwLaw_setOf_truncate_eq_and_generationSize_succ_mem`: given that the
  truncation of the tree at height `n` is `t`, the size of generation `n + 1` has the law of a sum
  of `Z_n(t)` independent offspring numbers.
* `MeasureTheory.Measure.bgwLaw_setOf_truncate_mem_and_generationSize_succ_mem`: the integrated
  form of this transition law, on any event determined by the truncation at height `n`.
* `MeasureTheory.Measure.isGaltonWatson_generationSize`: under `bgwLaw ν`, the generation sizes
  are a BGW process with offspring law `ν`.
* `MeasureTheory.Measure.bgwLaw_generationSize_ne_zero_eq_zero_iff`: generation `n` is almost
  surely empty exactly when `n ≠ 0` and the offspring mean is `0`.
* `MeasureTheory.Measure.cond_generationSize_ne_zero_bgwLaw_eq_self`: conditioning on survival up to
  generation `n` has no effect when every individual has a child.
* `MeasureTheory.Measure.bgwLaw_isFinite`: the BGW tree is finite with probability
  `ν.extinctionProb`.
* `MeasureTheory.Measure.ae_isFinite_bgwLaw_iff`: the BGW tree is almost surely finite exactly
  when the offspring mean is at most `1` and `ν` is not the point mass at `1`.

## References

* J. Neveu, *Arbres et processus de Galton–Watson*, Ann. Inst. H. Poincaré Probab. Statist. 22
  (1986), 199–207, §3, Proposition, p. 202.
* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), Proposition 1.3,
  p. 251.
* R. Abraham, J.-F. Delmas, *An introduction to Galton–Watson trees and their local limits*,
  arXiv:1506.05571, Lemma 2.3, p. 6.
* I. Kortchemski, *random-trees-lean* v1.0.1, `BGW/LocallyFinite/GenerationProcess.lean`, an
  earlier formalization of the conditional law of the next generation given the previous ones.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace MeasureTheory.Measure

open TauCeti TauCeti.LocallyFiniteTree

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

/-- Given that the truncation of the BGW tree at height `n` is `t`, the size of generation `n + 1`
has the law of a sum of `Z_n(t)` independent offspring numbers, where `Z_n(t)` is the number of
vertices of `t` at depth `n`. The conditional probability is written as a product, so the statement
also holds for the trees `t` which are not a possible truncation. -/
theorem bgwLaw_setOf_truncate_eq_and_generationSize_succ_mem (n : ℕ) (t : PlaneTree Unit)
    (s : Set ℕ) :
    bgwLaw ν {T : LocallyFiniteTree | T.truncate n = t ∧ T.generationSize (n + 1) ∈ s} =
      bgwLaw ν {T : LocallyFiniteTree | T.truncate n = t} * ν.gwKernel (t.generationSize n) s := by
  by_cases ht : t.height ≤ n
  swap
  · have h (T : LocallyFiniteTree) : T.truncate n ≠ t := fun h ↦ ht (h ▸ height_truncate_le n T)
    simp [h]
  -- The truncation reads the offspring numbers at the vertices `V` of depth less than `n`, and
  -- the next generation those at the vertices `G` of depth `n`.
  set V := t.vertices.toFinset.filter (·.length < n) with hV
  set G := t.vertices.toFinset.filter (·.length = n) with hG
  have hVG : Disjoint V G := Finset.disjoint_filter.2 fun _ _ h h' ↦ h.ne h'
  have hcard : G.card = t.generationSize n := by
    rw [hG, t.nodup_vertices.card_eq_countP, PlaneTree.generationSize_eq_countP]
  let S : (List ℕ → ℕ) → ℕ := fun d ↦ ∑ u ∈ G, d u
  have hiid := ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := List ℕ)
  have hlaw : HasLaw S (ν.gwKernel (t.generationSize n)) (infinitePi fun _ : List ℕ ↦ ν) := by
    rw [gwKernel_apply, ← hcard]
    simpa only [Finset.sum_fn] using
      hiid.iIndepFun.hasLaw_finset_sum_convolutionPower hiid.hasLaw G
  have hVS : IndepFun (fun (d : List ℕ → ℕ) (u : V) ↦ d u) S (infinitePi fun _ : List ℕ ↦ ν) := by
    simpa only [Function.comp_def, id_eq, Finset.sum_coe_sort G] using
      (hiid.iIndepFun.indepFun_finset V G hVG hiid.measurable).comp measurable_id
        (ψ := fun x : G → ℕ ↦ ∑ u, x u) (by fun_prop)
  have htrunc : prune ⁻¹' {T : LocallyFiniteTree | T.truncate n = t} =
      (fun (d : List ℕ → ℕ) (u : V) ↦ d u) ⁻¹' {x | ∀ u : V, x u = t.degreeAt u} := by
    ext d
    simp [truncate_prune_eq_iff, ht, hV]
  have hboth : prune ⁻¹' {T | T.truncate n = t ∧ T.generationSize (n + 1) ∈ s} =
      prune ⁻¹' {T : LocallyFiniteTree | T.truncate n = t} ∩ S ⁻¹' s := by
    ext d
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact and_congr_right fun hd ↦ by rw [generationSize_succ_prune hd]
  have hmeas : MeasurableSet {T : LocallyFiniteTree | T.truncate n = t} :=
    measurableSet_setOf_truncate_eq n t
  have hmeas' : MeasurableSet {T : LocallyFiniteTree |
      T.truncate n = t ∧ T.generationSize (n + 1) ∈ s} :=
    hmeas.inter (measurable_generationSize (n + 1) .of_discrete)
  rw [bgwLaw_def, map_apply measurable_prune hmeas, map_apply measurable_prune hmeas', hboth,
    ← hlaw.map_eq, map_apply_of_aemeasurable hlaw.aemeasurable .of_discrete, htrunc]
  exact hVS.measure_inter_preimage_eq_mul _ _ .of_discrete .of_discrete

/-- The Markov property of the generation sizes, in integrated form: on an event determined by the
truncation at height `n`, the size of generation `n + 1` is drawn from the kernel `ν.gwKernel` at
the size of generation `n`. -/
theorem bgwLaw_setOf_truncate_mem_and_generationSize_succ_mem (n : ℕ)
    (A : Set (PlaneTree Unit)) (s : Set ℕ) :
    bgwLaw ν (truncate n ⁻¹' A ∩ (fun T ↦ T.generationSize (n + 1)) ⁻¹' s) =
      ∫⁻ T in truncate n ⁻¹' A, ν.gwKernel (T.generationSize n) s ∂bgwLaw ν := by
  have hfib (t : PlaneTree Unit) : MeasurableSet (truncate n ⁻¹' {t}) :=
    measurableSet_setOf_truncate_eq n t
  have hdisj := A.pairwiseDisjoint_fiber (truncate n)
  rw [← Set.biUnion_preimage_singleton, lintegral_biUnion A.to_countable (fun t _ ↦ hfib t) hdisj,
    Set.iUnion₂_inter, measure_biUnion A.to_countable
      (hdisj.mono_on fun _ _ ↦ Set.inter_subset_left)
      fun t _ ↦ (hfib t).inter (measurable_generationSize _ .of_discrete)]
  refine tsum_congr fun t ↦ ?_
  have hconst : ∀ T ∈ {T : LocallyFiniteTree | T.truncate n = t},
      ν.gwKernel (T.generationSize n) s = ν.gwKernel ((t : PlaneTree Unit).generationSize n) s := by
    intro T hT
    rw [← hT, generationSize_truncate, ite_eq_left le_rfl]
  rw [setLIntegral_congr_fun (hfib t) hconst, setLIntegral_const, mul_comm]
  exact bgwLaw_setOf_truncate_eq_and_generationSize_succ_mem ν n t s

/-- Under the law of the BGW tree with offspring law `ν`, the generation sizes `n ↦ Z n` are a BGW
process with offspring law `ν`. -/
theorem isGaltonWatson_generationSize :
    IsGaltonWatson ν (fun (n : ℕ) (T : LocallyFiniteTree) ↦ T.generationSize n) (bgwLaw ν) := by
  rw [isGaltonWatson_iff,
    hasLaw_markovChainLaw_iff _ _ fun n ↦ (measurable_generationSize n).aemeasurable]
  refine ⟨by simp, fun n ↦ ?_⟩
  have hpre : Measurable fun (T : LocallyFiniteTree) (i : Fin (n + 1)) ↦ T.generationSize i :=
    measurable_pi_iff.2 fun i ↦ measurable_generationSize i
  refine Measure.ext_prod fun {A C} hA hC ↦ ?_
  -- The sizes of the generations up to `n` are read off the truncation at height `n`.
  have hhist : (fun (T : LocallyFiniteTree) (i : Fin (n + 1)) ↦ T.generationSize i) ⁻¹' A =
      truncate n ⁻¹' {t | (fun i : Fin (n + 1) ↦ t.generationSize i) ∈ A} := by
    ext T
    simp [generationSize_truncate, Fin.is_le]
  rw [prefixLaw_compProd_apply_prod _ measurable_generationSize n hA hC,
    map_apply (hpre.prodMk (measurable_generationSize (n + 1))) (hA.prod hC),
    Set.mk_preimage_prod, hhist, bgwLaw_setOf_truncate_mem_and_generationSize_succ_mem]

/-- The BGW tree has probability zero of reaching generation `n` exactly when `n ≠ 0` and the
offspring mean is zero. -/
theorem bgwLaw_generationSize_ne_zero_eq_zero_iff {n : ℕ} :
    bgwLaw ν {T : LocallyFiniteTree | T.generationSize n ≠ 0} = 0 ↔
      n ≠ 0 ∧ ν.offspringMean = 0 := by
  simpa only [Nat.pos_iff_ne_zero] using
    (isGaltonWatson_generationSize ν).measure_pos_eq_zero_iff (n := n)

variable {ν} in
/-- If every individual has at least one child, the BGW tree survives almost surely, and
conditioning on survival has no effect. -/
theorem cond_generationSize_ne_zero_bgwLaw_eq_self (h0 : ν {0} = 0) (n : ℕ) :
    (bgwLaw ν)[|{T : LocallyFiniteTree | T.generationSize n ≠ 0}] = bgwLaw ν := by
  have hpgf : pgf id ν 0 = 0 := by simp [pgf_zero, measureReal_def, h0]
  have h : (bgwLaw ν).real {T : LocallyFiniteTree | T.generationSize n = 0} = 0 := by
    rw [(isGaltonWatson_generationSize ν).measureReal_eq_zero, Function.iterate_fixed hpgf]
  have hae : {T : LocallyFiniteTree | T.generationSize n ≠ 0} =ᵐ[bgwLaw ν] Set.univ :=
    Filter.eventuallyEqSet_univ.2 (measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 h))
  rw [cond_congr_ae hae, cond_univ]

/-- The BGW tree with offspring law `ν` is finite with the extinction probability of `ν`, the least
fixed point in `[0, 1]` of the generating function of `ν`
(`MeasureTheory.Measure.isLeast_extinctionProb`). -/
theorem bgwLaw_isFinite :
    (bgwLaw ν).real {T : LocallyFiniteTree | T.IsFinite} = ν.extinctionProb := by
  simp only [isFinite_iff_exists_generationSize_eq_zero]
  exact (isGaltonWatson_generationSize ν).measureReal_exists_eq_zero

/-- **Extinction criterion for the BGW tree.** The tree is almost surely finite exactly when the
offspring mean is at most `1` and the offspring law is not the point mass at `1`, whose tree is an
infinite path. -/
theorem ae_isFinite_bgwLaw_iff :
    (∀ᵐ T ∂bgwLaw ν, T.IsFinite) ↔ ν.offspringMean ≤ 1 ∧ ν {1} ≠ 1 := by
  rw [← extinctionProb_eq_one_iff, ← bgwLaw_isFinite, measureReal_def,
    ENNReal.toReal_eq_one_iff,
    ae_iff_prob_eq_one (measurableSet_setOfPred.1 measurableSet_setOf_isFinite)]

end MeasureTheory.Measure
