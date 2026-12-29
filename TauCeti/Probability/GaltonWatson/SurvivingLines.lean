/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.KeptSubtree
public import TauCeti.Probability.GaltonWatson.Extinction
public import TauCeti.Probability.GaltonWatson.Thinning
public import TauCeti.Probability.GaltonWatson.Tree
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Data.ENat.BigOperators
import TauCeti.Combinatorics.Tree.Plane.LocalTopology
import TauCeti.MeasureTheory.Constructions.Pi.Filter
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.GaltonWatson.BranchingProperty
import TauCeti.Probability.GaltonWatson.GenerationSize
import TauCeti.Topology.UnitInterval.NNReal

/-!
# The surviving lines of descent of a Bienaymé–Galton–Watson tree

Let `T` be the Bienaymé–Galton–Watson (BGW) tree with offspring law `ν` and extinction probability
`q`. Given that `T` is infinite, the vertices of `T` with infinitely many descendants, renumbered as
a plane tree, form again a BGW tree. Its offspring law is the binomial thinning of `ν` with
retention probability `1 - q`, conditioned to be positive. No moment of `ν` is assumed.

The argument only uses that a tree is infinite exactly when the subtree at some child of its root
is. So it is carried out for any measurable set `A` of trees such that a tree belongs to `A` exactly
when the subtree at some child of its root does. The vertices whose subtree belongs to `A` then form
a BGW tree given `T ∈ A`, and the retention probability is the probability of `A`.

The probabilistic input is the joint law of the subtrees that belong to `A`, among those at the
children of the root: their number is a binomial thinning of `ν`, and given this number they are
independent with the law of `T` conditioned on `A`.

## Main statements

* `MeasureTheory.Measure.bgwLaw_setOf_forall₂_filter_child`: the joint law of the subtrees in a
  measurable set `A` at the children of the root.
* `MeasureTheory.Measure.map_keptTree_cond_bgwLaw`: the tree of the vertices whose subtree lies in
  `A`, given `T ∈ A`.
* `MeasureTheory.Measure.map_keptTree_infinite_cond_bgwLaw`: the tree of the vertices with
  infinitely many descendants, given that `T` is infinite (Lyons–Peres, Proposition 5.28 (i)).

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Proposition 5.28, which assumes `0 < q < 1`.
-/

public section

open ProbabilityTheory TauCeti TauCeti.LocallyFiniteTree TauCeti.Probability unitInterval
open scoped ENNReal

namespace MeasureTheory.Measure

variable (ν : Measure ℕ) {A : Set LocallyFiniteTree} {p : I}

/-- **The subtrees with a given property at the children of the root.** Let `A` be a measurable set
of trees, of probability `p` under the BGW law of `ν`, and let `Ss` be a list of `r` measurable
sets. The probability that exactly `r` of the subtrees at the children of the root belong to `A`,
the `l`-th of them to the `l`-th set of `Ss`, is `thinLaw p ν {r}` times the product of the
conditional probabilities of the sets of `Ss` given `A`. So the number of subtrees in `A` is a
binomial thinning of `ν`, and given this number they are independent with the BGW law conditioned on
`A`. -/
theorem bgwLaw_setOf_forall₂_filter_child [IsProbabilityMeasure ν] [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) (hp : (bgwLaw ν).real A = p) {Ss : List (Set LocallyFiniteTree)}
    (hSs : ∀ S ∈ Ss, MeasurableSet S) :
    bgwLaw ν {T | List.Forall₂ (· ∈ ·)
        ((List.ofFn fun i : Fin T.rootDegree ↦ T.child ((i : ℕ) + 1)).filter (· ∈ A)) Ss} =
      thinLaw p ν {Ss.length} * (Ss.map fun S ↦ (bgwLaw ν)[S | A]).prod := by
  have hpA : bgwLaw ν A = (toNNReal p : ℝ≥0∞) := by
    rw [← ofReal_measureReal, hp, ← coe_toNNReal, ENNReal.ofReal_coe_nnreal]
  have hpAc : bgwLaw ν Aᶜ = (toNNReal (σ p) : ℝ≥0∞) := by
    rw [← ofReal_measureReal, probReal_compl_eq_one_sub hA, hp, coe_toNNReal_symm]
  have hprod : (Ss.map fun S ↦ bgwLaw ν (A ∩ S)).prod =
      (toNNReal p : ℝ≥0∞) ^ Ss.length * (Ss.map fun S ↦ (bgwLaw ν)[S | A]).prod := by
    simp_rw [← cond_mul_eq_inter hA, hpA, mul_comm _ (toNNReal p : ℝ≥0∞)]
    rw [List.prod_map_mul, List.map_const', List.prod_replicate]
  -- sum over the number `k` of children of the root
  rw [← tsum_measure_inter_preimage_singleton measurable_rootDegree, thinLaw_apply,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun k ↦ ?_
  have hset : {T : LocallyFiniteTree | List.Forall₂ (· ∈ ·)
        ((List.ofFn fun i : Fin T.rootDegree ↦ T.child ((i : ℕ) + 1)).filter (· ∈ A)) Ss} ∩
          rootDegree ⁻¹' {k} =
      (fun (T : LocallyFiniteTree) (i : Fin k) ↦ T.child ((i : ℕ) + 1)) ⁻¹'
        {x | List.Forall₂ (· ∈ ·) ((List.ofFn x).filter (· ∈ A)) Ss} ∩ rootDegree ⁻¹' {k} := by
    ext T
    refine and_congr_left ?_
    rintro rfl
    rfl
  rw [hset, measure_preimage_inter_eq_of_map_restrict_eq_smul (by fun_prop)
      (measurableSet_setOf_forall₂_filter_ofFn hA k hSs) (map_restrict_rootDegree_bgwLaw ν k),
    pi_setOf_forall₂_filter_ofFn _ hA, hprod, hpAc, binomial_singleton_eq_toNNReal]
  ring

/-- If membership of a tree in `A` means that the subtree at some child of its root is in `A`, then
a tree is outside `A` exactly when the list of these subtrees is empty. -/
private theorem filter_ofFn_child_eq_nil_iff [DecidablePred (· ∈ A)] {T : LocallyFiniteTree}
    (hT : T ∈ A ↔ ∃ j ∈ Finset.Icc 1 T.rootDegree, T.child j ∈ A) :
    (List.ofFn fun i : Fin T.rootDegree ↦ T.child ((i : ℕ) + 1)).filter (· ∈ A) = [] ↔ T ∉ A := by
  simp only [List.filter_eq_nil_iff, List.forall_mem_ofFn_iff, decide_eq_true_eq, hT, not_exists,
    not_and, Finset.mem_Icc]
  refine ⟨fun h j hj ↦ ?_, fun h i ↦ h _ ⟨by omega, by omega⟩⟩
  simpa [Nat.sub_add_cancel hj.1] using h ⟨j - 1, by omega⟩

/-- If membership of a tree in `A` means that the subtree at some child of its root is in `A`, then
the number of these subtrees is positive with the probability of `A`. -/
private theorem thinLaw_compl_singleton_zero [IsProbabilityMeasure ν] (hA : MeasurableSet A)
    (hchild : ∀ T, T ∈ A ↔ ∃ j ∈ Finset.Icc 1 T.rootDegree, T.child j ∈ A)
    (hp : (bgwLaw ν).real A = p) :
    thinLaw p ν {0}ᶜ = bgwLaw ν A := by
  classical
  have h := bgwLaw_setOf_forall₂_filter_child ν hA hp (Ss := []) (by simp)
  simp only [List.forall₂_nil_right_iff, filter_ofFn_child_eq_nil_iff (hchild _), List.length_nil,
    List.map_nil, List.prod_nil, mul_one] at h
  rw [prob_compl_eq_one_sub (measurableSet_singleton 0), ← h]
  have hc := prob_compl_eq_one_sub (μ := bgwLaw ν) hA.compl
  rw [compl_compl, Set.compl_def] at hc
  exact hc.symm

/-- The subtrees at the children of the root of the tree of the vertices whose subtree is in `A`
are, in order, the trees obtained in the same way from the subtrees in `A` at the children of the
root of `T`. -/
private theorem ofFn_child_keptTree_foldl_child [DecidablePred (· ∈ A)] (T : LocallyFiniteTree) :
    List.ofFn (fun l : Fin (T.keptTree {x | x.foldl child T ∈ A}).rootDegree ↦
        (T.keptTree {x | x.foldl child T ∈ A}).child ((l : ℕ) + 1)) =
      ((List.ofFn fun i : Fin T.rootDegree ↦ T.child ((i : ℕ) + 1)).filter (· ∈ A)).map
        fun U ↦ U.keptTree {x | x.foldl child U ∈ A} := by
  classical
  have hofFn : (List.ofFn fun i : Fin T.rootDegree ↦ T.child ((i : ℕ) + 1)) =
      (List.ofFn fun i : Fin T.rootDegree ↦ (i : ℕ) + 1).map T.child := by
    simp [List.map_ofFn, Function.comp_def]
  rw [ofFn_child_keptTree, keptChildren_nil_eq_filter_ofFn, hofFn, List.filter_map,
    List.map_map]
  exact congrArg₂ List.map (funext fun _ ↦ by simp) (List.filter_congr fun _ _ ↦
    decide_eq_decide.2 (by simp))

/-- The root of the tree of the vertices whose subtree is in `A` has `r` children with subtrees in
the sets `S 0, …, S (r - 1)` exactly when `r` of the subtrees at the children of the root of `T` are
in `A`, and the trees obtained from them in the same way are, in order, in these sets. -/
private theorem preimage_keptTree_foldl_child_inter_eq [DecidablePred (· ∈ A)] {r : ℕ}
    (S : Fin r → Set LocallyFiniteTree) :
    (fun T : LocallyFiniteTree ↦ T.keptTree {x | x.foldl child T ∈ A}) ⁻¹' (rootDegree ⁻¹' {r} ∩
        (fun (T : LocallyFiniteTree) (l : Fin r) ↦ T.child ((l : ℕ) + 1)) ⁻¹' Set.univ.pi S) =
      {T | List.Forall₂ (· ∈ ·)
        ((List.ofFn fun i : Fin T.rootDegree ↦ T.child ((i : ℕ) + 1)).filter (· ∈ A))
        ((List.ofFn S).map ((fun T ↦ T.keptTree {x | x.foldl child T ∈ A}) ⁻¹' ·))} := by
  ext T
  have h := rootDegree_eq_and_forall_child_mem_iff
    (T := T.keptTree {x | x.foldl child T ∈ A}) (S := S)
  rw [ofFn_child_keptTree_foldl_child, List.forall₂_map_left_iff] at h
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.forall₂_map_right_iff]
  simpa using h

/-- The tree of the vertices whose subtree is in `A` depends measurably on the tree. -/
private theorem measurable_keptTree_foldl_child (hA : MeasurableSet A) :
    Measurable fun T : LocallyFiniteTree ↦ T.keptTree {x | x.foldl child T ∈ A} :=
  measurable_keptTree.comp <| measurable_id.prodMk <| measurable_set_iff.2 fun x ↦
    measurableSet_setOfPred.1 (x.measurable_foldl_child hA)

/-- Given that a BGW tree is in `A`, the tree of the vertices whose subtree is in `A` has the
branching property. -/
private theorem isBGW_map_keptTree_cond_bgwLaw [IsProbabilityMeasure ν] (hA : MeasurableSet A)
    (hchild : ∀ T, T ∈ A ↔ ∃ j ∈ Finset.Icc 1 T.rootDegree, T.child j ∈ A)
    (hp : (bgwLaw ν).real A = p) (hA0 : bgwLaw ν A ≠ 0) :
    (((bgwLaw ν)[|A]).map fun T ↦ T.keptTree {x | x.foldl child T ∈ A}).IsBGW
      ((thinLaw p ν)[|{0}ᶜ]) := by
  classical
  have hΦ := measurable_keptTree_foldl_child hA
  set Φ : LocallyFiniteTree → LocallyFiniteTree :=
    fun T ↦ T.keptTree {x | x.foldl child T ∈ A}
  have := cond_isProbabilityMeasure hA0
  have : IsProbabilityMeasure (((bgwLaw ν)[|A]).map Φ) :=
    (isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  refine isBGW_iff_measure_inter_preimage_pi.2 fun r S hS ↦ ?_
  have hmeas : MeasurableSet (rootDegree ⁻¹' {r} ∩
      (fun (T : LocallyFiniteTree) (l : Fin r) ↦ T.child ((l : ℕ) + 1)) ⁻¹' Set.univ.pi S) :=
    (measurable_rootDegree (measurableSet_singleton r)).inter
      ((by fun_prop : Measurable _) (.univ_pi hS))
  rw [map_apply hΦ hmeas, preimage_keptTree_foldl_child_inter_eq]
  cases r with
  | zero =>
    -- a tree in `A` has a subtree in `A` at some child of its root
    rw [cond_compl_singleton_apply_self, zero_mul, cond_apply hA]
    simp only [List.ofFn_zero, List.map_nil, List.forall₂_nil_right_iff,
      filter_ofFn_child_eq_nil_iff (hchild _)]
    simp [← Set.compl_ofPred]
  | succ r =>
    rw [cond_apply_of_subset, bgwLaw_setOf_forall₂_filter_child ν hA hp,
      cond_apply_of_subset (by simp), thinLaw_compl_singleton_zero ν hA hchild hp, mul_assoc]
    · rw [List.map_map, List.map_ofFn, List.map_ofFn, List.prod_ofFn]
      simp [map_apply hΦ (hS _), Φ]
    · simp only [List.map_ofFn, List.forall_mem_ofFn_iff]
      exact fun l ↦ hΦ (hS l)
    · intro T hT
      by_contra hTA
      rw [Set.mem_ofPred_eq, (filter_ofFn_child_eq_nil_iff (hchild T)).2 hTA] at hT
      simpa using hT.length_eq

/-- **The tree of the vertices with a given property of their subtree.** Let `A` be a measurable set
of trees such that a tree is in `A` exactly when the subtree at some child of its root is in `A`,
and let `p` be the probability of `A` under the BGW law of `ν`. Given that the BGW tree of `ν` is in
`A`, its vertices whose subtree is in `A`, renumbered as a plane tree, form a BGW tree. The
offspring law is the binomial thinning `thinLaw p ν` conditioned to be positive. When `p = 0`, or
when `ν` is not a probability measure, both sides are zero. -/
theorem map_keptTree_cond_bgwLaw (hA : MeasurableSet A)
    (hchild : ∀ T, T ∈ A ↔ ∃ j ∈ Finset.Icc 1 T.rootDegree, T.child j ∈ A)
    (hp : (bgwLaw ν).real A = p) :
    ((bgwLaw ν)[|A]).map (fun T ↦ T.keptTree {x | x.foldl child T ∈ A}) =
      bgwLaw ((thinLaw p ν)[|{0}ᶜ]) := by
  by_cases hA0 : bgwLaw ν A = 0
  · obtain rfl : p = 0 := Subtype.ext (by simp [← hp, measureReal_def, hA0])
    have hcond : (thinLaw 0 ν)[|{0}ᶜ] = 0 := cond_eq_zero.2 (.inr (by simp))
    rw [cond_eq_zero_of_meas_eq_zero hA0, Measure.map_zero, hcond,
      bgwLaw_of_not_isProbabilityMeasure fun h ↦ h.ne_zero _ rfl]
  have hν : IsProbabilityMeasure ν := by
    by_contra hν
    simp [bgwLaw_of_not_isProbabilityMeasure hν] at hA0
  have := cond_isProbabilityMeasure ((thinLaw_compl_singleton_zero ν hA hchild hp).trans_ne hA0)
  exact (isBGW_iff_eq_bgwLaw _ _).1 (isBGW_map_keptTree_cond_bgwLaw ν hA hchild hp hA0)

/-- **The surviving lines of descent of a BGW tree** (Lyons–Peres, Proposition 5.28 (i)). Let `q` be
the extinction probability of `ν`. Given that the BGW tree of `ν` is infinite, its vertices with
infinitely many descendants, renumbered as a plane tree, form a BGW tree. The offspring law is the
binomial thinning of `ν` with retention probability `1 - q`, conditioned to be positive. When
`q = 1`, both sides are zero. -/
theorem map_keptTree_infinite_cond_bgwLaw [IsProbabilityMeasure ν] :
    ((bgwLaw ν)[|{T | ¬T.IsFinite}]).map
        (fun T ↦ T.keptTree {x | {y | T.IsVertex (x ++ y)}.Infinite}) =
      bgwLaw ((thinLaw (σ ⟨ν.extinctionProb, extinctionProb_nonneg, extinctionProb_le_one⟩) ν)[|
        {0}ᶜ]) := by
  have hfin := measurableSet_setOf_isFinite
  have hchild (T : LocallyFiniteTree) : T ∈ {T : LocallyFiniteTree | ¬T.IsFinite} ↔
      ∃ j ∈ Finset.Icc 1 T.rootDegree, T.child j ∈ {T : LocallyFiniteTree | ¬T.IsFinite} := by
    simp only [Set.mem_ofPred_eq, ← vertexCount_ne_top_iff, not_not]
    rw [vertexCount_eq_one_add_sum, ENat.add_eq_top, ENat.sum_eq_top]
    simp
  rw [← map_keptTree_cond_bgwLaw ν (A := {T | ¬T.IsFinite}) hfin.compl hchild]
  · refine congrArg (map · _) (funext fun T ↦ keptTree_congr fun x hx _ ↦ ?_)
    simp only [Set.mem_ofPred_eq, isVertex_append_iff_foldl_child, hx, true_and]
    rw [isFinite_iff, Set.not_finite]
  · rw [← Set.compl_ofPred, probReal_compl_eq_one_sub hfin, bgwLaw_isFinite, coe_symm_eq]

end MeasureTheory.Measure
