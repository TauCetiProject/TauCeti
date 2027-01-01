/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Spine
public import TauCeti.Probability.GaltonWatson.SpineStep
public import TauCeti.Probability.GaltonWatson.Tree
import TauCeti.Algebra.BigOperators.Finset.List
import TauCeti.MeasureTheory.Integral.Lebesgue.Fiberwise
import TauCeti.MeasureTheory.MeasurableSpace.Projection
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.GaltonWatson.GenerationSize
import TauCeti.Probability.ProductMeasure

/-!
# Kesten's tree

Let `ν` be an offspring law on `ℕ` with mean `m ∈ (0, ∞)`. Kesten's tree is the size-biased
Bienaymé–Galton–Watson (BGW) tree: along an infinite line of descent, the *spine*, the vertices
have independent size-biased numbers of children and the next spine vertex is chosen uniformly
among them, while all other vertices have independent numbers of children of law `ν`. For critical
and subcritical `ν` it is the local limit of BGW trees conditioned to survive for a long time.

The randomness is a pair `(s, f)` of law `spinalLaw ν`: an independent sequence `s` of spine steps
of law `spineStepLaw ν`, and an independent offspring field `f` of law `ν`. Its tree is
`prune (spinalDegrees s f)`, of law `kestenLaw ν`; the spine vertex at depth `n` is
`spineAddress s n`. When `m` is `0` or `∞` both laws are zero.

## Main definitions

* `MeasureTheory.Measure.spinalLaw ν`: the joint law of the spine steps and of the offspring
  field. It carries Kesten's tree together with its spine.
* `MeasureTheory.Measure.kestenLaw ν`: the law of Kesten's tree.

## Main statements

* `MeasureTheory.Measure.kestenLaw_truncate`: **size biasing**. For a finite plane tree `t` with
  `Z_h(t)` vertices at depth `h`, the truncation of Kesten's tree at height `h` is `t` with
  `Z_h(t) m ^ (-h)` times the probability for the BGW tree.
  `MeasureTheory.Measure.lintegral_truncate_kestenLaw` states it for functions of the truncation.
* `MeasureTheory.Measure.spinalLaw_setOf_truncate_eq_and_spineAddress_eq`: the same with the
  spine marked. For each vertex `v` of `t` at depth `h`, the truncation is `t` and the spine passes
  through `v` with probability `m ^ (-h)` times that of the BGW tree. So, given its truncation, the
  spine vertex at depth `h` is uniform among the vertices at that depth.
* `MeasureTheory.Measure.spinalLaw_setOf_forall_eq_and_spineAddress_eq`: the general formula behind
  it, for prescribed numbers of children at finitely many addresses and a spine through a given
  address.
* `MeasureTheory.Measure.ae_isVertex_spineAddress_spinalLaw`: almost surely every spine vertex
  belongs to Kesten's tree, which is therefore infinite
  (`MeasureTheory.Measure.ae_not_isFinite_kestenLaw`).
* `MeasureTheory.Measure.ae_existsUnique_isRay_kestenLaw`: when `m ≤ 1`, Kesten's tree has almost
  surely exactly one infinite line of descent, and it is the spine
  (`MeasureTheory.Measure.ae_isRay_iff_eq_spineAddress_spinalLaw`).
* `MeasureTheory.Measure.map_rootDegree_kestenLaw`: the root has a size-biased number of children;
  `MeasureTheory.Measure.map_rootDegree_kestenLaw_singleton` gives the masses `k ν {k} / m`.
* `MeasureTheory.Measure.map_prune_spinalDegrees_spinalLaw`: the **spine decomposition**. Kesten's
  tree, with its spine marked, is obtained from independent spine steps by attaching independent
  BGW trees with offspring law `ν` at the children of the spine vertices that are not on the
  spine. `MeasureTheory.Measure.kestenLaw_eq_map_spineGraft` is the statement for the tree alone,
  and `MeasureTheory.Measure.spinalLaw_setOf_forall_eq_and_foldl_child_mem` gives the joint
  probability of events for the first spine steps and for the subtrees off the spine.
* `MeasureTheory.Measure.isProbabilityMeasure_kestenLaw_iff` and
  `MeasureTheory.Measure.kestenLaw_eq_zero_iff`: `kestenLaw ν` is a probability measure when
  `0 < m < ∞`, and is zero otherwise.
* `MeasureTheory.Measure.isZeroOrProbabilityMeasure_spinalLaw` and
  `MeasureTheory.Measure.isZeroOrProbabilityMeasure_kestenLaw`: for every measure `ν` on `ℕ`, both
  laws are either zero or probability measures.
* `MeasureTheory.Measure.kestenLaw_dirac`: with `b ≥ 1` children at every vertex, Kesten's tree is
  the complete `b`-ary tree.

## References

* H. Kesten, *Subdiffusive behavior of random walk on a random cluster*, Ann. Inst. H. Poincaré
  Probab. Statist. 22 (1986), 425–487, Lemma (1.14).
* R. Abraham, J.-F. Delmas, *An introduction to Galton–Watson trees and their local limits*,
  arXiv:1506.05571, Definition 2.10 and Lemma 2.11, p. 11.
* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, Probab. Surveys 9 (2012), §5, construction (T1), and Remark 5.7.
* R. Lyons, Y. Peres, *Probability on Trees and Networks*, §12.1, (12.2).
* I. Kortchemski, *random-trees-lean* v1.1.2, github.com/igor-kortchemski/random-trees-lean, module
  `BGW.Spine.FiniteGeneration`, theorems `generation_density` and `lintegral_truncate`: an earlier
  Lean formalization of the size-biasing identities, for single truncated trees and for functions
  of the truncation.
* I. Kortchemski, *random-trees-lean*, github.com/igor-kortchemski/random-trees-lean, commit
  2c870a62a4ce3c51a451342f7d4431b7d3a559c1, `BGW.Spine.ae_oneEnded_treeLaw` in
  `BGW/Spine/OneEnded.lean`, for the uniqueness of the infinite line of descent.
* I. Kortchemski, *random-trees-lean* v1.1.3, github.com/igor-kortchemski/random-trees-lean: an
  earlier formalization in a different encoding. Theorem `jointLaw_root` of `BGW.Spine.Construction`
  is the decomposition at the root: the subtrees off the spine are independent BGW trees,
  independent of the marked subtree at the next spine vertex. Theorem
  `jointLaw_offSpineSubtree_restrict` of `BGW.Spine.OneEnded` gives the law of one subtree off the
  spine at any depth, given the spine up to it.
-/

public section

noncomputable section

open MeasureTheory TauCeti TauCeti.LocallyFiniteTree
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {ν : Measure ℕ}

/-! ### Definitions -/

/-- The joint law of the spine steps and of the offspring field of Kesten's tree: a sequence of
independent steps of law `spineStepLaw ν` and, independently of it, an independent number of
children of law `ν` at every address. -/
def spinalLaw (ν : Measure ℕ) : Measure ((ℕ → ℕ × ℕ) × (List ℕ → ℕ)) :=
  (infinitePi fun _ : ℕ ↦ spineStepLaw ν).prod (infinitePi fun _ : List ℕ ↦ ν)

/-- Unfolding `MeasureTheory.Measure.spinalLaw`. -/
theorem spinalLaw_def (ν : Measure ℕ) :
    spinalLaw ν =
      (infinitePi fun _ : ℕ ↦ spineStepLaw ν).prod (infinitePi fun _ : List ℕ ↦ ν) :=
  (rfl)

/-- The law of Kesten's tree, the size-biased Bienaymé–Galton–Watson tree with offspring law `ν`:
the spine vertices have the numbers of children given by the spine steps, all other addresses those
given by the offspring field, and `TauCeti.prune` keeps the addresses reached from the root. It is
the zero measure when the offspring mean is `0` or `∞`. -/
def kestenLaw (ν : Measure ℕ) : Measure LocallyFiniteTree :=
  (spinalLaw ν).map fun x ↦ prune (spinalDegrees x.1 x.2)

/-- Unfolding `MeasureTheory.Measure.kestenLaw`. -/
theorem kestenLaw_def (ν : Measure ℕ) :
    kestenLaw ν = (spinalLaw ν).map fun x ↦ prune (spinalDegrees x.1 x.2) :=
  (rfl)

/-- The tree of `(s, f)` is a measurable function of `(s, f)`. -/
private theorem measurable_prune_spinalDegrees :
    Measurable fun x : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ↦ prune (spinalDegrees x.1 x.2) :=
  measurable_prune.comp measurable_spinalDegrees

/-! ### Total mass -/

/-- For a probability offspring law with mean in `(0, ∞)`, `spinalLaw ν` is a probability
measure. -/
theorem isProbabilityMeasure_spinalLaw [IsProbabilityMeasure ν] (hm : offspringMean ν ≠ 0)
    (hm' : offspringMean ν ≠ ∞) : IsProbabilityMeasure (spinalLaw ν) := by
  have := (isProbabilityMeasure_spineStepLaw_iff ν).2 ⟨hm, hm'⟩
  rw [spinalLaw]
  infer_instance

/-- When the offspring mean is `0` or `∞`, there is no size-biased law and `spinalLaw ν` is
zero. -/
theorem spinalLaw_eq_zero (h : offspringMean ν = 0 ∨ offspringMean ν = ∞) : spinalLaw ν = 0 := by
  have hstep : ¬∀ _ : ℕ, IsProbabilityMeasure (spineStepLaw ν) := fun hp ↦ by
    have := (isProbabilityMeasure_spineStepLaw_iff ν).1 (hp 0)
    tauto
  rw [spinalLaw, TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure hstep,
    zero_prod]

/-- `spinalLaw ν` is zero unless `ν` is a probability measure. -/
theorem spinalLaw_of_not_isProbabilityMeasure (hν : ¬IsProbabilityMeasure ν) :
    spinalLaw ν = 0 := by
  rw [spinalLaw, TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
    (μ := fun _ : List ℕ ↦ ν) fun h ↦ hν (h []), prod_zero]

/-- `kestenLaw ν` is zero unless `ν` is a probability measure. -/
theorem kestenLaw_of_not_isProbabilityMeasure (hν : ¬IsProbabilityMeasure ν) :
    kestenLaw ν = 0 := by
  rw [kestenLaw, spinalLaw_of_not_isProbabilityMeasure hν, Measure.map_zero]

/-- `spinalLaw ν` is always either the zero measure or a probability measure. -/
instance isZeroOrProbabilityMeasure_spinalLaw (ν : Measure ℕ) :
    IsZeroOrProbabilityMeasure (spinalLaw ν) := by
  by_cases hm : offspringMean ν = 0 ∨ offspringMean ν = ∞
  · rw [spinalLaw_eq_zero hm]
    infer_instance
  by_cases hν : IsProbabilityMeasure ν
  · have := isProbabilityMeasure_spinalLaw (not_or.1 hm).1 (not_or.1 hm).2
    infer_instance
  · rw [spinalLaw_of_not_isProbabilityMeasure hν]
    infer_instance

/-- `kestenLaw ν` is always either the zero measure or a probability measure. -/
instance isZeroOrProbabilityMeasure_kestenLaw (ν : Measure ℕ) :
    IsZeroOrProbabilityMeasure (kestenLaw ν) := by
  rw [kestenLaw]
  infer_instance

/-- `kestenLaw ν` is zero exactly when the offspring mean is `0` or `∞`. -/
theorem kestenLaw_eq_zero_iff [IsProbabilityMeasure ν] :
    kestenLaw ν = 0 ↔ offspringMean ν = 0 ∨ offspringMean ν = ∞ := by
  rw [kestenLaw, map_eq_zero_iff measurable_prune_spinalDegrees.aemeasurable]
  refine ⟨fun h ↦ ?_, spinalLaw_eq_zero⟩
  by_contra! hm
  have := isProbabilityMeasure_spinalLaw hm.1 hm.2
  exact IsProbabilityMeasure.ne_zero _ h

/-- `kestenLaw ν` is a probability measure exactly when the offspring mean lies in `(0, ∞)`. -/
theorem isProbabilityMeasure_kestenLaw_iff [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (kestenLaw ν) ↔ offspringMean ν ≠ 0 ∧ offspringMean ν ≠ ∞ := by
  refine ⟨fun h ↦ not_or.1 (mt kestenLaw_eq_zero_iff.2 (IsProbabilityMeasure.ne_zero _)),
    fun h ↦ ?_⟩
  have := isProbabilityMeasure_spinalLaw h.1 h.2
  rw [kestenLaw]
  exact (isProbabilityMeasure_map_iff measurable_prune_spinalDegrees.aemeasurable).2 this

/-! ### The spine -/

/-- A property that holds almost surely for one spine step holds almost surely for all of them. -/
private theorem ae_spinalLaw_forall_fst {p : ℕ × ℕ → Prop} (hp : ∀ᵐ q ∂spineStepLaw ν, p q) :
    ∀ᵐ x ∂spinalLaw ν, ∀ n, p (x.1 n) := by
  by_cases hm : offspringMean ν = 0 ∨ offspringMean ν = ∞
  · simp [spinalLaw_eq_zero hm]
  · have := (isProbabilityMeasure_spineStepLaw_iff ν).2 (not_or.1 hm)
    have h : ∀ᵐ s ∂infinitePi fun _ : ℕ ↦ spineStepLaw ν, ∀ n, p (s n) :=
      ae_all_iff.2 fun n ↦
        (measurePreserving_eval_infinitePi _ n).quasiMeasurePreserving.ae hp
    exact quasiMeasurePreserving_fst.ae h

/-- Almost surely, every spine vertex is a vertex of Kesten's tree: the spine is an infinite line
of descent from the root. -/
theorem ae_isVertex_spineAddress_spinalLaw (ν : Measure ℕ) :
    ∀ᵐ x ∂spinalLaw ν, ∀ n, (prune (spinalDegrees x.1 x.2)).IsVertex (spineAddress x.1 n) := by
  filter_upwards [ae_spinalLaw_forall_fst (ae_one_le_snd_and_snd_le_fst_spineStepLaw ν)] with x hx n
  exact isVertex_prune.2 (isAddress_spinalDegrees_spineAddress_iff.2 fun i _ ↦ hx i)

/-- Kesten's tree is almost surely infinite, since it contains its spine. -/
theorem ae_not_isFinite_kestenLaw (ν : Measure ℕ) : ∀ᵐ T ∂kestenLaw ν, ¬T.IsFinite := by
  have hmeas : MeasurableSet {T : LocallyFiniteTree | T.IsFinite} := by
    rw [← PlaneTree.range_toLocallyFinite]
    exact (Set.countable_range _).measurableSet
  refine (ae_map_iff measurable_prune_spinalDegrees.aemeasurable hmeas.compl).2 ?_
  filter_upwards [ae_isVertex_spineAddress_spinalLaw ν] with x hx hfin
  obtain ⟨n, hn⟩ := isFinite_iff_exists_generationSize_eq_zero.1 hfin
  exact generationSize_eq_zero_iff.1 hn _ (hx n) (length_spineAddress x.1 n)

/-- The root of Kesten's tree has a size-biased number of children: the law of the root degree is
`ν` weighted by `k ↦ k`, with mass `k ν {k} / m` at `k`. When the offspring mean `m` is `0` or `∞`
both sides are zero. -/
theorem map_rootDegree_kestenLaw (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (kestenLaw ν).map rootDegree = ν.weighted fun k ↦ (k : ℝ≥0) := by
  rw [← map_fst_spineStepLaw, kestenLaw, map_map measurable_rootDegree
    measurable_prune_spinalDegrees]
  by_cases hm : offspringMean ν = 0 ∨ offspringMean ν = ∞
  · rw [spinalLaw_eq_zero hm, (spineStepLaw_eq_zero_iff ν).2 hm, Measure.map_zero, Measure.map_zero]
  have := (isProbabilityMeasure_spineStepLaw_iff ν).2 (not_or.1 hm)
  have h : rootDegree ∘ (fun x : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ↦ prune (spinalDegrees x.1 x.2)) =
      Prod.fst ∘ (fun s : ℕ → ℕ × ℕ ↦ s 0) ∘ Prod.fst := by
    ext x
    simp
  rw [h, ← map_map measurable_fst (by fun_prop), ← map_map (by fun_prop) measurable_fst, spinalLaw,
    map_fst_prod, measure_univ, one_smul, infinitePi_map_eval]

/-- The root of Kesten's tree has `k` children with probability `k ν {k} / m`, where `m` is the
offspring mean. When `m` is `0` or `∞`, both sides are zero. -/
@[simp]
theorem map_rootDegree_kestenLaw_singleton (ν : Measure ℕ) [IsProbabilityMeasure ν] (k : ℕ) :
    (kestenLaw ν).map rootDegree {k} = k * ν {k} / offspringMean ν := by
  rw [map_rootDegree_kestenLaw, ← map_fst_spineStepLaw, map_fst_spineStepLaw_singleton]

/-- With `b ≥ 1` children at every vertex, size biasing has no effect: Kesten's tree is the
complete `b`-ary tree. For `b = 0` the offspring mean is `0` and `kestenLaw (dirac 0)` is zero. -/
@[simp]
theorem kestenLaw_dirac {b : ℕ} (hb : b ≠ 0) :
    kestenLaw (dirac b) = dirac (prune fun _ ↦ b) := by
  have hprob := isProbabilityMeasure_spinalLaw (ν := dirac b) (by simpa) (by simp)
  have hstep : ∀ᵐ q ∂spineStepLaw (dirac b), q.1 = b := by
    refine ae_of_ae_map measurable_fst.aemeasurable (p := fun k ↦ k = b) ?_
    rw [map_fst_spineStepLaw]
    exact weighted_absolutelyContinuous.ae_le (by simp [ae_dirac_eq])
  have hfield : ∀ᵐ x ∂spinalLaw (dirac b), x.2 = fun _ ↦ b := by
    rw [spinalLaw, infinitePi_dirac fun _ : List ℕ ↦ b]
    exact quasiMeasurePreserving_snd.ae (p := fun f ↦ f = fun _ ↦ b) (by simp [ae_dirac_eq])
  have h : (fun x : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ↦ prune (spinalDegrees x.1 x.2))
      =ᵐ[spinalLaw (dirac b)] fun _ ↦ prune fun _ ↦ b := by
    filter_upwards [ae_spinalLaw_forall_fst hstep, hfield] with x hx hf
    congr 1
    funext u
    rw [spinalDegrees_apply, hx, hf, ite_self]
  rw [kestenLaw, map_congr h, map_const, measure_univ, one_smul]

/-! ### Uniqueness of the infinite line of descent -/

/-- If the offspring mean is at most `1`, Kesten's tree has almost surely at most one ray: off the
spine, its subtrees are BGW trees, which are finite unless `ν` is the point mass at `1`. -/
private theorem ae_subsingleton_setOf_isRay_spinalLaw (hm : offspringMean ν ≤ 1) :
    ∀ᵐ x ∂spinalLaw ν, {r | (prune (spinalDegrees x.1 x.2)).IsRay r}.Subsingleton := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [spinalLaw_of_not_isProbabilityMeasure hν]
  by_cases h1 : ν {1} = 1
  · -- one child per vertex: the tree is a ray
    have hT : ∀ᵐ T ∂kestenLaw ν, T = prune fun _ ↦ 1 := by
      rw [eq_dirac_of_measure_singleton_eq_one h1, kestenLaw_dirac one_ne_zero, ae_dirac_eq]
      exact Filter.eventually_pure.2 rfl
    filter_upwards [ae_of_ae_map measurable_prune_spinalDegrees.aemeasurable hT] with x hx
    rw [hx]
    exact subsingleton_setOf_isRay_of_generationSize_le_one (by simp)
  have hfin : ∀ᵐ f ∂infinitePi fun _ : List ℕ ↦ ν, ∀ u : List ℕ,
      (prune fun v ↦ f (u ++ v)).IsFinite := by
    refine ae_all_iff.2 fun u ↦ ?_
    refine (measurePreserving_infinitePi_comp_of_injective (fun _ : List ℕ ↦ ν)
      (List.append_right_injective u)).quasiMeasurePreserving.ae (p := fun f ↦ (prune f).IsFinite)
        (ae_of_ae_map measurable_prune.aemeasurable ?_)
    rw [← bgwLaw_def]
    exact (ae_isFinite_bgwLaw_iff ν).2 ⟨hm, h1⟩
  filter_upwards [quasiMeasurePreserving_snd.ae hfin] with x hx
  have hoff {u : List ℕ} (hu : u ≠ spineAddress x.1 u.length) :
      (u.foldl child (prune (spinalDegrees x.1 x.2))).IsFinite := by
    by_cases hua : IsAddress (spinalDegrees x.1 x.2) u
    · rw [foldl_child_prune_spinalDegrees hua hu]
      exact hx u
    · exact isFinite_foldl_child_of_not_isVertex (mt isVertex_prune.1 hua)
  -- of two different addresses of the same length, at most one is on the spine
  refine subsingleton_setOf_isRay_iff_forall_isFinite.2 fun u v huv hne ↦ ?_
  by_cases hu : u = spineAddress x.1 u.length
  · exact .inr (hoff fun hv ↦ hne (by rw [hu, hv, huv]))
  · exact .inl (hoff hu)

/-- If the offspring mean is at most `1`, then almost surely the spine is the only ray of Kesten's
tree. The bound on the mean cannot be dropped: with two children at every vertex, Kesten's tree is
the complete binary tree. When the mean is `0`, `spinalLaw ν` is zero and the statement is
empty. -/
theorem ae_isRay_iff_eq_spineAddress_spinalLaw (hm : offspringMean ν ≤ 1) :
    ∀ᵐ x ∂spinalLaw ν, ∀ r, (prune (spinalDegrees x.1 x.2)).IsRay r ↔ r = spineAddress x.1 := by
  filter_upwards [ae_subsingleton_setOf_isRay_spinalLaw hm, ae_isVertex_spineAddress_spinalLaw ν]
    with x hx hspine r
  have hray := isRay_spineAddress_iff.2 hspine
  exact ⟨fun hr ↦ hx hr hray, fun hr ↦ hr ▸ hray⟩

/-- **Kesten's tree has one end.** If the offspring mean is at most `1`, then Kesten's tree has
almost surely exactly one ray, that is, one infinite line of descent. By
`MeasureTheory.Measure.ae_isRay_iff_eq_spineAddress_spinalLaw` it is the spine. When the mean is
`0`, `kestenLaw ν` is zero and the statement is empty. -/
theorem ae_existsUnique_isRay_kestenLaw (hm : offspringMean ν ≤ 1) :
    ∀ᵐ T ∂kestenLaw ν, ∃! r, T.IsRay r := by
  have h : ∀ᵐ T ∂kestenLaw ν, {r | T.IsRay r}.Subsingleton :=
    (ae_map_iff measurable_prune_spinalDegrees.aemeasurable
      measurableSet_setOf_subsingleton_isRay).2 (ae_subsingleton_setOf_isRay_spinalLaw hm)
  filter_upwards [h, ae_not_isFinite_kestenLaw ν] with T hT hinf
  exact (subsingleton_setOf_isRay_iff.1 hT).resolve_left hinf

/-! ### Size biasing -/

/-- **Cylinders of the spinal field.** Let `v` be an address of the degree function `d`, and let `S`
be a finite set of addresses that contains the proper prefixes of `v` and no address extending `v`.
The degree function `spinalDegrees` of Kesten's tree agrees with `d` on `S` and the spine passes
through `v` with probability `∏ u ∈ S, ν {d u}`, the probability that an offspring field of law `ν`
agrees with `d` on `S`, divided by `m ^ v.length`. The mean `m` must lie in `(0, ∞)`: otherwise
`spinalLaw ν` is zero, while the right-hand side is `1` for `v = []` and `S = ∅`. -/
theorem spinalLaw_setOf_forall_eq_and_spineAddress_eq [IsProbabilityMeasure ν]
    (hm : offspringMean ν ≠ 0) (hm' : offspringMean ν ≠ ∞) {S : Finset (List ℕ)} {d : List ℕ → ℕ}
    {v : List ℕ} (hd : IsAddress d v) (hv : ∀ i < v.length, v.take i ∈ S)
    (hS : ∀ u ∈ S, ¬v <+: u) :
    spinalLaw ν {x | (∀ u ∈ S, spinalDegrees x.1 x.2 u = d u) ∧ spineAddress x.1 v.length = v} =
      (∏ u ∈ S, ν {d u}) / offspringMean ν ^ v.length := by
  have := (isProbabilityMeasure_spineStepLaw_iff ν).2 ⟨hm, hm'⟩
  -- The event prescribes the first steps, and the field off the prefixes of `v`.
  have hset : {x : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) |
        (∀ u ∈ S, spinalDegrees x.1 x.2 u = d u) ∧ spineAddress x.1 v.length = v} =
      ((Finset.range v.length : Set ℕ).pi fun i ↦ {(d (v.take i), v.getD i 0)}) ×ˢ
        ((S.filter fun u ↦ ¬u <+: v : Finset (List ℕ)) : Set (List ℕ)).pi fun u ↦ {d u} := by
    ext x
    have h := forall_spinalDegrees_eq_and_spineAddress_eq_iff (s := x.1) (f := x.2) (S := S)
      (d := d) hv hS
    simp only [Finset.mem_coe] at h
    simp only [Set.mem_ofPred_eq, h]
    simp [Set.mem_pi]
  -- A step has the mass of the corresponding degree, divided by the mean.
  have hstep : ∀ i ∈ Finset.range v.length, spineStepLaw ν {(d (v.take i), v.getD i 0)} =
      ν {d (v.take i)} * (offspringMean ν)⁻¹ := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    have hmem : IsAddress d (v.take (i + 1)) :=
      IsAddress.of_append (v := v.drop (i + 1)) (by rwa [List.take_append_drop])
    rw [← List.take_concat_get' _ _ hi, isAddress_append_singleton] at hmem
    rw [spineStepLaw_singleton, ite_eq_left (by simpa [hi] using hmem.2), div_eq_mul_inv]
  calc spinalLaw ν {x | (∀ u ∈ S, spinalDegrees x.1 x.2 u = d u) ∧ spineAddress x.1 v.length = v}
    _ = (∏ i ∈ Finset.range v.length, spineStepLaw ν {(d (v.take i), v.getD i 0)}) *
          ∏ u ∈ S with ¬u <+: v, ν {d u} := by
      rw [hset, spinalLaw, prod_prod, infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _,
        infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _]
    _ = (∏ i ∈ Finset.range v.length, ν {d (v.take i)}) * (offspringMean ν ^ v.length)⁻¹ *
          ∏ u ∈ S with ¬u <+: v, ν {d u} := by
      rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib]
      simp [ENNReal.inv_pow]
    _ = (∏ u ∈ S, ν {d u}) / offspringMean ν ^ v.length := by
      rw [mul_right_comm, List.prod_range_take_mul_prod_filter_not_prefix (fun u ↦ ν {d u}) hv
        fun h ↦ hS v h List.prefix_rfl, div_eq_mul_inv]

/-- **Size biasing with the spine marked.** Let `v` be a vertex at depth `h` of a finite plane tree
`t`. Kesten's tree has truncation `t` at height `h` and its spine passes through `v` with
probability `m ^ (-h)` times the probability that the BGW tree has truncation `t`. This does not
depend on `v`: given the truncation, the spine vertex at depth `h` is uniform. -/
theorem spinalLaw_setOf_truncate_eq_and_spineAddress_eq
    (hm : offspringMean ν ≠ 0) (hm' : offspringMean ν ≠ ∞) {h : ℕ} {t : PlaneTree Unit}
    {v : List ℕ} (hv : v ∈ t.vertices) (hvh : v.length = h) :
    spinalLaw ν {x | (prune (spinalDegrees x.1 x.2)).truncate h = t ∧ spineAddress x.1 h = v} =
      bgwLaw ν {T : LocallyFiniteTree | T.truncate h = t} / offspringMean ν ^ h := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [bgwLaw_of_not_isProbabilityMeasure hν, spinalLaw_of_not_isProbabilityMeasure hν]
  by_cases ht : t.height ≤ h
  swap
  · have hT (T : LocallyFiniteTree) : T.truncate h ≠ t := by
      rintro rfl
      exact ht (height_truncate_le h T)
    simp [hT]
  subst hvh
  have hcyl := spinalLaw_setOf_forall_eq_and_spineAddress_eq (v := v) (d := t.degreeAt)
    (S := (t.vertices.filter fun u ↦ u.length < v.length).toFinset) hm hm'
    (PlaneTree.isAddress_degreeAt.2 hv)
    (fun i hi ↦ by simp [PlaneTree.take_mem_vertices hv, hi])
    (fun u hu hvu ↦ hvu.length_le.not_gt (by simpa using (List.mem_filter.1
      (List.mem_toFinset.1 hu)).2))
  rw [bgwLaw_truncate ν ht, ← List.prod_toFinset _ (t.nodup_vertices.filter _), ← hcyl]
  congr 1
  ext x
  simp [truncate_prune_eq_iff, ht]

/-- **Size biasing.** The truncation of Kesten's tree at height `h` is the finite plane tree `t`
with probability `Z_h(t) m ^ (-h)` times that of the BGW tree, where `Z_h(t)` is the number of
vertices of `t` at depth `h` (Abraham–Delmas, Lemma 2.11; Lyons–Peres, (12.2); Janson, (5.11)).
When `t` has height more than `h` both sides are zero. The mean must lie in `(0, ∞)`: otherwise
`kestenLaw ν` is zero, and the right-hand side is `1` when `h = 0` and `t` is the one-vertex
tree. -/
theorem kestenLaw_truncate
    (hm : offspringMean ν ≠ 0) (hm' : offspringMean ν ≠ ∞) (h : ℕ) (t : PlaneTree Unit) :
    kestenLaw ν {T : LocallyFiniteTree | T.truncate h = t} =
      t.generationSize h / offspringMean ν ^ h *
        bgwLaw ν {T : LocallyFiniteTree | T.truncate h = t} := by
  have hcyl := measurableSet_setOf_truncate_eq h t
  set V := (t.vertices.filter fun u ↦ u.length = h).toFinset with hV
  -- Up to a null set, the event splits according to the spine vertex at depth `h`.
  have hsplit : (fun x : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ↦ prune (spinalDegrees x.1 x.2)) ⁻¹'
        {T : LocallyFiniteTree | T.truncate h = t} =ᵐ[spinalLaw ν]
      ⋃ v ∈ V, {x | (prune (spinalDegrees x.1 x.2)).truncate h = t ∧ spineAddress x.1 h = v} := by
    filter_upwards [ae_isVertex_spineAddress_spinalLaw ν] with x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion₂]
    refine ⟨fun ht ↦ ⟨_, ?_, ht, rfl⟩, fun ⟨_, _, ht, _⟩ ↦ ht⟩
    rw [hV, List.mem_toFinset, List.mem_filter, ← ht, mem_vertices_truncate]
    simp [hx h]
  have hdisj : (V : Set (List ℕ)).PairwiseDisjoint fun v ↦
      {x : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) |
        (prune (spinalDegrees x.1 x.2)).truncate h = t ∧ spineAddress x.1 h = v} :=
    fun v _ w _ hvw ↦ Set.disjoint_left.2 fun x hxv hxw ↦ hvw (hxv.2.symm.trans hxw.2)
  have hcard : V.card = t.generationSize h := by
    rw [hV, List.toFinset_card_of_nodup (t.nodup_vertices.filter _),
      PlaneTree.generationSize_eq_countP, List.countP_eq_length_filter]
  have hmass : ∀ v ∈ V, spinalLaw ν
        {x | (prune (spinalDegrees x.1 x.2)).truncate h = t ∧ spineAddress x.1 h = v} =
      bgwLaw ν {T : LocallyFiniteTree | T.truncate h = t} / offspringMean ν ^ h := by
    intro v hv
    obtain ⟨hvt, hvh⟩ := List.mem_filter.1 (List.mem_toFinset.1 (hV ▸ hv))
    exact spinalLaw_setOf_truncate_eq_and_spineAddress_eq hm hm' hvt (of_decide_eq_true hvh)
  calc kestenLaw ν {T : LocallyFiniteTree | T.truncate h = t}
    _ = ∑ v ∈ V, spinalLaw ν
          {x | (prune (spinalDegrees x.1 x.2)).truncate h = t ∧ spineAddress x.1 h = v} := by
      rw [kestenLaw, map_apply measurable_prune_spinalDegrees hcyl, measure_congr hsplit,
        measure_biUnion_finset hdisj fun v _ ↦ (measurable_prune_spinalDegrees hcyl).inter
          (measurable_fst (measurableSet_setOf_spineAddress_eq h v))]
    _ = t.generationSize h *
          (bgwLaw ν {T : LocallyFiniteTree | T.truncate h = t} / offspringMean ν ^ h) := by
      rw [Finset.sum_congr rfl hmass, Finset.sum_const, hcard, nsmul_eq_mul]
    _ = t.generationSize h / offspringMean ν ^ h *
          bgwLaw ν {T : LocallyFiniteTree | T.truncate h = t} := by
      simp only [div_eq_mul_inv]
      ring

/-- **Size biasing, for functions of the truncation.** On the trees truncated at height `h`, the law
of Kesten's tree has density `Z_h m ^ (-h)` with respect to that of the BGW tree, where `Z_h` is the
number of vertices at depth `h`. For the indicator of one tree this is
`MeasureTheory.Measure.kestenLaw_truncate`. The mean `m` must lie in `(0, ∞)`: otherwise
`kestenLaw ν` is zero and the right-hand side need not be. If `ν` is not a probability measure, both
sides are zero. -/
theorem lintegral_truncate_kestenLaw
    (hm : offspringMean ν ≠ 0) (hm' : offspringMean ν ≠ ∞) (h : ℕ) (F : PlaneTree Unit → ℝ≥0∞) :
    ∫⁻ T, F (T.truncate h) ∂kestenLaw ν =
      ∫⁻ T, T.generationSize h / offspringMean ν ^ h * F (T.truncate h) ∂bgwLaw ν := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · -- There is no offspring field of law `ν`, and both laws are zero.
    have h0 := TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : List ℕ ↦ ν) fun h ↦ hν (h [])
    simp [kestenLaw, spinalLaw, bgwLaw_def, h0]
  have hgen (T : LocallyFiniteTree) : T.generationSize h = (T.truncate h).generationSize h := by
    simp [generationSize_truncate]
  simp only [hgen]
  have hfib (t : PlaneTree Unit) : MeasurableSet (truncate h ⁻¹' {t}) :=
    measurableSet_setOf_truncate_eq h t
  rw [lintegral_comp_eq_tsum_preimage_singleton _ hfib,
    lintegral_comp_eq_tsum_preimage_singleton _ hfib fun t ↦
      t.generationSize h / offspringMean ν ^ h * F t]
  simp only [Set.preimage_singleton]
  refine tsum_congr fun t ↦ ?_
  rw [kestenLaw_truncate hm hm', mul_right_comm, mul_comm (F t), mul_right_comm]

/-- **Size biasing, for events determined by the truncation.** The law of Kesten's tree gives a set
of trees determined by the truncation at height `h` the integral of `Z_h m ^ (-h)` over this set
for the law of the BGW tree. The mean `m` must lie in `(0, ∞)`, as in
`MeasureTheory.Measure.lintegral_truncate_kestenLaw`. -/
theorem kestenLaw_preimage_truncate
    (hm : offspringMean ν ≠ 0) (hm' : offspringMean ν ≠ ∞) (h : ℕ) (A : Set (PlaneTree Unit)) :
    kestenLaw ν (truncate h ⁻¹' A) =
      ∫⁻ T in truncate h ⁻¹' A, T.generationSize h / offspringMean ν ^ h ∂bgwLaw ν := by
  have hA : MeasurableSet (truncate h ⁻¹' A) := (isLocallyConstant_truncate h A).measurableSet
  rw [← lintegral_indicator_one hA, ← lintegral_indicator hA]
  refine Eq.trans ?_ ((lintegral_truncate_kestenLaw hm hm' h (A.indicator 1)).trans ?_) <;>
    refine lintegral_congr fun T ↦ ?_ <;> by_cases hT : T.truncate h ∈ A <;> simp [hT]

/-! ### The spine decomposition -/

/-- **The spine decomposition of Kesten's tree** (Janson, construction (T1)). Kesten's tree together
with its spine steps has the law of the tree obtained from independent spine steps of law
`spineStepLaw ν` by attaching independent BGW trees with offspring law `ν`, independent of the
steps, at the children of the spine vertices that are not on the spine. No hypothesis on `ν` is
needed: if `ν` is not a probability measure, or if its mean is `0` or `∞`, both sides are zero. -/
theorem map_prune_spinalDegrees_spinalLaw (ν : Measure ℕ) :
    (spinalLaw ν).map (fun x ↦ (x.1, prune (spinalDegrees x.1 x.2))) =
      ((infinitePi fun _ : ℕ ↦ spineStepLaw ν).prod (infinitePi fun _ : ℕ × ℕ ↦ bgwLaw ν)).map
        fun x ↦ (x.1, spineGraft x.1 x.2) := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · -- Both laws are zero.
    have htree : (infinitePi fun _ : ℕ × ℕ ↦ bgwLaw ν) = 0 :=
      TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure fun h ↦
        (h 0).ne_zero _ (bgwLaw_of_not_isProbabilityMeasure hν)
    simp [spinalLaw_of_not_isProbabilityMeasure hν, htree]
  set σ := infinitePi fun _ : ℕ ↦ spineStepLaw ν
  -- `H` is an independent field of law `ν` for each child `p` of the spine, on the addresses below
  -- `p`. Both sides are images of `σ.prod H`.
  let H := infinitePi fun _ : (ℕ × ℕ) × List ℕ ↦ ν
  have hfield : spinalLaw ν = (σ.prod H).map fun x ↦ (x.1, fun u ↦ x.2 (spineExit x.1 u)) := by
    rw [spinalLaw_def]
    exact ((MeasurePreserving.id σ).skew_product measurable_apply_spineExit (.of_forall fun s ↦
      (measurePreserving_infinitePi_comp_of_injective (fun _ : (ℕ × ℕ) × List ℕ ↦ ν)
        (spineExit_injective s)).map_eq)).map_eq.symm
  have hprune : Measurable fun (g : (ℕ × ℕ) × List ℕ → ℕ) p ↦ prune fun u ↦ g (p, u) := by
    fun_prop
  have htrees : infinitePi (fun _ : ℕ × ℕ ↦ bgwLaw ν) =
      H.map fun g p ↦ prune fun u ↦ g (p, u) := by
    simp only [bgwLaw_def]
    rw [← infinitePi_map_pi _ fun _ ↦ measurable_prune, ← infinitePi_map_curry,
      map_map (by fun_prop) (by fun_prop)]
    refine congrArg (H.map ·) (funext₂ fun g p ↦ congrArg prune (funext fun u ↦ ?_))
    simp
  have hprod : σ.prod (H.map fun g p ↦ prune fun u ↦ g (p, u)) =
      (σ.prod H).map (Prod.map id fun g p ↦ prune fun u ↦ g (p, u)) := by
    rw [← map_prod_map _ _ measurable_id hprune, Measure.map_id]
  rw [hfield, htrees, hprod,
    map_map (by fun_prop) (measurable_fst.prodMk measurable_apply_spineExit),
    map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, spineGraft_prune]

/-- Kesten's tree is a spine with independent steps of law `spineStepLaw ν` and independent BGW
trees with offspring law `ν` attached at the children of its vertices that are not on the spine.
Both sides are zero when `ν` is not a probability measure or has mean `0` or `∞`. -/
theorem kestenLaw_eq_map_spineGraft (ν : Measure ℕ) :
    kestenLaw ν =
      ((infinitePi fun _ : ℕ ↦ spineStepLaw ν).prod (infinitePi fun _ : ℕ × ℕ ↦ bgwLaw ν)).map
        fun x ↦ spineGraft x.1 x.2 := by
  have h := congrArg (Measure.map Prod.snd) (map_prune_spinalDegrees_spinalLaw ν)
  rw [map_map (by fun_prop) (by fun_prop), map_map (by fun_prop) (by fun_prop)] at h
  simpa only [Function.comp_def, ← kestenLaw_def] using h

open Finset in
/-- **The spine decomposition, on events.** The probability that `q 0, …, q (n - 1)` are the first
`n` spine steps of Kesten's tree and that, for every `i < n`, the subtree at each child
`j ≠ (q i).2` of the spine vertex at depth `i` lies in `A i j` is the product of the probabilities
of the steps and of the probabilities of the sets `A i j` for the BGW tree. If, for some `i < n`,
the pair `q i = (k, j)` does not satisfy `1 ≤ j ≤ k`, both sides are zero. The sets `A i j` need
not be measurable, because the spaces are standard Borel. The mean must lie in
`(0, ∞)`: otherwise `spinalLaw ν` is zero, and the right-hand side is `1` for `n = 0`. -/
theorem spinalLaw_setOf_forall_eq_and_foldl_child_mem [IsProbabilityMeasure ν]
    (hm : offspringMean ν ≠ 0) (hm' : offspringMean ν ≠ ∞) (n : ℕ) (q : ℕ → ℕ × ℕ)
    (A : ℕ → ℕ → Set LocallyFiniteTree) :
    spinalLaw ν {x | ∀ i < n, x.1 i = q i ∧ ∀ j ∈ (Icc 1 (q i).1).erase (q i).2,
        (spineAddress q i ++ [j]).foldl child (prune (spinalDegrees x.1 x.2)) ∈ A i j} =
      ∏ i ∈ range n, (spineStepLaw ν {q i} *
        ∏ j ∈ (Icc 1 (q i).1).erase (q i).2, bgwLaw ν (A i j)) := by
  have := (isProbabilityMeasure_spineStepLaw_iff ν).2 ⟨hm, hm'⟩
  by_cases hq : ∀ i < n, 1 ≤ (q i).2 ∧ (q i).2 ≤ (q i).1
  swap
  · -- An impossible step has probability zero.
    simp only [not_forall] at hq
    obtain ⟨i, hi, hqi⟩ := hq
    have h0 : spineStepLaw ν {q i} = 0 := (spineStepLaw_singleton ν _ _).trans (ite_eq_right hqi)
    rw [prod_eq_zero (mem_range.2 hi) (mul_eq_zero_of_left h0 _), measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_spinalLaw_forall_fst
      (ae_one_le_snd_and_snd_le_fst_spineStepLaw ν)] with x hx h
    exact hqi ((h i hi).1 ▸ hx i)
  -- `S` is the set of children off the spine of its first `n` vertices, `F` reads the subtrees at
  -- these children when the spine starts with `q`, and `P` is the event in terms of the pair.
  let S := ((range n).sigma fun i ↦ (Icc 1 (q i).1).erase (q i).2).map
    (Equiv.sigmaEquivProd ℕ ℕ).toEmbedding
  let F (T : LocallyFiniteTree) (p : ℕ × ℕ) := (spineAddress q p.1 ++ [p.2]).foldl child T
  let P := ((range n : Set ℕ).pi fun i ↦ {q i}) ×ˢ ((S : Set (ℕ × ℕ)).pi fun p ↦ A p.1 p.2)
  have hS {i j : ℕ} : (i, j) ∈ S ↔ i < n ∧ j ∈ (Icc 1 (q i).1).erase (q i).2 := by
    simp [S, Equiv.sigmaEquivProd]
  have hset : {x : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) |
        ∀ i < n, x.1 i = q i ∧ ∀ j ∈ (Icc 1 (q i).1).erase (q i).2,
          (spineAddress q i ++ [j]).foldl child (prune (spinalDegrees x.1 x.2)) ∈ A i j} =
      (fun x ↦ (x.1, prune (spinalDegrees x.1 x.2))) ⁻¹' (Prod.map id F ⁻¹' P) := by
    ext x
    simp only [Set.mem_preimage, Prod.map_apply, id_eq, P, F, Set.mem_prod, Set.mem_pi, mem_coe,
      mem_range, Set.mem_singleton_iff, Prod.forall, hS, Set.mem_ofPred_eq]
    grind
  have hgraft : (fun x : (ℕ → ℕ × ℕ) × (ℕ × ℕ → LocallyFiniteTree) ↦ (x.1, spineGraft x.1 x.2)) ⁻¹'
      (Prod.map id F ⁻¹' P) = P := by
    ext ⟨s, B⟩
    simp only [Set.mem_preimage, Prod.map_apply, id_eq, P, F, Set.mem_prod, Set.mem_pi, mem_coe,
      mem_range, Set.mem_singleton_iff]
    refine and_congr_right fun hs ↦ forall₂_congr fun ⟨i, j⟩ hp ↦ ?_
    obtain ⟨hi, hj⟩ := hS.1 hp
    obtain ⟨hjq, hj⟩ := mem_erase.1 hj
    rw [foldl_child_spineGraft_of_forall_eq (fun k hk ↦ hs k (hk.trans_lt hi))
      (fun k hk ↦ hq k (hk.trans hi)) (mem_Icc.1 hj) hjq]
  calc _ = ((infinitePi fun _ : ℕ ↦ spineStepLaw ν).prod (infinitePi fun _ ↦ bgwLaw ν)) P := by
        rw [hset, ← map_apply_of_standardBorelSpace _ (by fun_prop),
          map_prune_spinalDegrees_spinalLaw, map_apply_of_standardBorelSpace _ (by fun_prop),
          hgraft]
    _ = (∏ i ∈ range n, spineStepLaw ν {q i}) * ∏ p ∈ S, bgwLaw ν (A p.1 p.2) := by
        rw [prod_prod, infinitePi_pi', infinitePi_pi']
    _ = _ := by simp [S, prod_sigma, prod_mul_distrib]

end MeasureTheory.Measure
