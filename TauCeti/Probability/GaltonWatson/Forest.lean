/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.FirstPassage
public import TauCeti.Probability.GaltonWatson.TotalProgeny
public import TauCeti.Probability.GaltonWatson.Tree
import TauCeti.Combinatorics.Tree.Plane.CycleLemma
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Probability.GaltonWatson.GenerationSize
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.ProductMeasure

/-!
# The depth-first word of Bienaymé–Galton–Watson trees and forests

Let `ν` be an offspring law on `ℕ`, and let `x 0, x 1, …` be independent of law `ν`. The numbers of
children of the vertices of a Bienaymé–Galton–Watson (BGW) tree, listed in depth-first order, are
distributed as `x 0, …, x (τ - 1)`, where `τ` is the first time at which the walk with steps
`x i - 1` equals `-1`. The tree is infinite with the probability that the walk never equals `-1`.
The same holds for `r` independent BGW trees and the first passage at `-r`.

This turns statements on the sizes of BGW trees and forests into statements on the first passage of
a random walk. The word of a forest of `r` trees with `n` vertices is distributed as `n` independent
offspring numbers `ξ_1, …, ξ_n` on the event that they code such a forest. By the cycle lemma, `r`
of the `n` rotations of `ξ_1, …, ξ_n` do so when `ξ_1 + ⋯ + ξ_n + r = n`, and none does otherwise.
So expectations of a function `G` of the word that is invariant under rotations reduce to
independent numbers with a prescribed sum:
`n E[G(word of F_r); |F_r| = n] = r E[G(ξ_1, …, ξ_n); ξ_1 + ⋯ + ξ_n + r = n]`.
The function `G = 1` gives the law of the number of vertices, and the number of letters equal to `k`
gives the mean number of vertices with `k` children.

A function `G` of the word of a forest is integrated in the form
`(List.ofFn F).toPlaneForest?.elim 0 fun f ↦ G f.degrees`: it is `0` when a tree of `F` is infinite.

## Main definitions

* `MeasureTheory.Measure.bgwForestLaw ν r`: the law of `r` independent BGW trees of offspring
  law `ν`.

## Main statements

* `MeasureTheory.Measure.bgwForestLaw_singleton`: a finite plane forest `f` has probability
  `∏_{u ∈ f} ν {k_u(f)}`.
* `MeasureTheory.Measure.bgwForestLaw_degrees_mem` and `MeasureTheory.Measure.bgwLaw_degrees_mem`:
  the depth-first word of the forest or tree, undefined when it is infinite, has the law of the
  first-passage word `TauCeti.firstPassageWord` of an independent sequence of law `ν`.
  `MeasureTheory.Measure.bgwForestLaw_degrees_eq` and `MeasureTheory.Measure.bgwLaw_degrees_eq`
  are the cases of a single word.
* `MeasureTheory.Measure.bgwForestLaw_exists_not_isFinite` and
  `MeasureTheory.Measure.bgwLaw_not_isFinite`: the probability of an infinite tree is that of a
  walk without first passage.
* `MeasureTheory.Measure.ae_exists_forestWalk_eq_neg`: for an offspring law of mean at most `1`,
  other than the point mass at `1`, the walk almost surely reaches every level `-r`.
* `MeasureTheory.Measure.bgwForestLaw_exists_generationSize_ne_zero_eq_hittingAfter_forestHeight`
  and `MeasureTheory.Measure.bgwLaw_generationSize_ne_zero_eq_hittingAfter_forestHeight`: one of
  the trees, or the tree, reaches generation `h` with the probability that the height process
  reaches `h` before the first passage.
* `MeasureTheory.Measure.bgwForestLaw_sum_vertexCount_eq_hittingAfter` and
  `MeasureTheory.Measure.bgwLaw_vertexCount_eq_hittingAfter`: the number of vertices has the law of
  the first-passage time. `MeasureTheory.Measure.bgwForestLaw_sum_vertexCount_eq_firstHit` writes
  the first passage with the sums of the steps `x i - 1`.
* `MeasureTheory.Measure.bgwForestLaw_sum_vertexCount_eq_zero_of_lt`,
  `MeasureTheory.Measure.bgwForestLaw_sum_vertexCount_eq_zero_of_apply_zero` and
  `MeasureTheory.Measure.bgwForestLaw_sum_vertexCount_eq_zero_of_apply_zero_of_ne_zero`: `r` trees
  do not have `n < r` vertices in total, nor, if the offspring law does not charge `0`, any finite
  number `n`, unless `r = n = 0`.
* `MeasureTheory.Measure.bgwForestLaw_setOf_le_sum_vertexCount` and
  `MeasureTheory.Measure.bgwLaw_setOf_le_vertexCount`: there are at least `n` vertices with the
  probability that the walk has not reached its end before time `n`.
* `MeasureTheory.Measure.hasLaw_sum_vertexCount_bgwForestLaw`: the number of vertices of `r` trees
  is a sum of `r` independent copies of the number of vertices of one tree.
  `MeasureTheory.Measure.bgwForestLaw_add_sum_vertexCount` is the decomposition of the probability
  of `n` vertices when a forest is split into two.
* `MeasureTheory.Measure.bgwForestLaw_real_setOf_le_sum_vertexCount_eq_tsum` and
  `MeasureTheory.Measure.bgwLaw_real_setOf_le_vertexCount_eq_tsum`: when the BGW tree is finite
  almost surely, the probability that a forest, or the tree, has at least `n` vertices is the sum of
  the probabilities of exactly `j + n` vertices. For `n = 0`,
  `MeasureTheory.Measure.tsum_bgwForestLaw_real_sum_vertexCount_eq_one` says that the probabilities
  that a forest has `n` vertices add up to `1`.
* `MeasureTheory.Measure.lintegral_bgwForestLaw_degrees`: a function of the word of a forest and the
  same function of the first-passage word have the same integral.
* `MeasureTheory.Measure.setLIntegral_bgwForestLaw_degrees`: the word of a forest of `r` trees with
  `n` vertices is distributed as `n` independent offspring numbers that code such a forest.
* `MeasureTheory.Measure.natCast_mul_setLIntegral_bgwForestLaw_degrees` and
  `MeasureTheory.Measure.natCast_mul_setLIntegral_bgwLaw_degrees`: **Kemperman's formula for
  functions of the word invariant under rotations**, for forests and for trees.
  `MeasureTheory.Measure.lintegral_cond_bgwForestLaw_degrees` and
  `MeasureTheory.Measure.lintegral_cond_bgwLaw_degrees` are the formulas for conditioned laws.
* `MeasureTheory.Measure.natCast_mul_bgwForestLaw_sum_vertexCount`: **Kemperman's formula**
  `n P(|F_r| = n) = r P(ξ_1 + ⋯ + ξ_n = n - r)` for a forest `F_r` of `r ≤ n` BGW trees.
  `MeasureTheory.Measure.natCast_mul_bgwForestLaw_sum_vertexCount_eq_pi` is the form with the joint
  law of `ξ_1, …, ξ_n` and the event `ξ_1 + ⋯ + ξ_n + r = n`, for all `r` and `n`.
* `MeasureTheory.Measure.setLIntegral_bgwForestLaw_count_degrees` and
  `MeasureTheory.Measure.setLIntegral_bgwLaw_count_degrees`: for `k + r ≤ n`, the mean number of
  vertices with `k` children in a forest of `r` BGW trees, on the event that it has `n` vertices, is
  `r ν {k} P(ξ_1 + ⋯ + ξ_{n-1} = n - r - k)`; and the case of a tree.
* `MeasureTheory.Measure.modEq_offspringSpan_of_bgwForestLaw_sum_vertexCount_ne_zero`: `r` trees
  have a total number of vertices congruent to `r` modulo the span of `ν`.
* `MeasureTheory.Measure.markovChainLaw_gwKernel_totalProgeny_eq_bgwForestLaw`: the number of
  vertices of `r` trees has the law of the total progeny of the Galton–Watson chain started from `r`
  individuals.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), Propositions 1.4 and
  1.5, pp. 251–252, and Corollary 1.6, p. 253.
* J. Pitman, *Combinatorial stochastic processes*, Lecture Notes in Math. 1875, Springer (2006),
  §6.1, Lemma 6.1, p. 123, and (6.12), p. 125; §6.2, (6.14), p. 128, and (6.17), p. 129.
* I. Kortchemski, *random-trees-lean*, github.com/igor-kortchemski/random-trees-lean, v1.0.1: an
  earlier Lean formalization, in a different encoding, of
  * the formula for forests: module `BGW.LocallyFinite.ForestWalkLaw`, theorem
    `BGW.natCast_mul_forestWeight_eq_pi`;
  * its forms for the maximal number of children in a forest, also conditioned on the size: module
    `BGW.LocallyFinite.ForestDegreeBounds`, theorems `natCast_mul_forestMaxDegreeWeight` and
    `cond_forestMaxDegree_event`;
  * for one tree, its form for prescribed numbers of vertices of given degrees: module
    `BGW.LocallyFinite.DegreeConditioning`, theorem `natCast_mul_bienaymeLaw_degreeSizeEvent`; and,
    conditioned on the size, for every event invariant under rotations: module
    `BGW.LocallyFinite.BridgeStatistics`, theorem `conditioned_bridge_rotation_invariant_event`.

  The proofs here are not adapted from it.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.LocallyFiniteTree
open scoped ENNReal

namespace MeasureTheory.Measure

/-- The law of a forest of `r` independent Bienaymé–Galton–Watson trees with offspring law `ν`. -/
noncomputable def bgwForestLaw (ν : Measure ℕ) (r : ℕ) : Measure (Fin r → LocallyFiniteTree) :=
  Measure.pi fun _ ↦ bgwLaw ν

/-- Unfolding `MeasureTheory.Measure.bgwForestLaw`. -/
theorem bgwForestLaw_def (ν : Measure ℕ) (r : ℕ) :
    bgwForestLaw ν r = Measure.pi fun _ ↦ bgwLaw ν := (rfl)

/-- An event for a BGW forest of one tree is the event for the BGW tree. -/
theorem bgwForestLaw_one_preimage (ν : Measure ℕ) (s : Set LocallyFiniteTree) :
    bgwForestLaw ν 1 {F | F 0 ∈ s} = bgwLaw ν s :=
  (measurePreserving_funUnique (bgwLaw ν) (Fin 1)).measure_preimage_equiv s

/-- For a forest of one tree, integrals over an event of this tree are integrals against the law of
the tree. -/
theorem setLIntegral_bgwForestLaw_one (ν : Measure ℕ) (s : Set LocallyFiniteTree)
    (f : LocallyFiniteTree → ℝ≥0∞) :
    ∫⁻ F in {F | F 0 ∈ s}, f (F 0) ∂bgwForestLaw ν 1 = ∫⁻ T in s, f T ∂bgwLaw ν :=
  (measurePreserving_funUnique (bgwLaw ν) (Fin 1)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) f s

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

/-- The law of a forest of independent BGW trees is a probability measure. -/
instance (r : ℕ) : IsProbabilityMeasure (bgwForestLaw ν r) := by
  rw [bgwForestLaw]
  infer_instance

omit [IsProbabilityMeasure ν] in
/-- If `ν` is not a probability measure, then `bgwForestLaw ν r` is zero for `r ≠ 0`. -/
theorem bgwForestLaw_of_not_isProbabilityMeasure (hν : ¬ IsProbabilityMeasure ν) {r : ℕ}
    (hr : r ≠ 0) : bgwForestLaw ν r = 0 := by
  rw [bgwForestLaw, bgwLaw_of_not_isProbabilityMeasure hν, ← measure_univ_eq_zero, pi_univ]
  simp [hr]

omit [IsProbabilityMeasure ν] in
/-- For an arbitrary measure `ν`, the law `bgwForestLaw ν r` is zero or a probability measure. -/
instance (r : ℕ) : IsZeroOrProbabilityMeasure (bgwForestLaw ν r) := by
  rw [bgwForestLaw]
  infer_instance

/-- A finite plane forest `f` is the forest of `f.length` independent BGW trees with probability
`∏_{u ∈ f} ν {k_u(f)}`, the product over the depth-first word of `f`. -/
theorem bgwForestLaw_singleton (f : PlaneForest Unit) :
    bgwForestLaw ν f.length {fun i ↦ f[i].toLocallyFinite} =
      (f.degrees.map fun k ↦ ν {k}).prod := by
  rw [bgwForestLaw, pi_singleton]
  simp only [bgwLaw_singleton, Fin.getElem_fin]
  rw [Fin.prod_univ_fun_getElem f fun t ↦ (t.degrees.map fun k ↦ ν {k}).prod,
    PlaneForest.degrees_eq_flatMap, List.map_flatMap, List.flatMap_def, List.prod_flatten]
  simp [Function.comp_def]

/-! ### The law of the depth-first word -/

/-- **The depth-first word of a BGW forest.** The word of the numbers of children, in depth-first
order, of `r` independent BGW trees has the law of an independent sequence of law `ν` stopped when
its walk first equals `-r`. Both words are `none` when undefined: for a forest with an infinite
tree, and for a walk that never equals `-r`. -/
theorem bgwForestLaw_degrees_mem (r : ℕ) (S : Set (Option (List ℕ))) :
    bgwForestLaw ν r {F | (List.ofFn F).toPlaneForest?.map PlaneForest.degrees ∈ S} =
      infinitePi (fun _ : ℕ ↦ ν) {x | firstPassageWord r x ∈ S} := by
  -- For a forest code both events are cylinders; for other words both are empty.
  have hempty {w : List ℕ} (hw : ¬w.IsForestCode r) :
      {F : Fin r → LocallyFiniteTree |
        (List.ofFn F).toPlaneForest?.map PlaneForest.degrees = some w} = ∅ ∧
      {x | firstPassageWord r x = some w} = ∅ :=
    ⟨Set.eq_empty_of_forall_notMem fun _ hF ↦
        hw (by simpa using List.isForestCode_of_map_degrees_toPlaneForest?_eq hF),
      Set.eq_empty_of_forall_notMem fun _ hx ↦ hw (firstPassageWord_eq_some_iff.1 hx).1⟩
  let : MeasurableSpace (Option (List ℕ)) := ⊤
  refine measure_mem_eq_of_forall_eq_some
    (fun w ↦ List.measurable_map_degrees_toPlaneForest?_ofFn r (measurableSet_singleton (some w)))
    (fun w ↦ measurable_firstPassageWord r (measurableSet_singleton (some w))) (fun w ↦ ?_) S
  by_cases hw : w.IsForestCode r
  · obtain ⟨f, ⟨rfl, rfl⟩, -⟩ := List.isForestCode_iff_existsUnique.1 hw
    rw [f.setOf_map_degrees_toPlaneForest?_eq, bgwForestLaw_singleton,
      setOf_firstPassageWord_eq_some hw, infinitePi_wordCylinder]
  · rw [(hempty hw).1, (hempty hw).2, measure_empty, measure_empty]

/-- The depth-first word of `r` independent BGW trees is `w` with the probability that `w` is the
first-passage word at `-r` of an independent sequence of law `ν`. -/
theorem bgwForestLaw_degrees_eq (r : ℕ) (w : List ℕ) :
    bgwForestLaw ν r {F | (List.ofFn F).toPlaneForest?.map PlaneForest.degrees = some w} =
      infinitePi (fun _ : ℕ ↦ ν) {x | firstPassageWord r x = some w} := by
  simpa only [Set.mem_singleton_iff] using bgwForestLaw_degrees_mem ν r {some w}

/-- **The depth-first word of a BGW tree** (Le Gall, Corollary 1.6). The word of the numbers of
children of a BGW tree, in depth-first order, has the law of an independent sequence of law `ν`
stopped when its walk first equals `-1`. Both words are `none` when undefined: for an infinite tree,
and for a walk that never equals `-1`. -/
theorem bgwLaw_degrees_mem (S : Set (Option (List ℕ))) :
    bgwLaw ν {T | T.toPlaneTree?.map PlaneTree.degrees ∈ S} =
      infinitePi (fun _ : ℕ ↦ ν) {x | firstPassageWord 1 x ∈ S} := by
  rw [← bgwForestLaw_degrees_mem, ← bgwForestLaw_one_preimage]
  simp [Function.comp_def]

/-- The depth-first word of the BGW tree is `w` with the probability that `w` is the first-passage
word at `-1` of an independent sequence of law `ν`. -/
theorem bgwLaw_degrees_eq (w : List ℕ) :
    bgwLaw ν {T | T.toPlaneTree?.map PlaneTree.degrees = some w} =
      infinitePi (fun _ : ℕ ↦ ν) {x | firstPassageWord 1 x = some w} := by
  simpa only [Set.mem_singleton_iff] using bgwLaw_degrees_mem ν {some w}

/-! ### Infinite trees -/

/-- One of `r` independent BGW trees is infinite with the probability that the walk with steps
`x i - 1` never equals `-r`. -/
theorem bgwForestLaw_exists_not_isFinite (r : ℕ) :
    bgwForestLaw ν r {F | ∃ i, ¬(F i).IsFinite} =
      infinitePi (fun _ : ℕ ↦ ν) {x | ∀ n, forestWalk x n ≠ -r} := by
  simpa [List.mem_ofFn] using bgwForestLaw_degrees_mem ν r {none}

/-- The BGW tree is infinite with the probability that the walk with steps `x i - 1` never equals
`-1`. -/
theorem bgwLaw_not_isFinite :
    bgwLaw ν {T | ¬T.IsFinite} = infinitePi (fun _ : ℕ ↦ ν) {x | ∀ n, forestWalk x n ≠ -1} := by
  simpa [toPlaneTree?_eq_none_iff] using bgwLaw_degrees_mem ν {none}

/-- If the offspring mean is at most `1` and the offspring law is not the point mass at `1`, the
walk with steps `x i - 1` almost surely reaches every level `-r`. -/
theorem ae_exists_forestWalk_eq_neg {ν : Measure ℕ} (hmean : ν.offspringMean ≤ 1)
    (hν : ν {1} ≠ 1) (r : ℕ) : ∀ᵐ x ∂infinitePi (fun _ : ℕ ↦ ν), ∃ n, forestWalk x n = -r := by
  by_cases hP : IsProbabilityMeasure ν
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hP (h 0)]
  have hF : ∀ᵐ F ∂bgwForestLaw ν r, ∀ i, (F i).IsFinite := by
    rw [bgwForestLaw_def]
    exact ae_all_iff.2 fun i ↦ (measurePreserving_eval _ i).quasiMeasurePreserving.ae
      ((ae_isFinite_bgwLaw_iff ν).2 ⟨hmean, hν⟩)
  have h0 : bgwForestLaw ν r {F | ∃ i, ¬(F i).IsFinite} = 0 := by
    simpa only [ae_iff, not_forall] using hF
  rw [bgwForestLaw_exists_not_isFinite] at h0
  simpa only [ae_iff, not_exists] using h0

/-! ### The height -/

omit [IsProbabilityMeasure ν] in
/-- **The height of a BGW forest.** One of `r` independent BGW trees reaches generation `h` with the
probability that the height process of an independent sequence of law `ν` reaches `h` before its
walk first equals `-r`. The trees may be infinite, and the walk may never equal `-r`. -/
theorem bgwForestLaw_exists_generationSize_ne_zero_eq_hittingAfter_forestHeight (r h : ℕ) :
    bgwForestLaw ν r {F | ∃ i, (F i).generationSize h ≠ 0} =
      infinitePi (fun _ : ℕ ↦ ν)
        {x | ∃ k : ℕ, k < Function.hittingAfter (forestWalk x) {-(r : ℤ)} 0 ∧
          h ≤ forestHeight x k} := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  -- If `ν` is not a probability measure, then both sides are `0`.
  · rw [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0)]
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · simp [bgwForestLaw_of_not_isProbabilityMeasure ν hν hr]
  -- Both events are read on the depth-first word: it is undefined, or it is the word of a forest
  -- in which some tree has height at least `h`.
  have hword := bgwForestLaw_degrees_mem ν r
    {o | ∀ f : PlaneForest Unit, o = some f.degrees → ∃ t ∈ f, h ≤ t.height}
  convert hword using 2
  · ext F
    have hi : (∃ i, (F i).generationSize h ≠ 0) ↔
        ∃ T ∈ List.ofFn F, T.generationSize h ≠ 0 := by simp [List.mem_ofFn]
    simp only [Set.mem_ofPred_eq, hi]
    rcases hf : (List.ofFn F).toPlaneForest? with _ | f
    · obtain ⟨T, hT, hinf⟩ := List.toPlaneForest?_eq_none_iff.1 hf
      rw [isFinite_iff_exists_generationSize_eq_zero, not_exists] at hinf
      exact iff_of_true ⟨T, hT, hinf h⟩ (by simp)
    · rw [← List.toPlaneForest?_eq_some_iff.1 hf]
      simp [PlaneForest.degrees_injective.eq_iff]
  · ext x
    simp only [Set.mem_ofPred_eq]
    rcases hw : firstPassageWord r x with _ | w
    · simpa [hittingAfter_forestWalk_eq_top_iff.2 hw] using
        exists_le_forestHeight_of_forall_ne (firstPassageWord_eq_none_iff.1 hw) h
    · obtain ⟨f, ⟨rfl, rfl⟩, -⟩ :=
        List.isForestCode_iff_existsUnique.1 (firstPassageWord_eq_some_iff.1 hw).1
      rw [exists_lt_hittingAfter_le_forestHeight_iff hw]
      simp [PlaneForest.degrees_injective.eq_iff]

omit [IsProbabilityMeasure ν] in
/-- **The height of a BGW tree.** The BGW tree reaches generation `h` with the probability that the
height process of an independent sequence of law `ν` reaches `h` before its walk first equals `-1`.
The tree may be infinite, and the walk may never equal `-1`. -/
theorem bgwLaw_generationSize_ne_zero_eq_hittingAfter_forestHeight (h : ℕ) :
    bgwLaw ν {T | T.generationSize h ≠ 0} =
      infinitePi (fun _ : ℕ ↦ ν)
        {x | ∃ k : ℕ, k < Function.hittingAfter (forestWalk x) {-1} 0 ∧ h ≤ forestHeight x k} := by
  rw [← bgwForestLaw_one_preimage]
  simpa using bgwForestLaw_exists_generationSize_ne_zero_eq_hittingAfter_forestHeight ν 1 h

/-! ### The number of vertices -/

/-- The total number of vertices of `r` independent BGW trees has the law of the first time at which
the walk with steps `x i - 1` equals `-r`. -/
theorem bgwForestLaw_sum_vertexCount_eq_hittingAfter (r n : ℕ) :
    bgwForestLaw ν r {F | ∑ i, (F i).vertexCount = n} =
      infinitePi (fun _ : ℕ ↦ ν)
        {x | Function.hittingAfter (forestWalk x) {-(r : ℤ)} 0 = n} := by
  have h := bgwForestLaw_degrees_mem ν r {o | ∃ w, o = some w ∧ w.length = n}
  simp only [hittingAfter_forestWalk_eq_natCast_iff]
  refine Eq.trans (congrArg _ ?_) h
  ext F
  simp only [Set.mem_ofPred_eq, sum_vertexCount_eq_natCast_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f.degrees, by rw [hf, Option.map_some], f.length_degrees⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 hw
    exact ⟨f, hf, f.length_degrees.symm⟩

/-- The event of `bgwForestLaw_sum_vertexCount_eq_hittingAfter` written with sums of the steps, the
form in which the theorems on first passage times of random walks state it: `r` independent BGW
trees have `n` vertices in total with the probability that the walk `r + ∑ i < s, (x i - 1)` is
first at `0` at time `s = n`. -/
theorem bgwForestLaw_sum_vertexCount_eq_firstHit (r n : ℕ) :
    bgwForestLaw ν r {F | ∑ i, (F i).vertexCount = n} =
      infinitePi (fun _ : ℕ ↦ ν)
        {x | (∀ s < n, 0 < (r : ℤ) + ∑ i ∈ Finset.range s, ((x i : ℤ) - 1)) ∧
          (r : ℤ) + ∑ i ∈ Finset.range n, ((x i : ℤ) - 1) = 0} := by
  rw [bgwForestLaw_sum_vertexCount_eq_hittingAfter]
  congr 1
  ext x
  simp only [hittingAfter_forestWalk_eq_natCast_iff_forestWalk, forestWalk_eq_sum,
    Set.mem_ofPred_eq]
  exact and_congr (forall₂_congr fun j _ ↦ by omega) (by omega)

omit [IsProbabilityMeasure ν] in
/-- A forest of `r` trees has at least `r` vertices, so it has `n < r` vertices with probability
`0`. -/
theorem bgwForestLaw_sum_vertexCount_eq_zero_of_lt {r n : ℕ} (hr : n < r) :
    bgwForestLaw ν r {F | ∑ i, (F i).vertexCount = n} = 0 := by
  refine (congrArg _ (Set.eq_empty_of_forall_notMem fun F hF ↦ ?_)).trans measure_empty
  have hle : (r : ℕ∞) ≤ ∑ i, (F i).vertexCount := by
    simpa using Finset.card_nsmul_le_sum Finset.univ (fun i ↦ (F i).vertexCount) 1
      fun i _ ↦ (F i).one_le_vertexCount
  rw [hF.out, Nat.cast_le] at hle
  omega

/-- `r` independent BGW trees have at least `n` vertices in total, possibly infinitely many, with
the probability that the walk with steps `x i - 1` stays above `-r` before time `n`. -/
theorem bgwForestLaw_setOf_le_sum_vertexCount (r n : ℕ) :
    bgwForestLaw ν r {F | (n : ℕ∞) ≤ ∑ i, (F i).vertexCount} =
      infinitePi (fun _ : ℕ ↦ ν) {x | ∀ j < n, -(r : ℤ) < forestWalk x j} := by
  convert bgwForestLaw_degrees_mem ν r {o | ∀ w, o = some w → n ≤ w.length} using 2
  · ext F
    have hsum : ∑ i, (F i).vertexCount = ((List.ofFn F).map vertexCount).sum := by
      simp [List.map_ofFn, List.sum_ofFn]
    have hle (a : ℕ∞) : (n : ℕ∞) ≤ a ↔ ∀ m : ℕ, a = m → n ≤ m := by
      induction a using ENat.recTopCoe <;> simp
    simp only [Set.mem_ofPred_eq, hle, hsum, List.sum_map_vertexCount_eq_natCast_iff]
    simp
  · ext x
    rw [Set.mem_ofPred_eq, ← natCast_le_hittingAfter_forestWalk_iff]
    refine ⟨fun hx w hw ↦ ?_, fun hx ↦ ?_⟩
    · rw [hittingAfter_forestWalk_eq_length hw] at hx
      exact WithTop.coe_le_coe.1 hx
    · rcases h : firstPassageWord r x with _ | w
      · rw [hittingAfter_forestWalk_eq_top_iff.2 h]
        exact le_top
      · rw [hittingAfter_forestWalk_eq_length h]
        exact WithTop.coe_le_coe.2 (hx w h)

omit [IsProbabilityMeasure ν] in
/-- The total number of vertices of `r` independent BGW trees, possibly infinite, has law the `r`-th
convolution power on `ℕ∞` of the law of the number of vertices of one tree. -/
theorem hasLaw_sum_vertexCount_bgwForestLaw (r : ℕ) :
    HasLaw (fun F : Fin r → LocallyFiniteTree ↦ ∑ i, (F i).vertexCount)
      (((bgwLaw ν).map LocallyFiniteTree.vertexCount).convolutionPower r) (bgwForestLaw ν r) := by
  have hm := LocallyFiniteTree.measurable_vertexCount
  by_cases hν : IsProbabilityMeasure ν
  swap
  · -- Otherwise both sides are zero, or `r = 0`.
    refine ⟨(Finset.measurable_fun_sum _ fun i _ ↦
      hm.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    rcases r with _ | r
    · simp [bgwForestLaw_def]
    · rw [bgwForestLaw_of_not_isProbabilityMeasure ν hν r.succ_ne_zero, Measure.map_zero,
        bgwLaw_of_not_isProbabilityMeasure hν, Measure.map_zero, convolutionPower_succ, conv_zero]
  have := (isProbabilityMeasure_map_iff (μ := bgwLaw ν) hm.aemeasurable).2 inferInstance
  rw [bgwForestLaw_def]
  exact (hasLaw_sum_pi_convolutionPower _ r).fun_comp
    (measurePreserving_pi _ _ fun _ ↦ hm.measurePreserving _).hasLaw

omit [IsProbabilityMeasure ν] in
/-- **Splitting a forest.** The probability that `r + s` independent BGW trees have `n` vertices in
total is the sum over `i + j = n` of the probability that `r` trees have `i` vertices times the
probability that `s` trees have `j` vertices. -/
theorem bgwForestLaw_add_sum_vertexCount (r s n : ℕ) :
    bgwForestLaw ν (r + s) {F | ∑ i, (F i).vertexCount = n} =
      ∑ p ∈ Finset.antidiagonal n, bgwForestLaw ν r {F | ∑ i, (F i).vertexCount = p.1} *
        bgwForestLaw ν s {F | ∑ i, (F i).vertexCount = p.2} := by
  have h (r n : ℕ) : bgwForestLaw ν r {F | ∑ i, (F i).vertexCount = n} =
      ((bgwLaw ν).map LocallyFiniteTree.vertexCount).convolutionPower r {(n : ℕ∞)} :=
    (hasLaw_sum_vertexCount_bgwForestLaw ν r).measure_eq (p := (· = (n : ℕ∞))) .of_discrete
  simp only [h, convolutionPower_add, conv_apply_singleton_enat]

omit [IsProbabilityMeasure ν] in
/-- If the BGW tree is finite almost surely, then the probability that a forest of `r` independent
BGW trees has at least `n` vertices is the sum over `j` of the probabilities that it has exactly
`j + n` vertices. -/
theorem bgwForestLaw_real_setOf_le_sum_vertexCount_eq_tsum
    (hfin : ∀ᵐ T ∂bgwLaw ν, T.vertexCount ≠ ⊤) (r n : ℕ) :
    (bgwForestLaw ν r).real {F | (n : ℕ∞) ≤ ∑ i, (F i).vertexCount} =
      ∑' j : ℕ, (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = ((j + n : ℕ) : ℕ∞)} := by
  have hm : Measurable fun F : Fin r → LocallyFiniteTree ↦ ∑ i, (F i).vertexCount :=
    Finset.measurable_fun_sum _ fun i _ ↦
      LocallyFiniteTree.measurable_vertexCount.comp (measurable_pi_apply i)
  have hdisj : Pairwise (Function.onFun Disjoint fun j : ℕ ↦
      {F : Fin r → LocallyFiniteTree | ∑ i, (F i).vertexCount = ((j + n : ℕ) : ℕ∞)}) :=
    (pairwise_disjoint_fiber fun F : Fin r → LocallyFiniteTree ↦
      ∑ i, (F i).vertexCount).comp_of_injective fun i j hij ↦ by simpa using hij
  rw [← measureReal_iUnion hdisj fun j ↦ hm (measurableSet_singleton _), bgwForestLaw_def]
  refine measureReal_congr ((ae_pi_of_ae fun _ : Fin r ↦ hfin).mono fun F hF ↦ ?_)
  have hsum : ∑ i, (F i).vertexCount ≠ ⊤ := WithTop.sum_ne_top.2 fun i _ ↦ hF i
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hsum
  simp only [← hk, Set.mem_ofPred_eq, Set.mem_iUnion, Nat.cast_le, Nat.cast_inj]
  exact ⟨fun h ↦ ⟨k - n, by omega⟩, fun ⟨j, hj⟩ ↦ by omega⟩

/-- If the BGW tree is finite almost surely, then the probabilities that a forest of `r` independent
BGW trees has `n` vertices add up to `1`. -/
theorem tsum_bgwForestLaw_real_sum_vertexCount_eq_one
    (hfin : ∀ᵐ T ∂bgwLaw ν, T.vertexCount ≠ ⊤) (r : ℕ) :
    ∑' n : ℕ, (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} = 1 := by
  simpa using (bgwForestLaw_real_setOf_le_sum_vertexCount_eq_tsum ν hfin r 0).symm

omit [IsProbabilityMeasure ν] in
/-- If the BGW tree is finite almost surely, then the probability that it has at least `n` vertices
is the sum over `j` of the probabilities that it has exactly `j + n` vertices. -/
theorem bgwLaw_real_setOf_le_vertexCount_eq_tsum (hfin : ∀ᵐ T ∂bgwLaw ν, T.vertexCount ≠ ⊤)
    (n : ℕ) :
    (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount} =
      ∑' j : ℕ, (bgwLaw ν).real {T | T.vertexCount = ((j + n : ℕ) : ℕ∞)} := by
  simp_rw [measureReal_def, ← bgwForestLaw_one_preimage]
  simpa [measureReal_def] using bgwForestLaw_real_setOf_le_sum_vertexCount_eq_tsum ν hfin 1 n

/-- The number of vertices of the BGW tree has the law of the first time at which the walk with
steps `x i - 1` equals `-1`. -/
theorem bgwLaw_vertexCount_eq_hittingAfter (n : ℕ) :
    bgwLaw ν {T | T.vertexCount = n} =
      infinitePi (fun _ : ℕ ↦ ν) {x | Function.hittingAfter (forestWalk x) {-1} 0 = n} := by
  rw [← bgwForestLaw_one_preimage]
  simpa using bgwForestLaw_sum_vertexCount_eq_hittingAfter ν 1 n

/-- The BGW tree has at least `n` vertices, possibly infinitely many, with the probability that the
walk with steps `x i - 1` is nonnegative before time `n`. -/
theorem bgwLaw_setOf_le_vertexCount (n : ℕ) :
    bgwLaw ν {T | (n : ℕ∞) ≤ T.vertexCount} =
      infinitePi (fun _ : ℕ ↦ ν) {x | ∀ j < n, 0 ≤ forestWalk x j} := by
  rw [← bgwForestLaw_one_preimage]
  simpa [neg_lt_iff_pos_add, Int.lt_add_one_iff] using bgwForestLaw_setOf_le_sum_vertexCount ν 1 n

/-! ### Functions of the word invariant under rotations -/

/-- A function of the depth-first word of `r` independent BGW trees has the same integral as this
function of the first-passage word at `-r` of an independent sequence of law `ν`. Both words are
`none` when undefined. -/
theorem lintegral_bgwForestLaw_degrees (r : ℕ) (H : Option (List ℕ) → ℝ≥0∞) :
    ∫⁻ F, H ((List.ofFn F).toPlaneForest?.map PlaneForest.degrees) ∂bgwForestLaw ν r =
      ∫⁻ x, H (firstPassageWord r x) ∂infinitePi fun _ : ℕ ↦ ν := by
  let : MeasurableSpace (Option (List ℕ)) := ⊤
  have hword : Measurable fun F : Fin r → LocallyFiniteTree ↦
      (List.ofFn F).toPlaneForest?.map PlaneForest.degrees :=
    List.measurable_map_degrees_toPlaneForest?_ofFn r
  have hlaw : (bgwForestLaw ν r).map
        (fun F ↦ (List.ofFn F).toPlaneForest?.map PlaneForest.degrees) =
      (infinitePi fun _ : ℕ ↦ ν).map (firstPassageWord r) := by
    ext S hS
    rw [map_apply hword hS, map_apply (measurable_firstPassageWord r) hS]
    exact bgwForestLaw_degrees_mem ν r S
  rw [← lintegral_map measurable_from_top hword, hlaw,
    lintegral_map measurable_from_top (measurable_firstPassageWord r)]

/-- On the event that `r` independent BGW trees have `n` vertices in total, their depth-first word
is distributed as `n` independent offspring numbers on the event that these code a forest of `r`
trees. -/
theorem setLIntegral_bgwForestLaw_degrees (r n : ℕ) (G : List ℕ → ℝ≥0∞) :
    ∫⁻ F in {F | ∑ i, (F i).vertexCount = n},
        (List.ofFn F).toPlaneForest?.elim 0 (fun f ↦ G f.degrees) ∂bgwForestLaw ν r =
      ∫⁻ x in {x : Fin n → ℕ | (List.ofFn x).IsForestCode r}, G (List.ofFn x)
        ∂Measure.pi fun _ ↦ ν := by
  -- The function of the optional word that is `G` at the words of length `n` and `0` elsewhere.
  let H : Option (List ℕ) → ℝ≥0∞ := fun o ↦ o.elim 0 ({w | w.length = n}.indicator G)
  calc
    _ = ∫⁻ F, H ((List.ofFn F).toPlaneForest?.map PlaneForest.degrees) ∂bgwForestLaw ν r := by
      rw [← lintegral_indicator (measurableSet_eq_fun (by fun_prop) measurable_const)]
      refine lintegral_congr fun F ↦ ?_
      rw [Set.indicator_apply]
      split_ifs with hF
      · obtain ⟨f, hf, hn⟩ := sum_vertexCount_eq_natCast_iff.1 hF
        simp [H, hf, hn]
      · rcases hf : (List.ofFn F).toPlaneForest? with _ | f
        · simp [H]
        · have hn : f.size ≠ n := fun hn ↦ hF (sum_vertexCount_eq_natCast_iff.2 ⟨f, hf, hn⟩)
          simp [H, hn]
    _ = ∫⁻ x : ℕ → ℕ, {x : Fin n → ℕ | (List.ofFn x).IsForestCode r}.indicator
        (fun x ↦ G (List.ofFn x)) (fun i ↦ x i) ∂infinitePi fun _ : ℕ ↦ ν := by
      rw [lintegral_bgwForestLaw_degrees]
      refine lintegral_congr fun x ↦ ?_
      have hx : x ∈ PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ x i) :=
        PiNat.mem_wordCylinder_iff.2 fun i hi ↦ by simp
      by_cases hcode : (List.ofFn fun i : Fin n ↦ x i).IsForestCode r
      · simp [H, firstPassageWord_eq_some_iff.2 ⟨hcode, hx⟩, hcode]
      · rcases h : firstPassageWord r x with _ | w
        · simp [H, hcode]
        · obtain ⟨hw, hwx⟩ := firstPassageWord_eq_some_iff.1 h
          have hne : w.length ≠ n := by
            rintro rfl
            refine hcode ?_
            convert hw
            exact List.ext_getElem (by simp) fun i _ hi ↦ by
              simpa using PiNat.mem_wordCylinder_iff.1 hwx i hi
          simp [H, hcode, hne]
    _ = _ := by
      rw [(measurePreserving_infinitePi_comp_of_injective (fun _ : ℕ ↦ ν)
        (Fin.val_injective (n := n))).lintegral_comp .of_discrete, infinitePi_eq_pi,
        lintegral_indicator .of_discrete]

/-- **Kemperman's formula for functions invariant under rotations.** Let `G` be a nonnegative
function of words that is invariant under rotations of the words of length `n` whose sum plus `r` is
`n`. Then `n` times the integral of `G` at the depth-first word of `r` independent BGW trees, over
the event that they have `n` vertices in total, is `r` times the integral of `G` at `n` independent
offspring numbers, over the event that their sum plus `r` is `n`. For `n = 0` both sides vanish, and
for `n < r` neither event occurs. -/
theorem natCast_mul_setLIntegral_bgwForestLaw_degrees (r n : ℕ) {G : List ℕ → ℝ≥0∞}
    (hG : ∀ w, w.length = n → w.sum + r = n → ∀ i, G (w.rotate i) = G w) :
    (n : ℝ≥0∞) * ∫⁻ F in {F | ∑ i, (F i).vertexCount = n},
        (List.ofFn F).toPlaneForest?.elim 0 (fun f ↦ G f.degrees) ∂bgwForestLaw ν r =
      r * ∫⁻ x in {x : Fin n → ℕ | ∑ i, x i + r = n}, G (List.ofFn x) ∂Measure.pi fun _ ↦ ν := by
  rw [setLIntegral_bgwForestLaw_degrees, natCast_mul_setLIntegral_pi_isForestCode ν r n hG]

/-- Kemperman's formula for a BGW tree and a nonnegative function `G` of words that is invariant
under rotations of the words of length `n` whose sum plus `1` is `n`: `n` times the integral of `G`
at the depth-first word of the tree, over the event that it has `n` vertices, is the integral of `G`
at `n` independent offspring numbers, over the event that their sum plus `1` is `n`. -/
theorem natCast_mul_setLIntegral_bgwLaw_degrees (n : ℕ) {G : List ℕ → ℝ≥0∞}
    (hG : ∀ w, w.length = n → w.sum + 1 = n → ∀ i, G (w.rotate i) = G w) :
    (n : ℝ≥0∞) * ∫⁻ T in {T | T.vertexCount = n},
        T.toPlaneTree?.elim 0 (fun t ↦ G t.degrees) ∂bgwLaw ν =
      ∫⁻ x in {x : Fin n → ℕ | ∑ i, x i + 1 = n}, G (List.ofFn x) ∂Measure.pi fun _ ↦ ν := by
  rw [← setLIntegral_bgwForestLaw_one]
  simpa [Function.comp_def] using natCast_mul_setLIntegral_bgwForestLaw_degrees ν 1 n hG

/-- Kemperman's formula for forests, with the event that the sum of `n` independent offspring
numbers plus `r` is `n`, written under their joint law. It holds for all `r` and `n`. -/
theorem natCast_mul_bgwForestLaw_sum_vertexCount_eq_pi (r n : ℕ) :
    (n : ℝ≥0∞) * bgwForestLaw ν r {F | ∑ i, (F i).vertexCount = n} =
      r * Measure.pi (fun _ ↦ ν) {x : Fin n → ℕ | ∑ i, x i + r = n} := by
  have h := natCast_mul_setLIntegral_bgwForestLaw_degrees ν r n (G := fun _ ↦ 1) fun _ _ _ _ ↦ rfl
  rw [setLIntegral_one] at h
  rw [← h, ← setLIntegral_one]
  congr 1
  refine setLIntegral_congr_fun (measurableSet_eq_fun (by fun_prop) measurable_const) fun F hF ↦ ?_
  obtain ⟨f, hf, -⟩ := sum_vertexCount_eq_natCast_iff.1 hF
  simp [hf]

variable {ν} in
/-- Finite trees have leaves, so a forest of `r ≠ 0` independent BGW trees has `n` vertices with
probability `0` when the offspring law does not charge `0`. For `r = 0` the forest is empty, and
has `0` vertices. -/
theorem bgwForestLaw_sum_vertexCount_eq_zero_of_apply_zero (h0 : ν {0} = 0) {r : ℕ} (hr : r ≠ 0)
    (n : ℕ) : bgwForestLaw ν r {F | ∑ i, (F i).vertexCount = n} = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact bgwForestLaw_sum_vertexCount_eq_zero_of_lt ν (Nat.pos_of_ne_zero hr)
  -- If `n` numbers and `r` add up to `n`, then one of the numbers is `0`.
  have hpi : Measure.pi (fun _ ↦ ν) {x : Fin n → ℕ | ∑ i, x i + r = n} = 0 := by
    refine measure_mono_null (t := ⋃ i, Function.eval i ⁻¹' {0}) (fun x hx ↦ ?_)
      (measure_iUnion_null fun i ↦ (quasiMeasurePreserving_eval _ i).preimage_null h0)
    by_contra hx0
    have hle : ∑ _i : Fin n, 1 ≤ ∑ i, x i := Finset.sum_le_sum fun i _ ↦
      Nat.one_le_iff_ne_zero.2 fun hi ↦ hx0 (Set.mem_iUnion.2 ⟨i, hi⟩)
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
    omega
  have h := natCast_mul_bgwForestLaw_sum_vertexCount_eq_pi ν r n
  rw [hpi, mul_zero] at h
  exact (mul_eq_zero.1 h).resolve_left (by simpa)

variable {ν} in
/-- When the offspring law does not charge `0`, `r` independent BGW trees have `n ≠ 0` vertices in
total with probability `0`, for every `r`: for `r = 0` the forest is empty, and has `0` vertices. -/
theorem bgwForestLaw_sum_vertexCount_eq_zero_of_apply_zero_of_ne_zero (h0 : ν {0} = 0) (r : ℕ)
    {n : ℕ} (hn : n ≠ 0) : bgwForestLaw ν r {F | ∑ i, (F i).vertexCount = n} = 0 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [eq_comm (a := (0 : ℕ∞)), hn]
  · exact bgwForestLaw_sum_vertexCount_eq_zero_of_apply_zero h0 hr n

/-- **Kemperman's formula for forests.** For `r ≤ n`, `n` times the probability that `r` independent
BGW trees have `n` vertices in total is `r` times the probability that `n` independent offspring
numbers add up to `n - r`. -/
theorem natCast_mul_bgwForestLaw_sum_vertexCount {r n : ℕ} (hrn : r ≤ n) :
    (n : ℝ≥0∞) * bgwForestLaw ν r {F | ∑ i, (F i).vertexCount = n} =
      r * ν.convolutionPower n {n - r} := by
  have h := infinitePi_setOf_sum_mem ν (Finset.univ : Finset (Fin n))
    (measurableSet_singleton (n - r)).nullMeasurableSet
  simp only [infinitePi_eq_pi, Set.mem_singleton_iff, eq_tsub_iff_add_eq_of_le hrn,
    Finset.card_univ, Fintype.card_fin] at h
  rw [natCast_mul_bgwForestLaw_sum_vertexCount_eq_pi, h]

/-- Let `r ≥ 1` and let `G` be a nonnegative function of words that is invariant under rotations of
the words of length `n` whose sum plus `r` is `n`. The integral of `G` at the depth-first word of
`r` independent BGW trees conditioned to have `n` vertices in total is the integral of `G` at `n`
independent offspring numbers conditioned on the event that their sum plus `r` is `n`. Both sides
are `0` when the conditioning events have probability `0`. For `r = 0` and `n > 0` the left side is
`0`, but the right side can be positive. -/
theorem lintegral_cond_bgwForestLaw_degrees {r : ℕ} (hr : r ≠ 0) (n : ℕ) {G : List ℕ → ℝ≥0∞}
    (hG : ∀ w, w.length = n → w.sum + r = n → ∀ i, G (w.rotate i) = G w) :
    ∫⁻ F, (List.ofFn F).toPlaneForest?.elim 0 (fun f ↦ G f.degrees)
        ∂(bgwForestLaw ν r)[|{F | ∑ i, (F i).vertexCount = n}] =
      ∫⁻ x, G (List.ofFn x) ∂(Measure.pi fun _ : Fin n ↦ ν)[|{x | ∑ i, x i + r = n}] := by
  simp only [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · -- Neither event occurs.
    rw [setLIntegral_bgwForestLaw_degrees]
    simp [hr]
  have hn₀ : (n : ℝ≥0∞) ≠ 0 := by simpa
  have hr₀ : (r : ℝ≥0∞) ≠ 0 := by simpa
  rw [← ENNReal.div_eq_inv_mul, ← ENNReal.div_eq_inv_mul,
    ← ENNReal.mul_div_mul_left _ _ hn₀ (ENNReal.natCast_ne_top n),
    natCast_mul_setLIntegral_bgwForestLaw_degrees ν r n hG,
    natCast_mul_bgwForestLaw_sum_vertexCount_eq_pi,
    ENNReal.mul_div_mul_left _ _ hr₀ (ENNReal.natCast_ne_top r)]

/-- Let `G` be a nonnegative function of words that is invariant under rotations of the words of
length `n` whose sum plus `1` is `n`. The integral of `G` at the depth-first word of a BGW tree
conditioned to have `n` vertices is the integral of `G` at `n` independent offspring numbers
conditioned on the event that their sum plus `1` is `n`. Both sides are `0` when the conditioning
events have probability `0`. -/
theorem lintegral_cond_bgwLaw_degrees (n : ℕ) {G : List ℕ → ℝ≥0∞}
    (hG : ∀ w, w.length = n → w.sum + 1 = n → ∀ i, G (w.rotate i) = G w) :
    ∫⁻ T, T.toPlaneTree?.elim 0 (fun t ↦ G t.degrees) ∂(bgwLaw ν)[|{T | T.vertexCount = n}] =
      ∫⁻ x, G (List.ofFn x) ∂(Measure.pi fun _ : Fin n ↦ ν)[|{x | ∑ i, x i + 1 = n}] := by
  rw [← lintegral_cond_bgwForestLaw_degrees ν one_ne_zero n hG]
  simp only [ProbabilityTheory.cond, lintegral_smul_measure]
  rw [← setLIntegral_bgwForestLaw_one, ← bgwForestLaw_one_preimage]
  simp [Function.comp_def]

/-- **The mean number of vertices with `k` children.** For `k + r ≤ n`, the number of vertices with
`k` children in a forest of `r` independent BGW trees, integrated over the event that the forest has
`n` vertices, is `r * ν {k}` times the probability that `n - 1` independent offspring numbers add up
to `n - r - k`. For `n < k + r` the left side is `0`, but the truncated subtractions can make the
right side positive. -/
theorem setLIntegral_bgwForestLaw_count_degrees {r n k : ℕ} (h : k + r ≤ n) :
    ∫⁻ F in {F | ∑ i, (F i).vertexCount = n},
        (List.ofFn F).toPlaneForest?.elim 0 (fun f ↦ (f.degrees.count k : ℝ≥0∞))
          ∂bgwForestLaw ν r =
      r * ν {k} * ν.convolutionPower (n - 1) {n - r - k} := by
  rcases n with _ | n
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ r = 0 := by omega
    simp
  -- Every offspring number is equal to `k` with the same probability on the event of the sum.
  have hset (i : Fin (n + 1)) : Measure.pi (fun _ : Fin (n + 1) ↦ ν)
      {x | x i = k ∧ ∑ j, x j + r = n + 1} = ν {k} * ν.convolutionPower n {n + 1 - r - k} := by
    have h' := infinitePi_setOf_sum_mem_inter_setOf_forall_eq ν (e := fun _ : Unit ↦ i)
      (Function.injective_of_subsingleton _) (fun _ ↦ Finset.mem_univ i) (fun _ ↦ k)
      (T := {n + 1 - r}) MeasurableSet.of_discrete.nullMeasurableSet
    have hk : {s | s + k + r = n + 1} = {n + 1 - r - k} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      omega
    simpa [infinitePi_eq_pi, hk, eq_tsub_iff_add_eq_of_le (Nat.le_of_add_left_le h),
      Set.ofPred_and, Set.inter_comm] using h'
  have hcount (x : Fin (n + 1) → ℕ) : ((List.ofFn x).count k : ℝ≥0∞) =
      ∑ i, {x : Fin (n + 1) → ℕ | x i = k}.indicator 1 x := by
    rw [List.count_ofFn]
    simp [Set.indicator_apply]
  refine (ENNReal.mul_right_inj (a := ((n + 1 : ℕ) : ℝ≥0∞)) (by simp) (by simp)).1 ?_
  rw [natCast_mul_setLIntegral_bgwForestLaw_degrees ν r (n + 1) (G := fun w ↦ (w.count k : ℝ≥0∞))
    fun w _ _ i ↦ by rw [(w.rotate_perm i).count_eq]]
  simp only [hcount]
  rw [lintegral_finsetSum _ fun _ _ ↦ .of_discrete]
  simp only [lintegral_indicator_one (.of_discrete : MeasurableSet _),
    restrict_apply (.of_discrete : MeasurableSet _), ← Set.ofPred_and, hset, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_tsub_cancel_right]
  ring

/-- For `k < n`, the number of vertices with `k` children in a BGW tree, integrated over the event
that the tree has `n` vertices, is `ν {k}` times the probability that `n - 1` independent offspring
numbers add up to `n - 1 - k`. -/
theorem setLIntegral_bgwLaw_count_degrees {n k : ℕ} (h : k < n) :
    ∫⁻ T in {T | T.vertexCount = n},
        T.toPlaneTree?.elim 0 (fun t ↦ (t.degrees.count k : ℝ≥0∞)) ∂bgwLaw ν =
      ν {k} * ν.convolutionPower (n - 1) {n - 1 - k} := by
  rw [← setLIntegral_bgwForestLaw_one]
  simpa [Function.comp_def] using
    setLIntegral_bgwForestLaw_count_degrees ν (r := 1) (Nat.succ_le_of_lt h)

/-- **The total progeny of a Galton–Watson process and the size of a forest.** The Galton–Watson
chain started from `r` individuals has total progeny `n` with the probability that `r` independent
BGW trees have `n` vertices in total. -/
theorem markovChainLaw_gwKernel_totalProgeny_eq_bgwForestLaw (r n : ℕ) :
    Probability.markovChainLaw (dirac r) ν.gwKernel {x | Probability.totalProgeny x = n} =
      bgwForestLaw ν r {F | ∑ i, (F i).vertexCount = n} := by
  rcases lt_or_ge n r with hr | hr
  · rw [markovChainLaw_gwKernel_totalProgeny_eq_zero_of_lt hr,
      bgwForestLaw_sum_vertexCount_eq_zero_of_lt ν hr]
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl := Nat.le_zero.1 hr
    rw [markovChainLaw_dirac_zero_gwKernel_totalProgeny_eq]
    simp
  · refine (ENNReal.mul_right_inj (Nat.cast_ne_zero.2 hn) (ENNReal.natCast_ne_top n)).1 ?_
    rw [natCast_mul_markovChainLaw_gwKernel_totalProgeny_eq hr,
      natCast_mul_bgwForestLaw_sum_vertexCount ν hr]

variable {ν} in
/-- The number of vertices of `r` independent BGW trees is congruent to `r` modulo the span of the
offspring law, whenever it is finite. For a span `d = 0`, that is `ν = δ₀`, it is `r`. -/
theorem modEq_offspringSpan_of_bgwForestLaw_sum_vertexCount_ne_zero {r n : ℕ}
    (h : bgwForestLaw ν r {F | ∑ i, (F i).vertexCount = n} ≠ 0) :
    n ≡ r [MOD ν.offspringSpan] := by
  rw [← markovChainLaw_gwKernel_totalProgeny_eq_bgwForestLaw] at h
  exact modEq_offspringSpan_of_markovChainLaw_gwKernel_totalProgeny_ne_zero h

end MeasureTheory.Measure
