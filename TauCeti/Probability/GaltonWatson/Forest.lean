/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.FirstPassage
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.GaltonWatson.Tree
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.MeasurableSpace.Option
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.RandomWalk.HittingTime

/-!
# The depth-first word of Bienaymé–Galton–Watson trees and forests

Let `ν` be an offspring law on `ℕ`, and let `x 0, x 1, …` be independent of law `ν`. The numbers of
children of the vertices of a Bienaymé–Galton–Watson (BGW) tree, listed in depth-first order, are
distributed as `x 0, …, x (τ - 1)`, where `τ` is the first time at which the walk with steps
`x i - 1` equals `-1`. The tree is infinite with the probability that the walk never equals `-1`.
The same holds for `r` independent BGW trees and the first passage at `-r`.

This turns statements on the sizes of BGW trees and forests into statements on the first passage of
a random walk. The hitting-time theorem for random walks then gives the law of the number of
vertices of a BGW forest.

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
* `MeasureTheory.Measure.bgwForestLaw_sum_vertexCount_eq_hittingAfter` and
  `MeasureTheory.Measure.bgwLaw_vertexCount_eq_hittingAfter`: the number of vertices has the law of
  the first-passage time.
* `MeasureTheory.Measure.natCast_mul_bgwForestLaw_sum_vertexCount`: **Kemperman's formula**
  `n P(|F_r| = n) = r P(ξ_1 + ⋯ + ξ_n = n - r)` for a forest `F_r` of `r ≤ n` BGW trees.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), Propositions 1.4 and
  1.5, pp. 251–252, and Corollary 1.6, p. 253.
* J. Pitman, *Combinatorial stochastic processes*, Lecture Notes in Math. 1875, Springer (2006),
  §6.2, (6.14), p. 128, and (6.17), p. 129.
* I. Kortchemski, *random-trees-lean*, github.com/igor-kortchemski/random-trees-lean, v1.0.1,
  module `BGW.LocallyFinite.ForestWalkLaw`: an earlier Lean formalization, in a different encoding,
  of the formula for forests (`BGW.natCast_mul_forestWeight_eq_pi`).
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

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

/-- The law of a forest of independent BGW trees is a probability measure. -/
instance (r : ℕ) : IsProbabilityMeasure (bgwForestLaw ν r) := by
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

/-- Two partially defined random variables with values in a countable type have the same law as soon
as they take each value with the same probability. -/
private theorem measure_mem_eq_of_forall_eq_some {Ω Ω' β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [Countable β] {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] {f : Ω → Option β} {g : Ω' → Option β}
    (hf : ∀ b, MeasurableSet {ω | f ω = some b}) (hg : ∀ b, MeasurableSet {ω | g ω = some b})
    (h : ∀ b, μ {ω | f ω = some b} = μ' {ω | g ω = some b}) (S : Set (Option β)) :
    μ {ω | f ω ∈ S} = μ' {ω | g ω ∈ S} := by
  let : MeasurableSpace (Option β) := ⊤
  have hf : Measurable f := Option.measurable_of_measurableSet_eq_some hf
  have hg : Measurable g := Option.measurable_of_measurableSet_eq_some hg
  have hmap : μ.map f = μ'.map g := ext_of_singleton_of_ne none fun o ho ↦ by
    obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 ho
    rw [map_apply hf (measurableSet_singleton _), map_apply hg (measurableSet_singleton _)]
    exact h b
  have hS : MeasurableSet S := .of_discrete
  have := congrArg (· S) hmap
  rwa [map_apply hf hS, map_apply hg hS] at this

/-- The forests with the depth-first word of a finite forest `f` consist of `f` alone. -/
private theorem setOf_map_degrees_toPlaneForest?_eq (f : PlaneForest Unit) :
    {F : Fin f.length → LocallyFiniteTree |
      (toPlaneForest? (List.ofFn F)).map PlaneForest.degrees = some f.degrees} =
      {fun i ↦ f[i].toLocallyFinite} := by
  ext F
  simp only [Set.mem_ofPred_eq, Option.map_eq_some_iff, PlaneForest.degrees_injective.eq_iff,
    exists_eq_right, toPlaneForest?_eq_some_iff, Set.mem_singleton_iff]
  rw [← List.ofFn_getElem_eq_map, List.ofFn_inj, eq_comm]
  simp only [Fin.getElem_fin]

/-- The depth-first word of a forest of `r` locally finite trees is a forest code for `r`. -/
private theorem isForestCode_of_map_degrees_toPlaneForest?_eq {r : ℕ}
    {F : Fin r → LocallyFiniteTree} {w : List ℕ}
    (h : (toPlaneForest? (List.ofFn F)).map PlaneForest.degrees = some w) : w.IsForestCode r := by
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 h
  have hlen := congrArg List.length (toPlaneForest?_eq_some_iff.1 hf)
  rw [List.length_map, List.length_ofFn] at hlen
  exact hlen ▸ f.isForestCode_degrees

/-- **The depth-first word of a BGW forest.** The word of the numbers of children, in depth-first
order, of `r` independent BGW trees has the law of an independent sequence of law `ν` stopped when
its walk first equals `-r`. Both words are `none` when undefined: for a forest with an infinite
tree, and for a walk that never equals `-r`. -/
theorem bgwForestLaw_degrees_mem (r : ℕ) (S : Set (Option (List ℕ))) :
    bgwForestLaw ν r {F | (toPlaneForest? (List.ofFn F)).map PlaneForest.degrees ∈ S} =
      infinitePi (fun _ : ℕ ↦ ν) {x | firstPassageWord r x ∈ S} := by
  -- For a forest code both events are cylinders; for other words both are empty.
  have hempty {w : List ℕ} (hw : ¬w.IsForestCode r) :
      {F : Fin r → LocallyFiniteTree |
        (toPlaneForest? (List.ofFn F)).map PlaneForest.degrees = some w} = ∅ ∧
      {x | firstPassageWord r x = some w} = ∅ :=
    ⟨Set.eq_empty_of_forall_notMem fun _ hF ↦ hw (isForestCode_of_map_degrees_toPlaneForest?_eq hF),
      Set.eq_empty_of_forall_notMem fun _ hx ↦ hw (firstPassageWord_eq_some_iff.1 hx).1⟩
  refine measure_mem_eq_of_forall_eq_some (fun w ↦ ?_) (fun w ↦ ?_) (fun w ↦ ?_) S <;>
    by_cases hw : w.IsForestCode r
  · obtain ⟨f, ⟨rfl, rfl⟩, -⟩ := List.isForestCode_iff_existsUnique.1 hw
    rw [setOf_map_degrees_toPlaneForest?_eq]
    exact measurableSet_singleton _
  · rw [(hempty hw).1]
    exact .empty
  · rw [setOf_firstPassageWord_eq_some hw]
    exact (PiNat.isOpen_wordCylinder w).measurableSet
  · rw [(hempty hw).2]
    exact .empty
  · obtain ⟨f, ⟨rfl, rfl⟩, -⟩ := List.isForestCode_iff_existsUnique.1 hw
    rw [setOf_map_degrees_toPlaneForest?_eq, bgwForestLaw_singleton,
      setOf_firstPassageWord_eq_some hw, infinitePi_wordCylinder]
  · rw [(hempty hw).1, (hempty hw).2, measure_empty, measure_empty]

/-- The depth-first word of `r` independent BGW trees is `w` with the probability that `w` is the
first-passage word at `-r` of an independent sequence of law `ν`. -/
theorem bgwForestLaw_degrees_eq (r : ℕ) (w : List ℕ) :
    bgwForestLaw ν r {F | (toPlaneForest? (List.ofFn F)).map PlaneForest.degrees = some w} =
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
  have hsum : ∑ i, (F i).vertexCount = ((List.ofFn F).map vertexCount).sum := by
    simp [List.map_ofFn, List.sum_ofFn]
  simp only [Set.mem_ofPred_eq, hsum, sum_map_vertexCount_eq_natCast_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f.degrees, by rw [hf, Option.map_some], f.length_degrees⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 hw
    exact ⟨f, hf, f.length_degrees.symm⟩

/-- The number of vertices of the BGW tree has the law of the first time at which the walk with
steps `x i - 1` equals `-1`. -/
theorem bgwLaw_vertexCount_eq_hittingAfter (n : ℕ) :
    bgwLaw ν {T | T.vertexCount = n} =
      infinitePi (fun _ : ℕ ↦ ν) {x | Function.hittingAfter (forestWalk x) {-1} 0 = n} := by
  rw [← bgwForestLaw_one_preimage]
  simpa using bgwForestLaw_sum_vertexCount_eq_hittingAfter ν 1 n

/-- **Kemperman's formula for forests.** For `r ≤ n`, `n` times the probability that `r` independent
BGW trees have `n` vertices in total is `r` times the probability that `n` independent offspring
numbers add up to `n - r`. -/
theorem natCast_mul_bgwForestLaw_sum_vertexCount {r n : ℕ} (hrn : r ≤ n) :
    (n : ℝ≥0∞) * bgwForestLaw ν r {F | ∑ i, (F i).vertexCount = n} =
      r * ν.convolutionPower n {n - r} := by
  have hlaw (i : ℕ) : HasLaw (fun x : ℕ → ℕ ↦ x i) ν (infinitePi fun _ ↦ ν) :=
    ⟨(measurable_pi_apply i).aemeasurable, infinitePi_map_eval _ i⟩
  have hind : iIndepFun (fun i (x : ℕ → ℕ) ↦ x i) (infinitePi fun _ ↦ ν) :=
    iIndepFun_infinitePi (P := fun _ ↦ ν) (X := fun _ ↦ id) fun _ ↦ measurable_id
  have hstep : Measurable fun k : ℕ ↦ (k : ℤ) - 1 := measurable_of_countable _
  have hhit := Probability.natCast_mul_measure_firstHit_eq (Y := fun i (x : ℕ → ℕ) ↦ (x i : ℤ) - 1)
    (hind.comp _ fun _ ↦ hstep)
    (fun i ↦ ((hlaw i).identDistrib (hlaw 0)).comp hstep) (fun i ↦ ae_of_all _ fun x ↦ by omega) r n
  have hsum := (hind.hasLaw_finset_sum_convolutionPower hlaw (Finset.range n))
  rw [Finset.card_range] at hsum
  rw [bgwForestLaw_sum_vertexCount_eq_hittingAfter]
  convert hhit using 3
  · ext x
    simp only [hittingAfter_forestWalk_eq_natCast_iff_forestWalk, forestWalk_eq_sum,
      Set.mem_ofPred_eq]
    exact and_congr (forall₂_congr fun j _ ↦ by omega) (by omega)
  · rw [← hsum.map_eq, map_apply_of_aemeasurable hsum.aemeasurable (measurableSet_singleton _)]
    congr 1
    ext x
    simp only [Set.mem_preimage, Finset.sum_apply, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Nat.cast_sum]
    omega

end MeasureTheory.Measure
