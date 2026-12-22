/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.SubtreeIndependence

/-!
# Examples: independence of the subtrees of the Bienaymé–Galton–Watson tree

Worked cases of the branching property for the offspring law `½ δ₀ + ½ δ₂`.

* Joining two copies of *one* Bienaymé–Galton–Watson (BGW) tree at a root gives a random tree whose
  root still has the right number of children, but which is not the BGW tree: the two subtrees are
  equal instead of independent, and the truncation `node [node [leaf, leaf], leaf]` at height `2`
  has probability `0` instead of `⅛`.
* A truncation of probability zero has to be excluded from the conditional form of the branching
  property: the conditioned law is then the zero measure.
* The probabilities that the root has two children and that generation `2` is empty, respectively
  not empty, are `⅛` and `⅜`.

## References

* R. Abraham, J.-F. Delmas, *An introduction to Galton–Watson trees and their local limits*,
  arXiv:1506.05571, §2.2.
-/

public section

open MeasureTheory Measure ProbabilityTheory TauCeti.PlaneTree TauCeti.LocallyFiniteTree
open scoped ENNReal

namespace TauCeti.Examples.GaltonWatsonSubtreeIndependence

/-- The offspring law `½ δ₀ + ½ δ₂`. -/
noncomputable def offspringLaw : Measure ℕ := (2 : ℝ≥0∞)⁻¹ • dirac 0 + (2 : ℝ≥0∞)⁻¹ • dirac 2

instance : IsProbabilityMeasure offspringLaw := by
  constructor
  simp [offspringLaw, ENNReal.inv_two_add_inv_two]

/-! ### Two copies of one tree -/

/-- The tree whose root has two children, both carrying the tree `T`. -/
def twin (T : LocallyFiniteTree) : LocallyFiniteTree :=
  prune fun u ↦ if u = [] then 2 else T.val u.tail

theorem measurable_twin : Measurable twin := by
  refine measurable_prune.comp (measurable_pi_iff.2 fun u ↦ ?_)
  by_cases hu : u = []
  · simp [hu]
  · simpa [hu, Function.comp_def] using (measurable_pi_apply u.tail).comp measurable_subtypeVal

/-- The law of the tree that is, with probability `½` each, a single vertex or a root carrying two
copies of one and the same BGW tree. -/
noncomputable def twinLaw : Measure LocallyFiniteTree :=
  (2 : ℝ≥0∞)⁻¹ • dirac (leaf ()).toLocallyFinite +
    (2 : ℝ≥0∞)⁻¹ • (bgwLaw offspringLaw).map twin

/-- Under `twinLaw`, the number of children of the root has the offspring law. -/
theorem map_rootDegree_twinLaw : twinLaw.map rootDegree = offspringLaw := by
  have h : rootDegree ∘ twin = fun _ ↦ 2 := by
    funext T
    simp [twin]
  rw [twinLaw, Measure.map_add _ _ measurable_rootDegree, Measure.map_smul _ (by fun_prop),
    Measure.map_smul _ (by fun_prop), map_dirac' measurable_rootDegree,
    map_map measurable_rootDegree measurable_twin, h, Measure.map_const,
    measure_univ, one_smul]
  simp [offspringLaw, leaf_def]

/-- The BGW tree has the truncation `node [node [leaf, leaf], leaf]` at height `2` with
probability `⅛`. -/
theorem bgwLaw_truncate_two :
    bgwLaw offspringLaw {T | T.truncate 2 =
      node () [node () [node () [], node () []], node () []]} = 2⁻¹ * 2⁻¹ * 2⁻¹ := by
  rw [bgwLaw_truncate _ (by simp)]
  simp [offspringLaw, mul_assoc]

/-- Under `twinLaw`, the truncation at height `2` is never `node [node [leaf, leaf], leaf]`: the
two subtrees are equal. -/
theorem twinLaw_truncate_two :
    twinLaw {T | T.truncate 2 =
      node () [node () [node () [], node () []], node () []]} = 0 := by
  have hm := (isClopen_setOf_truncate_eq 2
    (node () [node () [node () [], node () []], node () []])).isClosed.measurableSet
  have hleaf : (leaf ()).toLocallyFinite.truncate 2 ≠
      node () [node () [node () [], node () []], node () []] := by
    rw [truncate_toLocallyFinite (by simp)]
    simp [leaf_def]
  have htwin : twin ⁻¹' {T | T.truncate 2 =
      node () [node () [node () [], node () []], node () []]} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun T hT ↦ ?_
    have hT := (truncate_eq_iff.1 hT).2
    have h₁ := hT [1] (by simp)
    have h₂ := hT [2] (by simp)
    simp [twin] at h₁ h₂
    omega
  rw [twinLaw, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    map_apply measurable_twin hm, htwin, dirac_apply' _ hm]
  simp [hleaf]

/-- The right number of children at the root does not suffice: without independence of the
subtrees, the tree is not the BGW tree. -/
example : twinLaw ≠ bgwLaw offspringLaw := fun h ↦ by
  have h' := bgwLaw_truncate_two
  rw [← h, twinLaw_truncate_two] at h'
  simp at h'

/-! ### A truncation of probability zero -/

/-- The root of the BGW tree never has exactly one child, so conditioning on this event gives the
zero measure, and not a law under which the subtree at the child is a BGW tree. -/
example : (bgwLaw offspringLaw)[|{T | T.truncate 1 = node () [node () []]}] = 0 := by
  refine cond_eq_zero_of_meas_eq_zero ?_
  rw [bgwLaw_truncate _ (by simp)]
  simp [offspringLaw]

/-! ### Two children at the root, and generation `2` -/

/-- The BGW tree has the truncation `node [leaf, leaf]` at height `1` with probability `½`. -/
theorem bgwLaw_truncate_one :
    bgwLaw offspringLaw {T | T.truncate 1 = node () [node () [], node () []]} = 2⁻¹ := by
  rw [bgwLaw_truncate _ (by simp)]
  simp [offspringLaw]

/-- Generation `1` is empty with probability `½`. -/
theorem bgwLaw_generationSize_one :
    bgwLaw offspringLaw {T | T.generationSize 1 = 0} = 2⁻¹ := by
  have h : {T : LocallyFiniteTree | T.generationSize 1 = 0} = rootDegree ⁻¹' {0} := by
    ext T
    simp [generationSize_succ 0]
  rw [h, ← map_apply measurable_rootDegree (measurableSet_singleton 0), map_rootDegree_bgwLaw]
  simp [offspringLaw]

/-- The root has two children and both are leaves with probability `½ · (½)² = ⅛`. -/
example :
    bgwLaw offspringLaw {T | T.truncate 1 = node () [node () [], node () []] ∧
      T.generationSize (1 + 1) = 0} = 2⁻¹ * 2⁻¹ ^ 2 := by
  rw [bgwLaw_setOf_truncate_eq_and_generationSize_add_eq_zero, bgwLaw_truncate_one,
    bgwLaw_generationSize_one]
  simp

/-- The root has two children, at least one of which is not a leaf, with probability
`½ · (1 - (½)²) = ⅜`. -/
example :
    bgwLaw offspringLaw {T | T.truncate 1 = node () [node () [], node () []] ∧
      T.generationSize (1 + 1) ≠ 0} = 2⁻¹ * (1 - 2⁻¹ ^ 2) := by
  have h : bgwLaw offspringLaw {T | T.generationSize 1 ≠ 0} = 2⁻¹ := by
    have hm : MeasurableSet {T : LocallyFiniteTree | T.generationSize 1 = 0} := by
      simpa [generationSize_succ 0, Set.preimage] using
        measurable_rootDegree (measurableSet_singleton 0)
    have hc := prob_compl_eq_one_sub (μ := bgwLaw offspringLaw) hm
    rwa [bgwLaw_generationSize_one, ENNReal.one_sub_inv_two] at hc
  rw [bgwLaw_setOf_truncate_eq_and_generationSize_add_ne_zero, bgwLaw_truncate_one, h,
    ENNReal.one_sub_inv_two]
  simp

end TauCeti.Examples.GaltonWatsonSubtreeIndependence
