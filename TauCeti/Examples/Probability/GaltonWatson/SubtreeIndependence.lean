/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.GaltonWatson.SubtreeIndependence
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: independence of the subtrees of the Bienaymé–Galton–Watson tree

Worked cases of the branching property for the offspring law `½ δ₀ + ½ δ₂`.

* Take, with probability `½` each, a single vertex or a root carrying two copies of *one*
  Bienaymé–Galton–Watson (BGW) tree. The number of children of the root has the offspring law, but
  this is not the BGW tree: when the root has two children, their subtrees are equal instead of
  independent, and the truncation `node [node [leaf, leaf], leaf]` at height `2` has probability
  `0` instead of `⅛`.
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

/-- The offspring law `½ δ₀ + ½ δ₂`: the Bernoulli law on `{0, 2}` with parameter `½`. -/
noncomputable abbrev offspringLaw : Measure ℕ := bernoulliMeasure 0 2 unitInterval.half

/-- The explicit weights of `offspringLaw`. -/
theorem offspringLaw_eq :
    offspringLaw = (2 : ℝ≥0∞)⁻¹ • dirac 0 + (2 : ℝ≥0∞)⁻¹ • dirac 2 := by
  simp [bernoulliMeasure_def, unitInterval.toNNReal_half, ENNReal.smul_def]

/-! ### Two copies of one tree -/

/-- The tree whose root has two children, both carrying the tree `T`. -/
def twin (T : LocallyFiniteTree) : LocallyFiniteTree :=
  prune fun u ↦ if u = [] then 2 else T.val u.tail

/-- The defining equation of `twin`: the root has degree `2`, and the degrees below each of its two
children are those of `T`. -/
theorem twin_def (T : LocallyFiniteTree) :
    twin T = prune fun u ↦ if u = [] then 2 else T.val u.tail :=
  (rfl)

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

/-- The defining equation of `twinLaw`, as an equal mixture. -/
theorem twinLaw_def :
    twinLaw = (2 : ℝ≥0∞)⁻¹ • dirac (leaf ()).toLocallyFinite +
      (2 : ℝ≥0∞)⁻¹ • (bgwLaw offspringLaw).map twin :=
  (rfl)

/-- Under `twinLaw`, the number of children of the root has the offspring law. -/
theorem map_rootDegree_twinLaw : twinLaw.map rootDegree = offspringLaw := by
  have hleaf : (dirac (leaf ()).toLocallyFinite).map rootDegree = dirac 0 := by
    simp [map_dirac' measurable_rootDegree, leaf_def]
  have htwin : ((bgwLaw offspringLaw).map twin).map rootDegree = dirac 2 := by
    have h : rootDegree ∘ twin = fun _ ↦ 2 := funext fun T ↦ by simp [twin]
    simp [map_map measurable_rootDegree measurable_twin, h]
  simpa [twinLaw, Measure.map_add, Measure.map_smul, measurable_rootDegree,
    measurable_rootDegree.aemeasurable, hleaf, htwin] using offspringLaw_eq.symm

/-- The BGW tree has the truncation `node [node [leaf, leaf], leaf]` at height `2` with
probability `⅛`. -/
theorem bgwLaw_truncate_two :
    bgwLaw offspringLaw {T | T.truncate 2 =
      node () [node () [node () [], node () []], node () []]} = 2⁻¹ * 2⁻¹ * 2⁻¹ := by
  rw [bgwLaw_truncate _ (by simp)]
  simp [offspringLaw_eq, mul_assoc]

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
  have hpre : twin ⁻¹' {T | T.truncate 2 =
      node () [node () [node () [], node () []], node () []]} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun T hT ↦ ?_
    have hT := (truncate_eq_iff.1 hT).2
    have h₁ := hT [1] (by simp)
    have h₂ := hT [2] (by simp)
    simp [twin] at h₁ h₂
    omega
  have htwin : (bgwLaw offspringLaw).map twin {T | T.truncate 2 =
      node () [node () [node () [], node () []], node () []]} = 0 := by
    rw [map_apply measurable_twin hm, hpre, measure_empty]
  simp [twinLaw, dirac_apply' _ hm, hleaf, htwin]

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
  simp [offspringLaw_eq]

/-! ### Two children at the root, and generation `2` -/

/-- The BGW tree has the truncation `node [leaf, leaf]` at height `1` with probability `½`:
only the root, of depth `0`, contributes a factor. -/
theorem bgwLaw_truncate_one :
    bgwLaw offspringLaw {T | T.truncate 1 = node () [node () [], node () []]} = 2⁻¹ := by
  rw [bgwLaw_truncate _ (by simp)]
  simp [offspringLaw_eq]

/-- Generation `1` is empty with probability `½`. -/
theorem bgwLaw_generationSize_one :
    bgwLaw offspringLaw {T | T.generationSize 1 = 0} = 2⁻¹ := by
  have h : {T : LocallyFiniteTree | T.generationSize 1 = 0} = rootDegree ⁻¹' {0} := by
    ext T
    simp
  rw [h, ← map_apply measurable_rootDegree (measurableSet_singleton 0), map_rootDegree_bgwLaw]
  simp [offspringLaw_eq]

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
    have hm : MeasurableSet {T : LocallyFiniteTree | T.generationSize 1 = 0} :=
      measurable_generationSize 1 (measurableSet_singleton 0)
    have hc := prob_compl_eq_one_sub (μ := bgwLaw offspringLaw) hm
    rwa [bgwLaw_generationSize_one, ENNReal.one_sub_inv_two] at hc
  rw [bgwLaw_setOf_truncate_eq_and_generationSize_add_ne_zero, bgwLaw_truncate_one, h,
    ENNReal.one_sub_inv_two]
  simp

end TauCeti.Examples.GaltonWatsonSubtreeIndependence
