/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.GaltonWatson.KestenTree.Basic
public import TauCeti.Probability.GaltonWatson.Survival.LocalLimit
import TauCeti.Probability.GaltonWatson.GenerationSize
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: the BGW tree conditioned to survive

Worked cases of Kesten's theorem, `MeasureTheory.Measure.tendsto_integral_cond_survival`.

* Critical binary branching, `ν = ½ δ₀ + ½ δ₂` (`GaltonWatsonConditionedTree.binary`): given that
  generation `n` is not empty, the root has two children with probability tending to `1`, which is
  the probability for Kesten's tree.
* The supercritical law `ν = ½ δ₁ + ½ δ₂` (`KestenTree.oneOrTwo`), of mean `3/2`: no vertex is
  childless, so the tree reaches every generation and conditioning on it changes nothing. The root
  of the conditioned tree has one child with probability `1/2` for every `n`, while the root of
  Kesten's tree has one child with probability `1/3`, so the conditioned trees do not converge in
  distribution to Kesten's tree. The hypothesis `m ≤ 1` of Kesten's theorem cannot be dropped.

## References

* R. Abraham, J.-F. Delmas, *An introduction to Galton–Watson trees and their local limits*,
  arXiv:1506.05571, §3.1, Theorem 3.1.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory TauCeti TauCeti.PlaneTree
  TauCeti.LocallyFiniteTree
open scoped BoundedContinuousFunction ENNReal Topology

namespace TauCeti.Examples.GaltonWatsonSurvivalLocalLimit

open GaltonWatsonConditionedTree (binary offspringMean_binary)
open KestenTree

-- With offspring law `½ δ₀ + ½ δ₂`, given that generation `n` is not empty, the truncation at
-- height `1` is the cherry `node [leaf, leaf]` with probability tending to `1`.
example :
    Tendsto (fun n : ℕ ↦ (bgwLaw binary)[{T : LocallyFiniteTree |
        T.truncate 1 = node () [node () [], node () []]} |
        {T : LocallyFiniteTree | T.generationSize n ≠ 0}]) atTop (𝓝 1) := by
  rw [← kestenLaw_binary_truncate_one]
  exact tendsto_cond_generationSize_ne_zero_bgwLaw_truncate offspringMean_binary.le 1 _

/-- For the supercritical law `½ δ₁ + ½ δ₂`, given that generation `n` is not empty, the root of the
BGW tree still has one child with probability `1/2`. -/
theorem map_rootDegree_cond_bgwLaw_oneOrTwo_singleton_one (n : ℕ) :
    ((bgwLaw oneOrTwo)[|{T : LocallyFiniteTree | T.generationSize n ≠ 0}]).map rootDegree {1} =
      2⁻¹ := by
  rw [cond_generationSize_ne_zero_bgwLaw_eq_self (by simp), map_rootDegree_bgwLaw]
  simp

-- The root of Kesten's tree for this law has one child with probability `1/3`, so the conditioned
-- trees do not converge in distribution to Kesten's tree.
example :
    ¬∀ g : LocallyFiniteTree →ᵇ ℝ,
      Tendsto (fun n : ℕ ↦
        ∫ T, g T ∂((bgwLaw oneOrTwo)[|{T : LocallyFiniteTree | T.generationSize n ≠ 0}])) atTop
        (𝓝 (∫ T, g T ∂(kestenLaw oneOrTwo))) := by
  have := isProbabilityMeasure_kestenLaw_iff (ν := oneOrTwo) |>.2
    (by simp [offspringMean_oneOrTwo])
  have (n : ℕ) : IsProbabilityMeasure
      ((bgwLaw oneOrTwo)[|{T : LocallyFiniteTree | T.generationSize n ≠ 0}]) :=
    cond_isProbabilityMeasure (by
      simp [bgwLaw_setOf_generationSize_ne_zero_eq_zero_iff, offspringMean_oneOrTwo])
  -- The root has one child exactly when the truncation at height `1` is `node [leaf]`.
  have hset : {T : LocallyFiniteTree | T.truncate 1 = node () [leaf ()]} = rootDegree ⁻¹' {1} := by
    ext T
    simp [truncate_succ_eq_node_iff (h := 0)]
  rw [tendsto_integral_iff_truncate]
  intro h
  have h1 := h 1 (node () [leaf ()])
  simp only [hset, ← map_apply measurable_rootDegree (measurableSet_singleton 1),
    map_rootDegree_cond_bgwLaw_oneOrTwo_singleton_one,
    map_rootDegree_kestenLaw_oneOrTwo_singleton_one] at h1
  simpa using tendsto_nhds_unique tendsto_const_nhds h1

end TauCeti.Examples.GaltonWatsonSurvivalLocalLimit
