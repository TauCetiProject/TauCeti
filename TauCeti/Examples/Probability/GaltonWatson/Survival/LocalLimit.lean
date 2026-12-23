/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.GaltonWatson.ConditionedTree
public import TauCeti.Probability.GaltonWatson.Survival.LocalLimit
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/-!
# Examples: the BGW tree conditioned to survive

Worked cases of Kesten's theorem, `MeasureTheory.Measure.tendsto_integral_cond_survival`.

* Critical binary branching, `ν = ½ δ₀ + ½ δ₂` (`GaltonWatsonConditionedTree.binary`): given that
  generation `n` is not empty, the root has two children with probability tending to `1`, which is
  the probability for Kesten's tree.
* The supercritical law `ν = ½ δ₁ + ½ δ₂`, of mean `3/2`: no vertex is childless, so the tree
  reaches every generation and conditioning on it changes nothing. The root of the conditioned tree
  has one child with probability `1/2` for every `n`, while the root of Kesten's tree has one child
  with probability `1/3`. So the hypothesis `m ≤ 1` of Kesten's theorem cannot be dropped.

## References

* R. Abraham, J.-F. Delmas, *An introduction to Galton–Watson trees and their local limits*,
  arXiv:1506.05571, §3.1, Theorem 3.1.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory TauCeti TauCeti.PlaneTree
  TauCeti.LocallyFiniteTree
open scoped ENNReal Topology

namespace TauCeti.Examples.GaltonWatsonSurvivalLocalLimit

open GaltonWatsonConditionedTree (binary)

-- With offspring law `½ δ₀ + ½ δ₂`, given that generation `n` is not empty, the truncation at
-- height `1` is the cherry `node [leaf, leaf]` with probability tending to `1`.
example :
    Tendsto (fun n : ℕ ↦ (bgwLaw binary)[{T : LocallyFiniteTree |
        T.truncate 1 = node () [node () [], node () []]} |
        {T : LocallyFiniteTree | T.generationSize n ≠ 0}]) atTop (𝓝 1) := by
  have hm : offspringMean binary = 1 := by simp [ENNReal.inv_mul_cancel]
  convert tendsto_cond_generationSize_ne_zero_bgwLaw_truncate hm.le 1 _ using 2
  rw [kestenLaw_truncate (by simp [hm]) (by simp [hm]), bgwLaw_truncate _ (by simp), hm]
  norm_num [ENNReal.mul_inv_cancel]

/-- The supercritical offspring law `½ δ₁ + ½ δ₂`. -/
noncomputable abbrev supercritical : Measure ℕ := (2 : ℝ≥0∞)⁻¹ • dirac 1 + (2 : ℝ≥0∞)⁻¹ • dirac 2

instance : IsProbabilityMeasure supercritical :=
  TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul ENNReal.inv_two_add_inv_two _ _

-- Given that generation `n` is not empty, the root of the supercritical BGW tree still has one
-- child with probability `1/2`, whereas the root of Kesten's tree has one child with probability
-- `1/3`: the conditioned trees do not converge to Kesten's tree.
example (n : ℕ) :
    ((bgwLaw supercritical)[|{T : LocallyFiniteTree | T.generationSize n ≠ 0}]).map rootDegree
      {1} = 2⁻¹ := by
  rw [cond_generationSize_ne_zero_bgwLaw_eq_self (by simp), map_rootDegree_bgwLaw]
  simp

end TauCeti.Examples.GaltonWatsonSurvivalLocalLimit
