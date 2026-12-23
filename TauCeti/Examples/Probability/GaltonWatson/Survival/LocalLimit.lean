/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.GaltonWatson.ConditionedTree
public import TauCeti.Probability.GaltonWatson.Survival.LocalLimit
import TauCeti.Combinatorics.Tree.Plane.WeakConvergence
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/-!
# Examples: Kesten's theorem

Two cases of the limit of the Bienaymé–Galton–Watson (BGW) tree conditioned to survive.

* The critical law `½ δ₀ + ½ δ₂`, which is `GaltonWatsonConditionedTree.binary`: given survival up
  to generation `n`, the root has two children with probability tending to `1`, which is the
  probability `2 · ½` that the root of Kesten's tree has two children.
* The supercritical law `½ δ₁ + ½ δ₂`, of mean `3/2`: the tree always survives, so conditioning has
  no effect and the root has one child with probability `½`. For Kesten's tree this probability is
  `1/3`, so the conditioned trees do not converge to it. Kesten's theorem needs a mean at most `1`.

## References

* R. Abraham, J.-F. Delmas, *An introduction to Bienaymé–Galton–Watson trees and their local
  limits*, arXiv:1506.05571v3, Theorem 3.1, p. 15.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory TauCeti.LocallyFiniteTree TauCeti.PlaneTree
open scoped BoundedContinuousFunction ENNReal Topology

namespace TauCeti.Examples.GaltonWatsonLocalLimit

open GaltonWatsonConditionedTree (binary)

/-- With offspring law `½ δ₀ + ½ δ₂`, given survival up to generation `n`, the root has two children
with probability tending to `1`. -/
example :
    Tendsto (fun n ↦ (bgwLaw binary)[{T : LocallyFiniteTree | T.rootDegree = 2} |
      {T : LocallyFiniteTree | T.generationSize n ≠ 0}]) atTop (𝓝 1) := by
  have hm : offspringMean binary = 1 := by simp [ENNReal.inv_mul_cancel]
  have hlim := tendsto_cond_generationSize_ne_zero_bgwLaw_truncate hm.le 1
    (node () [node () [], node () []])
  have hK : kestenLaw binary
      {T : LocallyFiniteTree | T.truncate 1 = node () [node () [], node () []]} = 1 := by
    rw [kestenLaw_truncate (by simp [hm]) (by simp [hm]), bgwLaw_truncate _ (by simp), hm]
    norm_num [ENNReal.mul_inv_cancel]
  rw [hK] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
    (fun n ↦ measure_mono fun T hT ↦ ?_) fun n ↦ prob_le_one
  simpa [rootDegree_eq] using (truncate_eq_iff.1 hT).2 [] (by simp)

/-! ### A supercritical law -/

/-- The offspring law `½ δ₁ + ½ δ₂`, of mean `3/2`. -/
noncomputable abbrev oneOrTwo : Measure ℕ := (2 : ℝ≥0∞)⁻¹ • dirac 1 + (2 : ℝ≥0∞)⁻¹ • dirac 2

instance : IsProbabilityMeasure oneOrTwo :=
  TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul ENNReal.inv_two_add_inv_two _ _

/-- The mean of `½ δ₁ + ½ δ₂` is `3/2`. -/
theorem offspringMean_oneOrTwo : offspringMean oneOrTwo = 3 / 2 := by
  simp only [offspringMean_add, offspringMean_smul, offspringMean_dirac, smul_eq_mul, ← mul_add,
    ENNReal.div_eq_inv_mul]
  norm_num

/-- With offspring law `½ δ₁ + ½ δ₂`, the root of the BGW tree has one child with probability
`½`. -/
theorem bgwLaw_oneOrTwo_truncate_one :
    bgwLaw oneOrTwo {T : LocallyFiniteTree | T.truncate 1 = node () [node () []]} = 2⁻¹ := by
  rw [bgwLaw_truncate _ (by simp)]
  simp

/-- With offspring law `½ δ₁ + ½ δ₂`, the root of Kesten's tree has one child with probability
`1 · ½ / (3/2) = 1/3`. -/
theorem kestenLaw_oneOrTwo_truncate_one :
    kestenLaw oneOrTwo {T : LocallyFiniteTree | T.truncate 1 = node () [node () []]} = 3⁻¹ := by
  rw [kestenLaw_truncate (by simp) (by simp), bgwLaw_oneOrTwo_truncate_one, offspringMean_oneOrTwo]
  simp [ENNReal.div_eq_inv_mul, ENNReal.mul_inv, mul_right_comm, ENNReal.mul_inv_cancel]

/-- With offspring law `½ δ₁ + ½ δ₂`, the BGW tree conditioned to survive up to generation `n` does
not converge in distribution to Kesten's tree. -/
example :
    ¬∀ g : LocallyFiniteTree →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ T, g T
        ∂(bgwLaw oneOrTwo)[|{T : LocallyFiniteTree | T.generationSize n ≠ 0}])
        atTop (𝓝 (∫ T, g T ∂kestenLaw oneOrTwo)) := by
  have := isProbabilityMeasure_kestenLaw_iff (ν := oneOrTwo) |>.2 (by simp)
  simp only [cond_generationSize_ne_zero_bgwLaw_eq_self (ν := oneOrTwo) (by simp)]
  intro h
  have h1 := (tendsto_integral_iff_truncate (l := atTop (α := ℕ)) (fun _ ↦ bgwLaw oneOrTwo)
    (kestenLaw oneOrTwo)).1 h 1 (node () [node () []])
  rw [bgwLaw_oneOrTwo_truncate_one, kestenLaw_oneOrTwo_truncate_one] at h1
  simpa using tendsto_nhds_unique tendsto_const_nhds h1

end TauCeti.Examples.GaltonWatsonLocalLimit
