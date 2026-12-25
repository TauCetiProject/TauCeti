/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.ConditionedTree.LocalLimit
import TauCeti.Examples.Probability.GaltonWatson.LocalLimit
import TauCeti.Examples.Probability.GaltonWatson.KestenTree.GenerationSize
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: local limits of size-conditioned trees

Uniform plane trees, represented by geometric offspring of parameter `½`, converge locally to
their geometric Kesten tree. Full binary trees converge along odd sizes. The critical dyadic
offspring law, which has infinite second moment, also satisfies the theorem. Its infinite
second moment is checked in `TauCeti.Examples.Probability.GaltonWatson.KestenTree.GenerationSize`.

The point mass at one is excluded: all its size-conditioned laws are zero, whereas its Kesten
law is the point mass at the infinite ray. The constant test function one detects the failure.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1, Theorem 7.1 (i) and Example 9.1.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory TauCeti
open scoped ENNReal Topology BoundedContinuousFunction

namespace TauCeti.Examples.GaltonWatsonConditionedTree

/-- Full binary trees have odd sizes; their local limit is the binary Kesten tree. -/
example (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun j : ℕ ↦ ∫ t, g t.toLocallyFinite ∂binary.sizeConditionedLaw (2 * j + 1))
      atTop (𝓝 (∫ T, g T ∂kestenLaw binary)) := by
  simpa only [offspringSpan_binary] using
    tendsto_integral_sizeConditionedLaw binary offspringMean_binary (by simp) g

/-- The uniform plane tree converges locally to Kesten's tree with geometric offspring of
parameter `½`. -/
example (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun j : ℕ ↦ ∫ t, g t.toLocallyFinite
        ∂(geometricMeasure unitInterval.half).sizeConditionedLaw (j + 1)) atTop
      (𝓝 (∫ T, g T ∂kestenLaw (geometricMeasure unitInterval.half))) := by
  have h1 : geometricMeasure unitInterval.half {1} ≠ 1 := by
    rw [geometricMeasure_singleton unitInterval.half_ne_zero]
    norm_num
  simpa only [GaltonWatsonLocalLimit.offspringSpan_geometricMeasure_half, one_mul] using
    tendsto_integral_sizeConditionedLaw _
      GaltonWatsonLocalLimit.offspringMean_geometricMeasure_half h1 g

/-- The critical dyadic law has infinite second moment, but its conditioned trees still converge
locally to Kesten's tree. -/
example (g : LocallyFiniteTree →ᵇ ℝ) :
    Tendsto (fun j : ℕ ↦ ∫ t, g t.toLocallyFinite
        ∂KestenTree.dyadicLaw.sizeConditionedLaw (KestenTree.dyadicLaw.offspringSpan * j + 1))
      atTop (𝓝 (∫ T, g T ∂kestenLaw KestenTree.dyadicLaw)) := by
  have h1 : KestenTree.dyadicLaw {1} ≠ 1 := by
    intro h
    have heq := eq_dirac_of_measure_singleton_eq_one h
    have hmass := KestenTree.lintegral_dyadicLaw
      (fun k ↦ if k = 2 then (1 : ℝ≥0∞) else 0)
    rw [heq, lintegral_dirac] at hmass
    simp only [show (1 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 2 by decide,
      ite_false, mul_zero, zero_add] at hmass
    have hterm := le_tsum (fun j : ℕ ↦
      (2⁻¹ : ℝ≥0∞) ^ (2 * j + 1) * if 2 ^ j = 2 then 1 else 0) 1
    rw [← hmass] at hterm
    norm_num at hterm
  exact tendsto_integral_sizeConditionedLaw _ KestenTree.offspringMean_dyadicLaw h1 g

/-- The nondegeneracy hypothesis is necessary: with one child almost surely, the constant test
function one has integral zero under every size-conditioned law and integral one under Kesten's
law. -/
example : ¬Tendsto (fun j : ℕ ↦ ∫ _t : PlaneTree Unit, (1 : ℝ)
      ∂(dirac 1 : Measure ℕ).sizeConditionedLaw (j + 1)) atTop
    (𝓝 (∫ _T : LocallyFiniteTree, (1 : ℝ) ∂kestenLaw (dirac 1))) := by
  have hz (n : ℕ) : (dirac 1 : Measure ℕ).sizeConditionedLaw n = 0 := by
    rw [sizeConditionedLaw_def, PlaneTree.simplyGeneratedLaw_eq_zero_iff]
    exact Or.inl (PlaneTree.partitionFunction_eq_zero_of_apply_zero_eq_zero (by simp) n)
  simp [hz, kestenLaw_dirac one_ne_zero, tendsto_const_nhds_iff]

end TauCeti.Examples.GaltonWatsonConditionedTree
