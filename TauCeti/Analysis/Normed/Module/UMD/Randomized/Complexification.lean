/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Bochner
public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Constants
public import TauCeti.Probability.Distributions.Gaussian.Complexification.Embedding

/-!
# Real-sign randomized constants of Gaussian complexifications

At the matching finite exponent, each one-sided randomized martingale bound is unchanged by
Gaussian complexification. Randomization uses real signs on both spaces. The Gaussian
embedding into a Bochner space gives one direction, and the real isometric inclusion gives
the other. In particular these results transfer Hilbert-transform bounds to real Banach
spaces without losing a constant in complexification.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§2.1 and 5.1.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.UMD

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)] {upper : Bool} {C : ℝ≥0∞}

/-- Either real-sign randomized bound passes to the Gaussian complexification at the same
exponent, with exactly the same constant. -/
theorem RandomBound.gaussianComplexification (h : RandomBound X upper p C) :
    RandomBound (GaussianComplexification p X) upper p C :=
  (h.lp (ν := (ProbabilityTheory.gaussianReal 0 1).prod
    (ProbabilityTheory.gaussianReal 0 1)) (Fact.out : p ≠ ∞)).finitelyRepresentable
      GaussianComplexification.toGaussianLpₗᵢ.finitelyRepresentable

/-- The admissible real-sign randomized constants of the Gaussian complexification and the
original real Banach space coincide, separately for both one-sided bounds. -/
theorem randomBound_gaussianComplexification_iff :
    RandomBound (GaussianComplexification p X) upper p C ↔ RandomBound X upper p C :=
  ⟨fun h ↦ h.finitelyRepresentable GaussianComplexification.ofRealLI.finitelyRepresentable,
    RandomBound.gaussianComplexification⟩

/-- Gaussian complexification preserves each optimal real-sign randomized constant at the
matching finite exponent, including when that constant is infinite. -/
@[simp]
theorem betaRandom_gaussianComplexification :
    betaRandom (GaussianComplexification p X) upper p = betaRandom X upper p := by
  apply le_antisymm
  · exact le_betaRandom_iff.mpr fun _ h ↦ h.gaussianComplexification.betaRandom_le
  · exact le_betaRandom_iff.mpr fun _ h ↦
      (randomBound_gaussianComplexification_iff.mp h).betaRandom_le

end TauCeti.UMD
