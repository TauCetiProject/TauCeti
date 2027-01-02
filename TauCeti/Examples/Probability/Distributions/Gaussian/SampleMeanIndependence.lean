/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.Distributions.Gaussian.SampleMeanIndependence
import TauCeti.Probability.Distributions.Rademacher.Gaussian

/-!
# A check for the characterization by the sample mean and the sum of squared deviations

If the sample mean of at least two independent, identically distributed observations is independent
of their sum of squared deviations, then the observations are normal. Two observations are needed:
for a single one the sum of squared deviations is zero, which is independent of everything.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.Examples.SampleMeanIndependence

/-- The sample mean and the sum of squared deviations of a single observation are independent,
whatever its law. For a fair random sign, the observation is not normal. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin 1 → Ω → ℝ}
    (hX : HasLaw (X 0) rademacherMeasure P) :
    (fun ω ↦ finiteMean ℝ (X · ω)) ⟂ᵢ[P] (fun ω ↦ ∑ i, (X i ω - finiteMean ℝ (X · ω)) ^ 2) ∧
      ¬ HasGaussianLaw (X 0) P := by
  have := hX.isProbabilityMeasure
  refine ⟨?_, fun h ↦ not_isGaussian_rademacherMeasure (hX.map_eq ▸ h.isGaussian_map)⟩
  simpa [finiteMean_eq_inv_smul_sum] using indepFun_const_right (X 0) (0 : ℝ)

end TauCeti.Examples.SampleMeanIndependence
