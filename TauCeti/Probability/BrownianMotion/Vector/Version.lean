/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct
import TauCeti.Probability.Process.Version

/-!
# Everywhere-continuous measurable versions of vector Brownian motion

A vector Brownian motion (`TauCeti.Probability.IsBrownian`) has continuous paths only almost surely,
and its values at fixed times are only almost everywhere measurable.
`TauCeti.Probability.IsBrownian.exists_stronglyMeasurable_continuous_indist` gives an
indistinguishable Brownian motion that is strongly measurable at every time, continuous on every
outcome, and zero at time `0` on every outcome. Such a version is jointly measurable in time and
outcome (`measurable_uncurry_of_continuous_of_measurable`). The real case is
`ProbabilityTheory.IsBrownianReal.exists_stronglyMeasurable_continuous_indist`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {W : ℝ≥0 → Ω → E}

/-- Every vector Brownian motion has an indistinguishable Brownian version whose fixed-time
evaluations are strongly measurable everywhere, whose sample paths are continuous everywhere, and
which vanishes at time `0` on every outcome. -/
theorem IsBrownian.exists_stronglyMeasurable_continuous_indist (hW : IsBrownian W P) :
    ∃ Y : ℝ≥0 → Ω → E, (∀ t, StronglyMeasurable (Y t)) ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ ω, Y 0 ω = 0) ∧ IsBrownian Y P ∧ Y ≡ᵐ[P] W := by
  obtain ⟨Y, hYm, hYc, hY0, hYW⟩ := exists_stronglyMeasurable_continuous_eval_eq_indist
    (fun t ↦ (hW.aemeasurable t).aestronglyMeasurable) hW.ae_continuous 0 0 hW.eval_zero_ae_eq_zero
  exact ⟨Y, hYm, hYc, hY0, hW.congr_indist hYW.symm, hYW⟩

end TauCeti.Probability
