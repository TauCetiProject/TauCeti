/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Statistics.EValue.Duality
public import TauCeti.Topology.UnitInterval.Quarter
import TauCeti.Examples.InformationTheory.KullbackLeibler.Integral
import TauCeti.Examples.Statistics.EffectiveNull

/-!
# A check of the duality between expected logarithms and Kullback–Leibler divergences

For the null `{Ber (1/4), Ber (3/4)}` and the alternative `Ber (1/2)`, the maximal expected
logarithm is `0`, while the divergences to the two laws of the null are positive. So there is a
duality gap if the effective null is replaced with the null.

The duality for a conditional law, which fails for Mathlib's `klDiv`, is
`MeasureTheory.Measure.isLeast_klIntegral_cond` and
`MeasureTheory.Measure.klDiv_cond_restrict_lt_maxEVarUtility`.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Set unitInterval

namespace TauCeti.Examples.ExpectedLogDuality

open EffectiveNull

/-- For the null `{Ber (1/4), Ber (3/4)}` and the alternative `Ber (1/2)`, the maximal expected
logarithm is `0`, since the alternative is in the effective null. -/
theorem maxEVarUtility_log_quarter_symm_quarter :
    Ber(true, false, half).maxEVarUtility
      {Ber(true, false, quarter), Ber(true, false, σ quarter)} .log = 0 :=
  ((Measure.maxEVarUtility_log_le_klIntegral
    bernoulliMeasure_half_mem_effectiveSet).trans_eq (Measure.klIntegral_self _))
    |>.antisymm (Measure.maxEVarUtility_log_nonneg _ (by simp))

/-- The maximal expected logarithm for the null `{Ber (1/4), Ber (3/4)}` and the alternative
`Ber (1/2)` is strictly smaller than the divergence from the alternative to each law of the null. -/
theorem maxEVarUtility_log_lt_klDiv (p : I) (hp : p = quarter ∨ p = σ quarter) :
    Ber(true, false, half).maxEVarUtility
        {Ber(true, false, quarter), Ber(true, false, σ quarter)} .log <
      klDiv Ber(true, false, half) Ber(true, false, p) := by
  rw [maxEVarUtility_log_quarter_symm_quarter, ← Measure.klIntegral_eq_klDiv (by simp)]
  exact KullbackLeiblerIntegralExamples.klIntegral_bernoulliMeasure_half_pos p hp

end TauCeti.Examples.ExpectedLogDuality
