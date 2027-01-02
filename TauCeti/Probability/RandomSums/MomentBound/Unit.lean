/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.RandomSums.MomentBound.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Probability.RandomSums.CoefficientLaw.Unit
import TauCeti.Probability.RandomSums.MomentBound.Complex
import TauCeti.Probability.RandomSums.MomentBound.Rademacher

/-!
# Hypercontractive multipliers for unit laws

For real signs and uniform phases the same square-root estimate controls the growth of
moments. In particular, taking the lower exponent to be two gives the even-moment bounds
used to prove exponential square integrability of convergent unit series.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorems 6.2.4 and 6.6.5.
-/

public section

open TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-- For a unit probability law over an `RCLike` field, the multiplier
`√((q - 1) / (p - 1))` compares the moments of orders `1 < p ≤ q` in every seminormed
space. Over `ℂ` the stronger multiplier `√(q / p)` is available. -/
theorem IsUnitLaw.momentBound_sqrt {𝕜 E : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {ν : Measure 𝕜} [IsProbabilityMeasure ν] (hν : IsUnitLaw ν) {p q : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) :
    MomentBound ν E (.ofReal q) (.ofReal p) (√((q - 1) / (p - 1))).toNNReal := by
  rcases IsUnitLaw.exists_lawNorm_eq_rademacherMeasure_or_phaseLaw.{0} hν E with
    ⟨_, hE⟩ | ⟨_, hE⟩
  · simpa only [momentBound_iff_forall_lawNorm_le, hE] using
      momentBound_rademacherMeasure_sqrt (E := E) hp hpq
  · have hp₀ := zero_lt_one.trans hp
    have h := momentBound_sqrt_div_of_isUnitLaw_or_isStandardGaussianLaw (E := E)
      (.inl isUnitLaw_phaseLaw) hp₀ hpq
    refine MomentBound.mono (K := (√(q / p)).toNNReal) ?_ ?_
    · simpa only [momentBound_iff_forall_lawNorm_le, hE] using h
    exact Real.toNNReal_le_toNNReal (Real.sqrt_le_sqrt
      ((div_le_div_iff₀ hp₀ (sub_pos.mpr hp)).2 (by linarith)))

end MeasureTheory.Measure
