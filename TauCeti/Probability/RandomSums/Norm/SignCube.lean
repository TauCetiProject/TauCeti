/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Moment
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.Probability.RandomSums.Norm.Realification

/-!
# Random norms and averages over the sign cube

Let `E` be a normed space over `𝕜 = ℝ` or `ℂ`. The random norm of a finite tuple in `E` with
independent real signs is the Rademacher moment
`K_p(x) = (𝔼_ε ‖∑ i, εᵢ xᵢ‖ ^ p) ^ (1 / p)` (`MeasureTheory.Measure.lawNorm_rademacherMeasure`).

Multiplying the independent coefficients of a unit law, that is a uniform sign for `𝕜 = ℝ` and a
uniform phase for `𝕜 = ℂ`, by independent signs does not change their joint law. Hence a bound for
the Rademacher moments of all rescaled tuples `zᵢ • xᵢ` with `|zᵢ| = 1` bounds the random norm of
`x` with the unit law
(`MeasureTheory.Measure.IsUnitLaw.lawNorm_le_ofReal_of_forall_rademacherMoment_le`). In this way
estimates that are proved for signs, by an argument over the integers, hold for the unit law of
either field.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public section

open MeasureTheory TauCeti TauCeti.Probability
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 E ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ}

/-- **From signs to unit laws.** If the Rademacher moments of all tuples `zᵢ • xᵢ` with `|zᵢ| = 1`
are at most `M`, then so is the random norm of `x` with a unit law. -/
theorem IsUnitLaw.lawNorm_le_ofReal_of_forall_rademacherMoment_le {ν : Measure 𝕜}
    [IsProbabilityMeasure ν] (hν : IsUnitLaw ν) (hp : 0 < p) {M : ℝ} (x : ι → E)
    (h : ∀ z : ι → 𝕜, (∀ i, ‖z i‖ = 1) → rademacherMoment p (fun i ↦ z i • x i) ≤ M) :
    ν.lawNorm (.ofReal p) x ≤ ENNReal.ofReal M := by
  let := NormedSpace.restrictScalars ℝ 𝕜 E
  let := IsScalarTower.restrictScalars ℝ 𝕜 E
  refine hν.lawNorm_le_of_forall_rotation x fun z hz ↦ ?_
  rw [lawNorm_rademacherMeasure hp]
  exact ENNReal.ofReal_le_ofReal (h z hz)

end MeasureTheory.Measure
