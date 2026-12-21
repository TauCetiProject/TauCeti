/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.MomentBound.Basic
public import TauCeti.Probability.Distributions.Rademacher.Realization
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane

/-!
# Moment comparison for the real Rademacher law

Kahane's inequality for finite sign averages gives a moment comparison for independent
coefficients with the real Rademacher law. The comparison holds in every real seminormed
space at all positive finite moments, including exponents below one. It supplies explicit
multipliers to results formulated using `TauCeti.MomentBound`.

## References

* J.-P. Kahane, *Some Random Series of Functions*, 2nd ed., Cambridge Univ. Press,
  1985, §2.5.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- Kahane's explicit constant compares positive finite moments of independent real-sign
sums in every real seminormed space. -/
theorem momentBound_rademacherMeasure {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    MomentBound Probability.rademacherMeasure E (.ofReal q) (.ofReal p) (kahaneConst p q) := by
  refine momentBound_iff.2 fun k x ↦ ?_
  rw [eLpNorm_sum_smul_pi_rademacherMeasure_eq hq,
    eLpNorm_sum_smul_pi_rademacherMeasure_eq hp, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (kahaneConst p q).coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (rademacherMoment_le_kahaneConst_mul hp hq x)

end TauCeti
