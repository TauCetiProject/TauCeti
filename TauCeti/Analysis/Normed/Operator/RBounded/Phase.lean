/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw

/-!
# Phase tests for operator families

The optimal family bound for independent uniform complex phases agrees with the finite-test
predicate `TauCeti.RadBound`. Thus estimates stated using `RadBound`, including its sum,
composition and pointwise hull rules, also control `TauCeti.RBounded.familyBound` with the
same constant.

The identification uses the product Haar model of `MeasureTheory.Measure.lawNorm_phaseLaw`.
Neither space needs to be complete. The equivalence holds at every real exponent: for
nonpositive exponents both finite-test moments vanish by the convention for `eLpNorm` at zero.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.a, pp. 165–167.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.RBounded

/-- A finite constant bounds the optimal phase-law family bound exactly when it is a
`TauCeti.RadBound` for the family. -/
theorem familyBound_phaseLaw_le_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {S : Set (X →L[ℂ] Y)} {p : ℝ} {C : ℝ≥0} :
    familyBound Probability.phaseLaw (.ofReal p) (.ofReal p) S ≤ C ↔ RadBound p S C := by
  rw [familyBound_le_iff ENNReal.coe_ne_top (fun k x ↦
    (isUnitLaw_phaseLaw.memLp_id (.ofReal p)).lawNorm_ne_top x), radBound_iff]
  simp_rw [lawNorm_phaseLaw, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg (steinhausMoment_nonneg _))]
  exact ⟨fun h k T x hT ↦ h k T hT x, fun h k T hT x ↦ h k T x hT⟩

end TauCeti.RBounded
