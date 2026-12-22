/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import TauCeti.Analysis.Calculus.FDeriv.RelativeCondition
public import TauCeti.Analysis.Normed.Ring.StableSequence
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.CStarAlgebra.Basic

/-!
# The condition number of inversion in a C⋆-ring

The derivative of inversion at a unit `a` of a complete normed algebra is `E ↦ -a⁻¹ E a⁻¹`. In a
C⋆-ring the operator norm of `E ↦ b E b` is `‖b‖ ^ 2`
(`ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_self`). With Rice's formula
`TauCeti.relativeCondition_eq`, the relative condition number of inversion at `a` is
`‖a⁻¹‖ ^ 2 ‖a‖ / ‖a⁻¹‖ = ‖a‖ ‖a⁻¹‖`, the condition number `TauCeti.conditionNumber a`.

## Main results

* `TauCeti.relativeCondition_ringInverse`: the relative condition number of `Ring.inverse` at
  `a` in a C⋆-ring that is a normed algebra with summable geometric series is
  `TauCeti.conditionNumber a`.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, Theorem 3.1,
  p. 56 (Rice's formula).
-/

public section

open ContinuousLinearMap

namespace TauCeti

/-- The relative condition number of inversion at an element `a` of a C⋆-ring that is a normed
algebra with summable geometric series over a densely normed field `𝕜` is the condition number
`‖a‖ ‖a⁻¹‖`. At a non-unit both sides are `0`. -/
theorem relativeCondition_ringInverse (𝕜 : Type*) {R : Type*} [DenselyNormedField 𝕜]
    [NormedRing R] [StarRing R] [CStarRing R] [NormedAlgebra 𝕜 R] [HasSummableGeomSeries R]
    (a : R) : relativeCondition Ring.inverse a = ENNReal.ofReal (conditionNumber a) := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    rw [(relativeCondition_eq (hasFDerivAt_ringInverse (𝕜 := 𝕜) u)).2, norm_neg,
      opNorm_mulLeftRight_apply_apply_self, conditionNumber_def, Ring.inverse_unit]
    congr 1
    rcases (norm_nonneg (↑u⁻¹ : R)).eq_or_lt with h | h
    · rw [← h]
      simp
    · field_simp
  · rw [conditionNumber_of_not_isUnit ha, ENNReal.ofReal_zero]
    exact relativeCondition_eq_zero_of_norm_eq_zero (by rw [Ring.inverse_non_unit a ha, norm_zero])

end TauCeti
