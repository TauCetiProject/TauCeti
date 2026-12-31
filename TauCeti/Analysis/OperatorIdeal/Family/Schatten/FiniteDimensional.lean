/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Schatten gauges in finite dimension

Between finite-dimensional inner product spaces the approximation numbers of an operator are its
singular values, so the extended Schatten gauge `TauCeti.schattenGauge` of the scale of operator
ideals is the Schatten seminorm `TauCeti.UnitarilyInvariantSeminorm.schatten` of the singular
values (`TauCeti.schattenGauge_eq_ofReal_schatten`), for every exponent `1 ≤ p ≤ ∞`. The same holds
for the norm of the Schatten class (`TauCeti.SchattenClass.norm_eq_schatten`).

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 2.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {𝕜 E F : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **The extended Schatten gauge in finite dimension** is the Schatten seminorm, the `ℓᵖ` norm of
the singular values. -/
theorem schattenGauge_eq_ofReal_schatten [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (X : E →L[𝕜] F) :
    schattenGauge p X =
      ENNReal.ofReal (UnitarilyInvariantSeminorm.schatten 𝕜 E F p (X : E →ₗ[𝕜] F)) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · have := FiniteDimensional.proper_rclike 𝕜 F
    rw [schattenGauge_top_of_isCompactOperator (isCompactOperator_of_locallyCompactSpace_dom X),
      UnitarilyInvariantSeminorm.schatten_top, UnitarilyInvariantSeminorm.opNorm_apply,
      ← ofReal_norm, ← LinearMap.coe_toContinuousLinearMap_symm, LinearEquiv.apply_symm_apply]
  have hp0 : p.toReal ≠ 0 := (ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp).ne'
  have hzero (n : ℕ) (hn : n ∉ (X : E →ₗ[𝕜] F).singularValues.support) :
      (X.singularValue n : ℝ) ^ p.toReal = 0 := by
    rw [X.singularValue_eq_linearMap_singularValues, Finsupp.notMem_support_iff.1 hn,
      Real.zero_rpow hp0]
  rw [schattenGauge_eq_ofReal_tsum p hp (summable_of_ne_finset_zero hzero),
    UnitarilyInvariantSeminorm.schatten_apply_of_ne_top p hp, tsum_eq_sum hzero, Finsupp.sum]
  simp only [X.singularValue_eq_linearMap_singularValues]

/-- The norm of a Schatten class in finite dimension is the Schatten seminorm. -/
theorem SchattenClass.norm_eq_schatten [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (X : SchattenClass 𝕜 p E F) :
    ‖X‖ = UnitarilyInvariantSeminorm.schatten 𝕜 E F p (X.toContinuousLinearMap : E →ₗ[𝕜] F) := by
  rw [← toReal_eNorm, enorm_eq_schattenGauge, schattenGauge_eq_ofReal_schatten,
    ENNReal.toReal_ofReal (apply_nonneg _ _)]

end TauCeti
