/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.HilbertSchmidt
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

/-!
# Square roots of positive trace-class operators

The Hilbert–Schmidt energy of the positive square root of an operator is its extended trace norm.
In particular, the square root of a positive trace-class operator is Hilbert–Schmidt and compact.
For Gaussian measures on Hilbert spaces this applies to the square root of the covariance
operator, which is also the map used to express the Cameron–Martin embedding.

See T. J. Sullivan, *Introduction to Uncertainty Quantification*, Springer, 2015, the remark
following Theorem 2.49.
-/

public section

open scoped ENNReal

namespace ContinuousLinearMap

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- In any Hilbert basis the positive square root has Hilbert–Schmidt energy equal to the extended
trace norm of the original operator. -/
theorem IsPositive.hilbertSchmidtEnergy_sqrt {C : E →L[𝕜] E} (hC : C.IsPositive)
    (b : HilbertBasis ι 𝕜 E) :
    (CFC.sqrt C).hilbertSchmidtEnergy b = C.nuclearENorm := by
  have hadj : adjoint (CFC.sqrt C) = CFC.sqrt C :=
    (CFC.sqrt_nonneg C).isSelfAdjoint.star_eq
  have hsq : adjoint (CFC.sqrt C) ∘L CFC.sqrt C = C := by
    rw [hadj, ← mul_def, CFC.sqrt_mul_sqrt_self C (nonneg_iff_isPositive.mpr hC)]
  rw [← nuclearENorm_adjoint_comp_self, hsq]

/-- The positive square root of a positive trace-class operator has finite Hilbert–Schmidt
energy, equal to the trace norm, and is compact. -/
theorem IsPositive.sqrt_hilbertSchmidt {C : E →L[𝕜] E} (hC : C.IsPositive)
    (htr : Summable C.singularValue) (b : HilbertBasis ι 𝕜 E) :
    (cfc Real.sqrt C).hilbertSchmidtEnergy b = C.nuclearENorm ∧
      (cfc Real.sqrt C).hilbertSchmidtEnergy b ≠ ∞ ∧
      IsCompactOperator (cfc Real.sqrt C : E →L[𝕜] E) := by
  have hsqrt : CFC.sqrt C = cfc Real.sqrt C :=
    (CFC.sqrt_eq_real_sqrt C (nonneg_iff_isPositive.mpr hC)).trans
      (cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn Real.sqrt_zero)
  have henergy : (cfc Real.sqrt C).hilbertSchmidtEnergy b = C.nuclearENorm :=
    hsqrt ▸ hC.hilbertSchmidtEnergy_sqrt b
  have hfinite : (cfc Real.sqrt C).hilbertSchmidtEnergy b ≠ ∞ :=
    henergy ▸ C.nuclearENorm_ne_top_iff_summable.mpr htr
  exact ⟨henergy, hfinite, isCompactOperator_of_hilbertSchmidtEnergy_ne_top hfinite⟩

end ContinuousLinearMap
