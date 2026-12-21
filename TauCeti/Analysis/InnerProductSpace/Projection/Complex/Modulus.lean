/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Complex.Basic
public import TauCeti.Analysis.InnerProductSpace.Projection.AngleOperator
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt.Basic

/-!
# Projection calculus for real subspaces of a complex Hilbert space

For the projections `p` and `q` onto `K` and `iK`, the sum `R = p + q` is complex linear
and the difference `D = p - q` is conjugate linear. Since `D² = R (2 - R)`, the real
modulus is `|p - q| = √R √(2 - R)`. We bundle the product as the complex-linear
operator `ClosedSubmodule.projectionSubModulus` so that its commutation with `R`
and the scalar restriction identity can be used together.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, Propositions 2.2(2) and 3.1.
-/

namespace ClosedSubmodule

open scoped ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (K : ClosedSubmodule ℝ H)

/-- The complex-linear modulus of the difference of the real projections onto `K` and `iK`. -/
public noncomputable def projectionSubModulus : H →L[ℂ] H :=
  CFC.sqrt K.projectionSum * CFC.sqrt (2 - K.projectionSum)

/-- The complex-linear modulus is `√R √(2 - R)` for the projection sum `R`. -/
public theorem projectionSubModulus_def :
    K.projectionSubModulus = CFC.sqrt K.projectionSum * CFC.sqrt (2 - K.projectionSum) :=
  (rfl)

/-- The two positive square roots defining the complex modulus commute. -/
public theorem commute_sqrt_projectionSum_sqrt_two_sub :
    Commute (CFC.sqrt K.projectionSum) (CFC.sqrt (2 - K.projectionSum)) := by
  have c : Commute K.projectionSum (2 - K.projectionSum) :=
    (Commute.ofNat_right _ 2).sub_right (Commute.refl _)
  exact (c.cfcSqrt.symm.cfcSqrt).symm

/-- The complex modulus is positive. -/
public theorem projectionSubModulus_nonneg : 0 ≤ K.projectionSubModulus := by
  rw [projectionSubModulus_def]
  exact K.commute_sqrt_projectionSum_sqrt_two_sub.mul_nonneg
    (CFC.sqrt_nonneg _) (CFC.sqrt_nonneg _)

/-- The square of the complex modulus is the polynomial `R (2 - R)` in the sum. -/
public theorem projectionSubModulus_sq :
    K.projectionSubModulus ^ 2 = K.projectionSum * (2 - K.projectionSum) := by
  rw [projectionSubModulus_def, pow_two,
    K.commute_sqrt_projectionSum_sqrt_two_sub.symm.mul_mul_mul_comm,
    CFC.sqrt_mul_sqrt_self _ K.projectionSum_nonneg,
    CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr K.projectionSum_le_two)]

/-- The complex modulus restricts to the sine angle operator of the pair `K`, `iK`. -/
public theorem restrictScalars_projectionSubModulus_eq_sinAngleOperator :
    K.projectionSubModulus.restrictScalars ℝ =
      K.toSubmodule.sinAngleOperator K.mulI.toSubmodule := by
  have hp : 0 ≤ K.projectionSubModulus.restrictScalars ℝ := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive,
      ContinuousLinearMap.isPositive_restrictScalars_iff,
      ← ContinuousLinearMap.nonneg_iff_isPositive]
    exact K.projectionSubModulus_nonneg
  apply (CFC.sq_eq_sq_iff _ _ hp (ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (Submodule.isPositive_sinAngleOperator _ _))).mp
  rw [Submodule.sinAngleOperator_sq]
  ext x
  have h := DFunLike.congr_fun K.projectionSubModulus_sq x
  rw [pow_two, mul_apply_eq_comp, mul_apply_eq_comp, ← projectionSub_projectionSub_apply] at h
  simpa only [pow_two, mul_apply_eq_comp, ContinuousLinearMap.coe_restrictScalars',
    projectionSub_apply, sub_apply] using h

/-- The product of the two positive square roots restricts to the real modulus. -/
public theorem restrictScalars_projectionSubModulus :
    K.projectionSubModulus.restrictScalars ℝ =
      (K.toSubmodule.starProjection - K.mulI.toSubmodule.starProjection).modulus := by
  rw [restrictScalars_projectionSubModulus_eq_sinAngleOperator, Submodule.sinAngleOperator_def]

/-- Applying the complex modulus agrees with applying the real modulus. -/
public theorem projectionSubModulus_apply (x : H) :
    K.projectionSubModulus x =
      (K.toSubmodule.starProjection - K.mulI.toSubmodule.starProjection).modulus x := by
  rw [← restrictScalars_projectionSubModulus, ContinuousLinearMap.coe_restrictScalars']

/-- The complex modulus is invariant under symplectic complementation. -/
@[simp]
public theorem projectionSubModulus_symplComp :
    K.symplComp.projectionSubModulus = K.projectionSubModulus := by
  ext x
  rw [projectionSubModulus_apply, projectionSubModulus_apply,
    starProjection_sub_starProjection_mulI_symplComp]

/-- The projection sum commutes with the modulus of the difference. -/
public theorem commute_projectionSum_projectionSubModulus :
    Commute K.projectionSum K.projectionSubModulus := by
  have c : Commute K.projectionSum (2 - K.projectionSum) :=
    (Commute.ofNat_right _ 2).sub_right (Commute.refl _)
  rw [projectionSubModulus_def]
  exact (Commute.refl _).cfcSqrt.symm.mul_right c.symm.cfcSqrt.symm

end ClosedSubmodule
