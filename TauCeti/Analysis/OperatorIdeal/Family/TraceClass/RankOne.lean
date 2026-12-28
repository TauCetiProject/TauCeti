/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass

/-!
# Rank-one operators with the trace norm

The rank-one construction is continuous in the trace norm in both vectors
jointly. This allows integration of families of rank-one operators in the
trace class even when continuity is given only for the defining vectors.
-/

public section

noncomputable section

open InnerProductSpace

namespace TauCeti

open OperatorIdealFamily

variable (𝕜 : Type*) [RCLike 𝕜] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private def rankOneLinear : E →ₗ[𝕜] F →ₗ⋆[𝕜] ((traceClass 𝕜).operatorGauge F E).Carrier :=
  LinearMap.mk₂'ₛₗ (RingHom.id 𝕜) (starRingEnd 𝕜)
    (fun x y ↦ ⟨rankOne 𝕜 x y, by
      rw [mem_finiteSubmodule_traceClass_iff_nuclearENorm_ne_top,
        ContinuousLinearMap.nuclearENorm_rankOne]
      exact ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top⟩)
    (fun x x' y ↦ OperatorGauge.Carrier.ext (by simp))
    (fun c x y ↦ OperatorGauge.Carrier.ext (by simp))
    (fun x y y' ↦ OperatorGauge.Carrier.ext (by simp))
    (fun c x y ↦ OperatorGauge.Carrier.ext (by simp [map_smulₛₗ]))

private theorem rankOneLinear_apply (x : E) (y : F) :
    (rankOneLinear 𝕜 x y).toContinuousLinearMap = rankOne 𝕜 x y := by
  rw [rankOneLinear, LinearMap.mk₂'ₛₗ_apply]

private theorem norm_rankOneLinear (x : E) (y : F) :
    ‖rankOneLinear 𝕜 x y‖ = ‖x‖ * ‖y‖ := by
  rw [OperatorGauge.Carrier.norm_def, rankOneLinear_apply, operatorGauge_apply,
    gauge_traceClass, ContinuousLinearMap.nuclearENorm_rankOne, ENNReal.toReal_mul,
    toReal_eNorm, toReal_eNorm]

/-- The continuous sesquilinear map sending `x,y` to the trace-class operator
`z ↦ ⟪y,z⟫ x`. -/
def traceClassRankOne : E →L[𝕜] F →L⋆[𝕜] ((traceClass 𝕜).operatorGauge F E).Carrier :=
  (rankOneLinear 𝕜).mkContinuous₂ 1 fun x y ↦ by rw [one_mul, norm_rankOneLinear]

@[simp] theorem toContinuousLinearMap_traceClassRankOne (x : E) (y : F) :
    (traceClassRankOne 𝕜 x y).toContinuousLinearMap = rankOne 𝕜 x y := by
  rw [traceClassRankOne, LinearMap.mkContinuous₂_apply, rankOneLinear_apply]

/-- The trace norm of a rank-one operator is the product of the two vector norms. -/
@[simp] theorem norm_traceClassRankOne (x : E) (y : F) :
    ‖traceClassRankOne 𝕜 x y‖ = ‖x‖ * ‖y‖ := by
  rw [traceClassRankOne, LinearMap.mkContinuous₂_apply, norm_rankOneLinear]

end TauCeti
