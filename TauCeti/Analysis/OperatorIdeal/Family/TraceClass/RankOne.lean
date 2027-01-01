/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace

/-!
# Rank-one operators with the trace norm

The rank-one construction is continuous in the trace norm in both vectors
jointly. This allows integration of families of rank-one operators in the
trace class even when continuity is given only for the defining vectors.

Every trace-class operator `T` is a sum `∑ₖ ⟪uₖ, ·⟫ vₖ` with `∑ₖ ‖uₖ‖ ‖vₖ‖ ≤ ‖T‖₁` that converges
in the trace norm (`TauCeti.exists_hasSum_traceClassRankOne`), so the rank-one operators span a
dense subspace of the trace class (`TauCeti.dense_span_range_traceClassRankOne`). Hence a
continuous linear map from the trace class to a Hausdorff module is determined by its values on them
(`TauCeti.continuousLinearMap_ext_traceClassRankOne`), and the trace class of separable Hilbert
spaces is separable.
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

/-- The rank-one operator `z ↦ ⟪y, z⟫ x` depends continuously on `x` and `y` jointly, in the trace
norm. -/
@[fun_prop]
theorem continuous_traceClassRankOne :
    Continuous fun p : E × F ↦ traceClassRankOne 𝕜 p.1 p.2 := by
  simpa only [Function.comp_apply, ContinuousLinearMap.flip_apply] using
    ((traceClassRankOne 𝕜 (E := E) (F := F)).flip.continuous.comp continuous_snd).clm_apply
      continuous_fst

variable {𝕜}

/-- A series `∑ₖ ⟪uₖ, ·⟫ vₖ` with `∑ₖ ‖uₖ‖ ‖vₖ‖ < ∞` that sums to `T` in operator norm sums to `T`
in the trace norm. -/
theorem _root_.Summable.hasSum_traceClassRankOne {κ : Type*} {u : κ → F} {v : κ → E}
    (huv : Summable fun k ↦ ‖u k‖ * ‖v k‖) {T : ((traceClass 𝕜).operatorGauge F E).Carrier}
    (hT : HasSum (fun k ↦ rankOne 𝕜 (v k) (u k)) T.toContinuousLinearMap) :
    HasSum (fun k ↦ traceClassRankOne 𝕜 (v k) (u k)) T := by
  obtain ⟨S, hS⟩ : Summable fun k ↦ traceClassRankOne 𝕜 (v k) (u k) :=
    .of_norm (by simpa [mul_comm] using huv)
  have hS' := hS.mapL (OperatorGauge.Carrier.toContinuousLinearMapL _)
  simp only [OperatorGauge.Carrier.toContinuousLinearMapL_apply,
    toContinuousLinearMap_traceClassRankOne] at hS'
  rwa [← OperatorGauge.Carrier.toContinuousLinearMap_injective (hS'.unique hT)]

universe u in
/-- **Nuclear series in the trace norm.** Every trace-class operator `T` is a sum
`∑ₖ ⟪uₖ, ·⟫ vₖ` of rank-one operators, convergent in the trace norm, with
`∑ₖ ‖uₖ‖ ‖vₖ‖ ≤ ‖T‖₁`. -/
theorem exists_hasSum_traceClassRankOne {F : Type u} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] (T : ((traceClass 𝕜).operatorGauge F E).Carrier) :
    ∃ (κ : Type u) (u : κ → F) (v : κ → E), Summable (fun k ↦ ‖u k‖ * ‖v k‖) ∧
      ∑' k, ‖u k‖ * ‖v k‖ ≤ ‖T‖ ∧ HasSum (fun k ↦ traceClassRankOne 𝕜 (v k) (u k)) T := by
  obtain ⟨κ, u, v, huv, hle, hT⟩ :=
    ContinuousLinearMap.exists_hasSum_rankOne_of_mem_traceClass T.mem_finiteSubmodule
  refine ⟨κ, u, v, huv, hle.trans_eq ?_, huv.hasSum_traceClassRankOne hT⟩
  rw [OperatorGauge.Carrier.norm_def, operatorGauge_apply, gauge_traceClass,
    ContinuousLinearMap.nuclearENorm_def, ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.coe_ne_top]
  simp

variable (𝕜 E F) in
/-- The rank-one operators span a dense subspace of the trace class. -/
theorem dense_span_range_traceClassRankOne :
    Dense (Submodule.span 𝕜 (Set.range fun p : E × F ↦ traceClassRankOne 𝕜 p.1 p.2) :
      Set ((traceClass 𝕜).operatorGauge F E).Carrier) := fun T ↦ by
  obtain ⟨κ, u, v, -, -, hT⟩ := exists_hasSum_traceClassRankOne T
  exact mem_closure_of_tendsto hT <| .of_forall fun s ↦
    Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ⟨(v k, u k), rfl⟩

/-- The trace-class operators between separable Hilbert spaces form a separable Banach space. -/
instance [TopologicalSpace.SeparableSpace E] [TopologicalSpace.SeparableSpace F] :
    TopologicalSpace.SeparableSpace ((traceClass 𝕜).operatorGauge F E).Carrier := by
  have h := TopologicalSpace.isSeparable_range (continuous_traceClassRankOne 𝕜 (E := E) (F := F))
  rw [← TopologicalSpace.isSeparable_univ_iff,
    ← (dense_span_range_traceClassRankOne 𝕜 E F).closure_eq]
  exact (h.span (R := 𝕜)).closure

/-- Continuous semilinear maps from the trace class to a Hausdorff topological module that agree on
the rank-one operators are equal. -/
theorem continuousLinearMap_ext_traceClassRankOne {R : Type*} [Semiring R] {σ : 𝕜 →+* R}
    {G : Type*} [TopologicalSpace G] [T2Space G] [AddCommMonoid G] [Module R G]
    {f g : ((traceClass 𝕜).operatorGauge F E).Carrier →SL[σ] G}
    (h : ∀ (x : E) (y : F), f (traceClassRankOne 𝕜 x y) = g (traceClassRankOne 𝕜 x y)) : f = g :=
  ContinuousLinearMap.ext_on (dense_span_range_traceClassRankOne 𝕜 E F) <| by
    rintro _ ⟨p, rfl⟩
    exact h p.1 p.2

end TauCeti
