/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.RankOne
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Norming

/-!
# The dual of the trace class

Let `E` and `F` be Hilbert spaces over `𝕜 = ℝ` or `ℂ`. A bounded operator `X : F → E` gives the
functional `T ↦ Tr (X T)` on the trace-class operators `T : E → F`. This file proves that every
continuous functional on the trace class has this form, and that its norm is the operator norm of
`X`: the Banach space of bounded operators `F → E` is the dual of the trace class of operators
`E → F` (`TauCeti.traceClassDualEquiv`). In particular the bounded operators on a Hilbert space
form a dual Banach space. For compact `X` the isometric embedding is the case `p = ∞`, `q = 1` of
`TauCeti.SchattenClass.tracePairing`.

The operator that represents a functional `φ` is given by its matrix coefficients,
`⟪y, X x⟫ = φ (⟪y, ·⟫ x)` (`StrongDual.inner_traceClassDualEquiv_symm_apply`). By the Riesz
representation theorem these define a bounded operator, and `T ↦ Tr (X T)` agrees with `φ` because
the rank-one operators span a dense subspace of the trace class.

## Main declarations

* `TauCeti.traceClassDualEquiv`: the linear isometric equivalence `X ↦ (T ↦ Tr (X T))` of
  `F →L[𝕜] E` with the dual of the trace-class operators `E → F`.
* `StrongDual.inner_traceClassDualEquiv_symm_apply`: the matrix coefficients of the inverse.
* `TauCeti.traceClassDualEquiv_id`: the trace corresponds to the identity operator.
* `StrongDual.trace_traceClassDualEquiv_symm_comp`: `φ T = Tr (X T)` for the operator `X` that
  represents `φ`.

## References

* M. Reed, B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised
  edition, Academic Press, 1980, §VI.6.
* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 3.
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace TauCeti.OperatorIdealFamily
open scoped InnerProductSpace

namespace TauCeti

variable (𝕜 E F : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

variable {𝕜 E F} in
private theorem comp_mem_finiteSubmodule_traceClass (X : F →L[𝕜] E)
    (T : ((traceClass 𝕜).operatorGauge E F).Carrier) :
    X ∘L T.toContinuousLinearMap ∈ ((traceClass 𝕜).operatorGauge E E).finiteSubmodule := by
  simpa using X.comp_comp_mem_traceClass T.mem_finiteSubmodule (.id 𝕜 E)

variable {𝕜 E F} in
private theorem norm_trace_comp_le (X : F →L[𝕜] E)
    (T : ((traceClass 𝕜).operatorGauge E F).Carrier) :
    ‖(X ∘L T.toContinuousLinearMap).trace‖ ≤ ‖X‖ * ‖T‖ := by
  have h := enorm_trace_comp_le_mul_nuclearENorm X T.toContinuousLinearMap
  rw [← gauge_traceClass, ← operatorGauge_apply, ← OperatorGauge.Carrier.enorm_eq_gauge] at h
  simpa only [ENNReal.toReal_mul, toReal_eNorm] using ENNReal.toReal_mono (by finiteness) h

/-- The functional `T ↦ Tr (X T)` on the trace class, linearly in the bounded operator `X`. -/
private def traceClassPairing :
    (F →L[𝕜] E) →ₗ[𝕜] StrongDual 𝕜 ((traceClass 𝕜).operatorGauge E F).Carrier where
  toFun X := LinearMap.mkContinuous
    { toFun T := (X ∘L T.toContinuousLinearMap).trace
      map_add' S T := by
        rw [OperatorGauge.Carrier.toContinuousLinearMap_add, comp_add,
          trace_add (comp_mem_finiteSubmodule_traceClass X S)
            (comp_mem_finiteSubmodule_traceClass X T)]
      map_smul' c T := by simp }
    ‖X‖ (norm_trace_comp_le X)
  map_add' X Y := by
    ext T
    simpa using trace_add (comp_mem_finiteSubmodule_traceClass X T)
      (comp_mem_finiteSubmodule_traceClass Y T)
  map_smul' c X := by
    ext T
    simp

variable {𝕜 E F} in
private theorem traceClassPairing_apply (X : F →L[𝕜] E)
    (T : ((traceClass 𝕜).operatorGauge E F).Carrier) :
    traceClassPairing 𝕜 E F X T = (X ∘L T.toContinuousLinearMap).trace := by
  simp only [traceClassPairing, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mkContinuous_apply]

variable {𝕜 E F} in
private theorem norm_traceClassPairing (X : F →L[𝕜] E) : ‖traceClassPairing 𝕜 E F X‖ = ‖X‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) (norm_trace_comp_le X))
    (opNorm_le_of_norm_inner_le (norm_nonneg _) fun x y ↦ ?_)
  -- The value at the rank-one operator `⟪y, ·⟫ x` is the matrix coefficient `⟪y, X x⟫`.
  simpa [traceClassPairing_apply, mul_assoc] using
    (traceClassPairing 𝕜 E F X).le_opNorm (traceClassRankOne 𝕜 x y)

variable {𝕜 E F} in
/-- The bounded operator with the matrix coefficients `⟪y, X x⟫ = φ (⟪y, ·⟫ x)`. -/
private theorem exists_inner_apply_eq
    (φ : StrongDual 𝕜 ((traceClass 𝕜).operatorGauge E F).Carrier) :
    ∃ X : F →L[𝕜] E, ∀ x y, ⟪y, X x⟫_𝕜 = φ (traceClassRankOne 𝕜 x y) := by
  -- The bounded sesquilinear form `(y, x) ↦ φ (⟪y, ·⟫ x)`, and its operator by Riesz.
  let B : E →L⋆[𝕜] StrongDual 𝕜 F :=
    (compL 𝕜 F _ 𝕜 φ).comp (traceClassRankOne 𝕜 (E := F) (F := E)).flip
  let A : E →L[𝕜] F := ((toDual 𝕜 F).symm.toContinuousLinearEquiv : StrongDual 𝕜 F →L⋆[𝕜] F).comp B
  exact ⟨adjoint A, fun x y ↦ by simp [adjoint_inner_right, A, B]⟩

/-- **Trace-class duality.** The bounded operators `X : F → E` between Hilbert spaces are the
dual of the trace-class operators `T : E → F`, isometrically, by the pairing `Tr (X T)`. -/
def traceClassDualEquiv :
    (F →L[𝕜] E) ≃ₗᵢ[𝕜] StrongDual 𝕜 ((traceClass 𝕜).operatorGauge E F).Carrier :=
  .ofSurjective ⟨traceClassPairing 𝕜 E F, norm_traceClassPairing⟩ fun φ ↦ by
    obtain ⟨X, hX⟩ := exists_inner_apply_eq φ
    exact ⟨X, continuousLinearMap_ext_traceClassRankOne fun x y ↦ by
      simp [traceClassPairing_apply, hX]⟩

variable {𝕜 E F}

/-- The functional on the trace class given by the bounded operator `X` is `T ↦ Tr (X T)`. -/
@[simp]
theorem _root_.ContinuousLinearMap.traceClassDualEquiv_apply (X : F →L[𝕜] E)
    (T : ((traceClass 𝕜).operatorGauge E F).Carrier) :
    traceClassDualEquiv 𝕜 E F X T = (X ∘L T.toContinuousLinearMap).trace := by
  rw [traceClassDualEquiv]
  exact (DFunLike.congr_fun (congrFun (LinearIsometryEquiv.coe_ofSurjective _ _) X) T).trans
    (traceClassPairing_apply X T)

variable (𝕜 E) in
/-- The trace itself is the functional given by the identity operator. -/
@[simp]
theorem traceClassDualEquiv_id : traceClassDualEquiv 𝕜 E E (.id 𝕜 E) = traceClassTraceCLM 𝕜 E := by
  ext T
  simp

/-- A continuous functional `φ` on the trace class is `T ↦ Tr (X T)` for the operator `X` that
represents it. -/
@[simp]
theorem _root_.StrongDual.trace_traceClassDualEquiv_symm_comp
    (φ : StrongDual 𝕜 ((traceClass 𝕜).operatorGauge E F).Carrier)
    (T : ((traceClass 𝕜).operatorGauge E F).Carrier) :
    ((traceClassDualEquiv 𝕜 E F).symm φ ∘L T.toContinuousLinearMap).trace = φ T := by
  rw [← traceClassDualEquiv_apply, LinearIsometryEquiv.apply_symm_apply]

/-- The operator that represents a continuous functional `φ` on the trace class has the matrix
coefficients `⟪y, X x⟫ = φ (⟪y, ·⟫ x)`. -/
@[simp]
theorem _root_.StrongDual.inner_traceClassDualEquiv_symm_apply
    (φ : StrongDual 𝕜 ((traceClass 𝕜).operatorGauge E F).Carrier) (x : F) (y : E) :
    ⟪y, (traceClassDualEquiv 𝕜 E F).symm φ x⟫_𝕜 = φ (traceClassRankOne 𝕜 x y) := by
  rw [← StrongDual.trace_traceClassDualEquiv_symm_comp, toContinuousLinearMap_traceClassRankOne,
    trace_comp_rankOne]

end TauCeti
