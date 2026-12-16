/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Topology.Algebra.Module.LinearPMap.ArrowCongr

/-!
# Adjoints of operators transported along unitaries

For an operator `T : E →ₗ.[𝕜] F` between inner product spaces and linear isometric equivalences
`a : E ≃ₗᵢ[𝕜] E'` and `c : F ≃ₗᵢ[𝕜] F'`, the transport `c T a⁻¹ : E' →ₗ.[𝕜] F'`
(`LinearPMap.arrowCongr`) has adjoint `a T† c⁻¹`
(`LinearPMap.adjoint_arrowCongr`). Hence unitary transport carries the kernel of `T†`, the
cokernel of a closed operator with closed range, to its image under `c`. Unitary conjugation
(`LinearPMap.adjoint_conj`) is the case `a = c`.

The transport along `a` and `c` is written with the coercions through continuous linear
equivalences, `T.arrowCongr ((a : E ≃L[𝕜] E') : E ≃ₗ[𝕜] E') ((c : F ≃L[𝕜] F') : F ≃ₗ[𝕜] F')`, the
form in which the lemmas for continuous linear equivalences, such as
`LinearPMap.dense_arrowCongr_domain_iff`, apply.

## Main results

* `LinearPMap.IsFormalAdjoint.arrowCongr`: unitary transport preserves formal adjointness.
* `LinearPMap.adjoint_arrowCongr`: `(c T a⁻¹)† = a T† c⁻¹`.
-/

public section

open scoped InnerProductSpace

namespace LinearPMap

variable {𝕜 E F E' F' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F']

/-- **Unitary transport preserves formal adjointness.** If `S` is a formal adjoint of `T`, then
`a S c⁻¹` is a formal adjoint of `c T a⁻¹`. -/
theorem IsFormalAdjoint.arrowCongr {T : E →ₗ.[𝕜] F} {S : F →ₗ.[𝕜] E} (h : T.IsFormalAdjoint S)
    (a : E ≃ₗᵢ[𝕜] E') (c : F ≃ₗᵢ[𝕜] F') :
    (T.arrowCongr ((a : E ≃L[𝕜] E') : E ≃ₗ[𝕜] E') ((c : F ≃L[𝕜] F') : F ≃ₗ[𝕜] F')).IsFormalAdjoint
      (S.arrowCongr ((c : F ≃L[𝕜] F') : F ≃ₗ[𝕜] F') ((a : E ≃L[𝕜] E') : E ≃ₗ[𝕜] E')) :=
  fun x y ↦ by
    simpa [LinearIsometryEquiv.inner_map_eq_flip] using
      h ⟨_, mem_arrowCongr_domain_iff.1 x.property⟩ ⟨_, mem_arrowCongr_domain_iff.1 y.property⟩

variable [CompleteSpace E] [CompleteSpace E']

/-- A vector lies in the domain of the adjoint of `c T a⁻¹` exactly when its preimage under `c`
lies in the domain of `T†`. -/
private theorem mem_adjoint_arrowCongr_domain_iff {T : E →ₗ.[𝕜] F} (a : E ≃ₗᵢ[𝕜] E')
    (c : F ≃ₗᵢ[𝕜] F') {y : F'} :
    y ∈ (T.arrowCongr ((a : E ≃L[𝕜] E') : E ≃ₗ[𝕜] E')
      ((c : F ≃L[𝕜] F') : F ≃ₗ[𝕜] F'))†.domain ↔ c.symm y ∈ T†.domain := by
  have hφ : Continuous fun x : (T.arrowCongr ((a : E ≃L[𝕜] E') : E ≃ₗ[𝕜] E')
      ((c : F ≃L[𝕜] F') : F ≃ₗ[𝕜] F')).domain ↦
      (⟨a.symm x, by simpa using mem_arrowCongr_domain_iff.1 x.property⟩ : T.domain) :=
    (a.symm.continuous.comp continuous_subtypeVal).subtype_mk _
  have hψ : Continuous fun x : T.domain ↦
      (⟨a x, map_mem_arrowCongr_domain x⟩ : (T.arrowCongr ((a : E ≃L[𝕜] E') : E ≃ₗ[𝕜] E')
        ((c : F ≃L[𝕜] F') : F ≃ₗ[𝕜] F')).domain) :=
    (a.continuous.comp continuous_subtypeVal).subtype_mk _
  rw [mem_adjoint_domain_iff, mem_adjoint_domain_iff]
  refine ⟨fun h ↦ (h.comp hψ).congr fun x ↦ ?_, fun h ↦ (h.comp hφ).congr fun x ↦ ?_⟩
  · simp [LinearIsometryEquiv.inner_map_eq_flip]
  · simp [LinearIsometryEquiv.inner_map_eq_flip]

/-- **Adjoint of a unitary transport.** For linear isometric equivalences `a` and `c`,
`(c T a⁻¹)† = a T† c⁻¹`. -/
@[simp]
theorem adjoint_arrowCongr (T : E →ₗ.[𝕜] F) (a : E ≃ₗᵢ[𝕜] E') (c : F ≃ₗᵢ[𝕜] F') :
    (T.arrowCongr ((a : E ≃L[𝕜] E') : E ≃ₗ[𝕜] E') ((c : F ≃L[𝕜] F') : F ≃ₗ[𝕜] F'))† =
      (T†).arrowCongr ((c : F ≃L[𝕜] F') : F ≃ₗ[𝕜] F') ((a : E ≃L[𝕜] E') : E ≃ₗ[𝕜] E') := by
  by_cases hT : Dense (T.domain : Set E)
  · have hT' := (dense_arrowCongr_domain_iff (T := T) (a : E ≃L[𝕜] E')
      ((c : F ≃L[𝕜] F') : F ≃ₗ[𝕜] F')).2 hT
    refine le_antisymm ?_ (((adjoint_isFormalAdjoint hT).symm.arrowCongr a c).le_adjoint hT')
    rw [← arrowCongr_le_arrowCongr_iff (a := ((c : F ≃L[𝕜] F') : F ≃ₗ[𝕜] F').symm)
      (c := ((a : E ≃L[𝕜] E') : E ≃ₗ[𝕜] E').symm), arrowCongr_arrowCongr_symm]
    have h := (adjoint_isFormalAdjoint hT').symm.arrowCongr a.symm c.symm
    rw [LinearIsometryEquiv.toContinuousLinearEquiv_symm,
      LinearIsometryEquiv.toContinuousLinearEquiv_symm, ContinuousLinearEquiv.toLinearEquiv_symm,
      ContinuousLinearEquiv.toLinearEquiv_symm, arrowCongr_arrowCongr_symm] at h
    exact h.le_adjoint hT
  · -- Off dense domains both adjoints take the junk value `0`, on the same domain.
    have hT' : ¬Dense ((T.arrowCongr ((a : E ≃L[𝕜] E') : E ≃ₗ[𝕜] E')
        ((c : F ≃L[𝕜] F') : F ≃ₗ[𝕜] F')).domain : Set E') := by
      simpa using hT
    refine ext (Submodule.ext fun y ↦ ?_) fun y hy hy' ↦ ?_
    · simp [mem_adjoint_arrowCongr_domain_iff]
    · rw [adjoint_apply_of_not_dense hT', arrowCongr_apply, adjoint_apply_of_not_dense hT,
        _root_.map_zero]

end LinearPMap
