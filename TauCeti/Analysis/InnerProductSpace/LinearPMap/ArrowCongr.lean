/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.LinearAlgebra.LinearPMap.ArrowCongr

/-!
# Adjoints of operators transported along unitaries

For an operator `T : E →ₗ.[𝕜] F` between inner product spaces and linear isometric equivalences
`a : E ≃ₗᵢ[𝕜] E'` and `c : F ≃ₗᵢ[𝕜] F'`, the transport `c T a⁻¹ : E' →ₗ.[𝕜] F'`
(`LinearPMap.arrowCongr`) has adjoint `a T† c⁻¹`
(`LinearPMap.adjoint_arrowCongr`). Hence unitary transport carries the kernel of `T†`, the
cokernel of a closed operator with closed range, to its image under `c`. This is the two-space
counterpart of `LinearPMap.adjoint_conj`.

## Main results

* `LinearPMap.dense_arrowCongr_domain_iff`: the transport is densely defined exactly when `T` is.
* `LinearPMap.IsFormalAdjoint.arrowCongr`: unitary transport preserves formal adjointness.
* `LinearPMap.adjoint_arrowCongr`: `(c T a⁻¹)† = a T† c⁻¹`.
-/

public section

open scoped InnerProductSpace

namespace LinearPMap

variable {𝕜 E F E' F' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F']

/-- The transport of `T` along linear isometric equivalences is densely defined exactly when `T`
is. -/
@[simp]
theorem dense_arrowCongr_domain_iff {T : E →ₗ.[𝕜] F} (a : E ≃ₗᵢ[𝕜] E') (c : F ≃ₗᵢ[𝕜] F') :
    Dense ((T.arrowCongr a.toLinearEquiv c.toLinearEquiv).domain : Set E') ↔
      Dense (T.domain : Set E) := by
  rw [arrowCongr_domain, Submodule.map_coe]
  exact a.toHomeomorph.isDenseEmbedding.dense_image

/-- **Unitary transport preserves formal adjointness.** If `S` is a formal adjoint of `T`, then
`a S c⁻¹` is a formal adjoint of `c T a⁻¹`. -/
theorem IsFormalAdjoint.arrowCongr {T : E →ₗ.[𝕜] F} {S : F →ₗ.[𝕜] E} (h : T.IsFormalAdjoint S)
    (a : E ≃ₗᵢ[𝕜] E') (c : F ≃ₗᵢ[𝕜] F') :
    (T.arrowCongr a.toLinearEquiv c.toLinearEquiv).IsFormalAdjoint
      (S.arrowCongr c.toLinearEquiv a.toLinearEquiv) := fun x y ↦ by
  simpa [LinearIsometryEquiv.inner_map_eq_flip] using
    h ⟨_, mem_arrowCongr_domain_iff.1 x.property⟩ ⟨_, mem_arrowCongr_domain_iff.1 y.property⟩

variable [CompleteSpace E] [CompleteSpace E']

/-- A vector lies in the domain of the adjoint of `c T a⁻¹` exactly when its preimage under `c`
lies in the domain of `T†`. -/
private theorem mem_adjoint_arrowCongr_domain_iff {T : E →ₗ.[𝕜] F} (a : E ≃ₗᵢ[𝕜] E')
    (c : F ≃ₗᵢ[𝕜] F') {y : F'} :
    y ∈ (T.arrowCongr a.toLinearEquiv c.toLinearEquiv)†.domain ↔ c.symm y ∈ T†.domain := by
  have hφ : Continuous fun x : (T.arrowCongr a.toLinearEquiv c.toLinearEquiv).domain ↦
      (⟨a.symm x, by simpa using mem_arrowCongr_domain_iff.1 x.property⟩ : T.domain) :=
    (a.symm.continuous.comp continuous_subtypeVal).subtype_mk _
  have hψ : Continuous fun x : T.domain ↦
      (⟨a x, by simp⟩ : (T.arrowCongr a.toLinearEquiv c.toLinearEquiv).domain) :=
    (a.continuous.comp continuous_subtypeVal).subtype_mk _
  rw [mem_adjoint_domain_iff, mem_adjoint_domain_iff]
  refine ⟨fun h ↦ (h.comp hψ).congr fun x ↦ ?_, fun h ↦ (h.comp hφ).congr fun x ↦ ?_⟩
  · simp [LinearIsometryEquiv.inner_map_eq_flip]
  · simp [LinearIsometryEquiv.inner_map_eq_flip]

/-- **Adjoint of a unitary transport.** For linear isometric equivalences `a` and `c`,
`(c T a⁻¹)† = a T† c⁻¹`. -/
@[simp]
theorem adjoint_arrowCongr (T : E →ₗ.[𝕜] F) (a : E ≃ₗᵢ[𝕜] E') (c : F ≃ₗᵢ[𝕜] F') :
    (T.arrowCongr a.toLinearEquiv c.toLinearEquiv)† =
      (T†).arrowCongr c.toLinearEquiv a.toLinearEquiv := by
  by_cases hT : Dense (T.domain : Set E)
  · have hT' := (dense_arrowCongr_domain_iff (T := T) a c).2 hT
    refine le_antisymm ?_ (((adjoint_isFormalAdjoint hT).symm.arrowCongr a c).le_adjoint hT')
    rw [← arrowCongr_le_arrowCongr_iff (a := c.symm.toLinearEquiv) (c := a.symm.toLinearEquiv),
      LinearIsometryEquiv.toLinearEquiv_symm, LinearIsometryEquiv.toLinearEquiv_symm,
      arrowCongr_arrowCongr_symm]
    have h := (adjoint_isFormalAdjoint hT').symm.arrowCongr a.symm c.symm
    rw [LinearIsometryEquiv.toLinearEquiv_symm, LinearIsometryEquiv.toLinearEquiv_symm,
      arrowCongr_arrowCongr_symm] at h
    exact h.le_adjoint hT
  · -- Off dense domains both adjoints take the junk value `0`, on the same domain.
    have hT' : ¬Dense ((T.arrowCongr a.toLinearEquiv c.toLinearEquiv).domain : Set E') := by
      simpa using hT
    refine ext (Submodule.ext fun y ↦ ?_) fun y hy hy' ↦ ?_
    · simp [mem_adjoint_arrowCongr_domain_iff]
    · rw [adjoint_apply_of_not_dense hT', arrowCongr_apply, adjoint_apply_of_not_dense hT,
        _root_.map_zero]

end LinearPMap
