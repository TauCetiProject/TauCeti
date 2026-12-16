/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant

/-!
# Determinants of projected endomorphisms

Restrict an endomorphism to a submodule and project the result back to the submodule.
Right composition by an endomorphism that preserves the submodule multiplies this
determinant by the determinant of the restriction. The preservation hypothesis
defines the restriction in each formula. The projected determinant itself is
defined on all endomorphisms. The same formula holds for left
composition if the endomorphism also commutes with the projection.
-/

public section

namespace LinearMap

variable {E 𝕜 : Type*} [CommRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {D : Submodule 𝕜 E} (π : E →ₗ[𝕜] D) (hπ : π.comp D.subtype = LinearMap.id)

/-- The determinant of the endomorphism of `D` obtained by projection along `π`. -/
noncomputable def blockDet (A : Module.End 𝕜 E) : 𝕜 :=
  LinearMap.det (π.comp (A.comp D.subtype))

theorem blockDet_def (A : Module.End 𝕜 E) :
    π.blockDet A = LinearMap.det (π.comp (A.comp D.subtype)) := (rfl)

include hπ in
/-- For a retraction onto `D` and an endomorphism that preserves `D`, the block
determinant is the determinant of the restriction to `D`. -/
theorem blockDet_restrict {A : Module.End 𝕜 E} (ha : ∀ v ∈ D, A v ∈ D) :
    π.blockDet A = LinearMap.det (A.restrict ha) := by
  have h := LinearMap.subtype_comp_restrict ha
  rw [LinearMap.domRestrict] at h
  rw [blockDet_def, ← h, ← LinearMap.comp_assoc, hπ, LinearMap.id_comp]

include hπ in
@[simp] theorem blockDet_one : π.blockDet 1 = 1 := by
  rw [blockDet_def, Module.End.one_eq_id, LinearMap.id_comp, hπ, LinearMap.det_id]

/-- Right composition by `B` that preserves `D` multiplies the block determinant by
`det (B.restrict hb)`. -/
theorem blockDet_comp (A : Module.End 𝕜 E) {B : Module.End 𝕜 E} (hb : ∀ v ∈ D, B v ∈ D) :
    π.blockDet (A.comp B) = LinearMap.det (B.restrict hb) * π.blockDet A := by
  have h := LinearMap.subtype_comp_restrict hb
  rw [LinearMap.domRestrict] at h
  rw [mul_comm, blockDet_def, blockDet_def, ← LinearMap.det_comp]
  simp only [LinearMap.comp_assoc, h]

/-- Left composition by `A` that preserves `D` and commutes with `π` multiplies the
block determinant by `det (A.restrict ha)`. -/
theorem blockDet_comp_left {A : Module.End 𝕜 E} (ha : ∀ v ∈ D, A v ∈ D)
    (h : ∀ v, π (A v) = A.restrict ha (π v)) (B : Module.End 𝕜 E) :
    π.blockDet (A.comp B) = LinearMap.det (A.restrict ha) * π.blockDet B := by
  rw [blockDet_def, blockDet_def, ← LinearMap.det_comp]
  congr 1
  exact LinearMap.ext fun v ↦ h _

end LinearMap
