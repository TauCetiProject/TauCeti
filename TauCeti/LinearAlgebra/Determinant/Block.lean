/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Determinants of projected endomorphisms

Restrict an endomorphism to a submodule and project the result back to the submodule.
Right composition by an endomorphism that preserves the submodule multiplies this
determinant by the determinant of the restriction. The preservation hypothesis
defines the restriction in each formula. The projected determinant itself is
defined on all endomorphisms. The same formula holds for left
composition if the endomorphism also commutes with the projection.
Nonvanishing for every retraction detects invariance.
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

section Detection

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {D : Submodule K V}

/-- A point outside a subspace lies in the kernel of some retraction onto it. -/
theorem _root_.Submodule.exists_retraction_killing {x : V} (hx : x ∉ D) :
    ∃ π : V →ₗ[K] D, π.comp D.subtype = LinearMap.id ∧ π x = 0 := by
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem hx
  obtain ⟨q, hq⟩ := D.subtype.exists_leftInverse_of_injective D.ker_subtype
  let π := q - f.smulRight ((f x)⁻¹ • q x)
  refine ⟨π, ?_, ?_⟩
  · apply LinearMap.ext
    intro y
    have h0 : f y.val = 0 := hker y.property
    have h1 : q y.val = y := LinearMap.congr_fun hq y
    simp [π, h0, h1]
  · simp [π, smul_inv_smul₀ hf]

/-- Nonzero projected determinants for all retractions imply invariance. -/
theorem mapsTo_of_forall_blockDet_ne_zero [FiniteDimensional K D] {A : Module.End K V}
    (h : ∀ π : V →ₗ[K] D, π.comp D.subtype = LinearMap.id → blockDet π A ≠ 0) :
    ∀ x ∈ D, A x ∈ D := by
  intro x hx
  by_contra hn
  obtain ⟨π, hπ, h0⟩ := Submodule.exists_retraction_killing hn
  apply h π hπ
  rw [blockDet_def, LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro hk
  have hm : (⟨x, hx⟩ : D) ∈ LinearMap.ker (π.comp (A.comp D.subtype)) := h0
  rw [hk, Submodule.mem_bot] at hm
  have hz : x = 0 := congrArg Subtype.val hm
  exact hn (by rw [hz, map_zero]; exact D.zero_mem)

end Detection

end LinearMap
