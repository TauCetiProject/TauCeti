/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.LinearAlgebra.Determinant.Quotient
import TauCeti.LinearAlgebra.Quotient.Lift

/-!
# Determinants of projected endomorphisms

Restrict an endomorphism to a submodule and project the result back to the submodule.
Right composition by an endomorphism that preserves the submodule multiplies this
determinant by the determinant of the restriction. The preservation hypothesis
defines the restriction in each formula. The projected determinant itself is
defined on all endomorphisms. The same formula holds for left
composition if the endomorphism also commutes with the projection.
For `LinearMap.blockDet_comp_left_of_mapsTo_sup`, the left factor preserves `D`
and a second submodule `Z`, and the projection to `D` preserves `Z`. The right
factor maps `D` into `D ⊔ Z` and preserves `D ⊓ Z`. The same determinant formula
holds if `D ⊓ Z` and its quotient in `D` are free.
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

/-- Inserting an endomorphism that preserves `D` before a final map `A` multiplies the
projected determinant by the determinant of the restriction. Only the first two maps in
the composition must preserve `D`. The projection need not be a retraction. -/
theorem blockDet_mul_mul_of_mapsTo (A : Module.End 𝕜 E) {T B : Module.End 𝕜 E}
    (ht : ∀ x ∈ D, T x ∈ D) (hb : ∀ x ∈ D, B x ∈ D) :
    π.blockDet (A * T * B) = LinearMap.det (T.restrict ht) * π.blockDet (A * B) := by
  rw [Module.End.mul_eq_comp, blockDet_comp π _ hb, Module.End.mul_eq_comp,
    blockDet_comp π _ ht, Module.End.mul_eq_comp, blockDet_comp π _ hb, mul_left_comm]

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

/-- Nonzero projected determinants for all retractions imply invariance. -/
theorem mapsTo_of_forall_blockDet_ne_zero [FiniteDimensional K D] {A : Module.End K V}
    (h : ∀ π : V →ₗ[K] D, π.comp D.subtype = LinearMap.id → blockDet π A ≠ 0) :
    ∀ x ∈ D, A x ∈ D := by
  intro x hx
  by_contra hn
  obtain ⟨π, hπ, h0⟩ := LinearMap.exists_extend_of_notMem (LinearMap.id : D →ₗ[K] D) hn 0
  apply h π hπ
  rw [blockDet_def, LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro hk
  have hm : (⟨x, hx⟩ : D) ∈ LinearMap.ker (π.comp (A.comp D.subtype)) :=
    LinearMap.mem_ker.mpr (by simpa using h0)
  rw [hk, Submodule.mem_bot] at hm
  have hz : x = 0 := congrArg Subtype.val hm
  exact hn (by rw [hz, map_zero]; exact D.zero_mem)

end Detection

section

variable {Z : Submodule 𝕜 E}

/-- Suppose that `A` preserves `D` and `Z` and `π` maps `Z` into `D ⊓ Z`.
If `B` maps `D` into `D ⊔ Z` and preserves `D ⊓ Z`, left composition by `A` multiplies
the block determinant of `B` by the determinant of the restriction of `A` to `D`.
This assumes that `D ⊓ Z` and its quotient in `D` are free, as they are over a field. -/
theorem blockDet_comp_left_of_mapsTo_sup
    [Module.Free 𝕜 (Z.comap D.subtype)] [Module.Free 𝕜 (D ⧸ Z.comap D.subtype)]
    (π : E →ₗ[𝕜] D) (hz : ∀ x ∈ Z, (π x).val ∈ Z)
    {A B : Module.End 𝕜 E} (ha : ∀ v ∈ D, A v ∈ D) (ha' : ∀ v ∈ Z, A v ∈ Z)
    (hb : ∀ v ∈ D, B v ∈ D ⊔ Z) (hb' : ∀ v ∈ D ⊓ Z, B v ∈ D ⊓ Z) :
    π.blockDet (A.comp B) = (A.restrict ha).det * π.blockDet B := by
  obtain ⟨F, hf, he⟩ := exists_sub_mem_of_mapsTo_sup (f := B.comp D.subtype)
    (T := Z.comap D.subtype) (D := D) (Z := Z)
    (fun x ↦ hb x x.property) (fun x hx ↦ (hb' x ⟨x.property, hx⟩).1)
  have h (C : Module.End 𝕜 E) (hc : ∀ x ∈ Z, C x ∈ Z) :
      π.blockDet (C.comp B) = π.blockDet C * F.det := by
    rw [blockDet_def, blockDet_def, ← LinearMap.det_comp]
    apply det_eq_of_eqOn_of_sub_mem (T := Z.comap D.subtype)
    · intro v hv
      exact hz _ (hc _ (hb' v ⟨v.property, hv⟩).2)
    · intro v hv
      exact congrArg (fun x ↦ π (C x)) (he v hv)
    · intro v
      simp only [Submodule.mem_comap, comp_apply, Submodule.subtype_apply, ← map_sub]
      exact hz _ (hc _ (hf v))
  have h₁ := h LinearMap.id (fun _ hx ↦ hx)
  have h₂ := blockDet_comp π LinearMap.id ha
  rw [LinearMap.id_comp] at h₁ h₂
  rw [h A ha', h₁, h₂, mul_assoc]

end

end LinearMap
