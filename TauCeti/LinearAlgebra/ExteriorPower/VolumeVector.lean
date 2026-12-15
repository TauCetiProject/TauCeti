/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Determinant
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.Charpoly.Nilpotent

/-!
# The exterior vector of an invariant subspace

Take the exterior product of a basis of a subspace. It gives a nonzero
vector in the exterior power of the ambient space. Every endomorphism
that preserves the subspace acts on this vector by its restricted determinant.
-/

@[expose] public section

open Module exteriorPower

namespace exteriorPower

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A nonzero exterior product representing the subspace `D`. -/
noncomputable def volumeVector (D : Submodule K V) [FiniteDimensional K D] : ⋀[K]^(finrank K D) V :=
  exteriorPower.map _ D.subtype (ιMulti K _ (Module.finBasis K D))

/-- A basis always gives a nonzero exterior product, including in dimension zero. -/
theorem volumeVector_ne_zero (D : Submodule K V) [FiniteDimensional K D] :
    volumeVector D ≠ 0 := by
  intro hz
  have hi := exteriorPower.map_injective_field (n := finrank K D) D.subtype_injective
  have h : ιMulti K _ (Module.finBasis K D) = 0 := hi (hz.trans (map_zero _).symm)
  exact (ιMulti_ne_zero_iff _).mpr (Module.finBasis K D).linearIndependent h

/-- The eigenvalue on the exterior vector is the determinant on the invariant subspace. -/
theorem map_volumeVector {D : Submodule K V} [FiniteDimensional K D] {F : Module.End K V}
    (hd : ∀ x ∈ D, F x ∈ D) :
    exteriorPower.map (finrank K D) F (volumeVector D) =
      LinearMap.det (F.restrict hd) • volumeVector D := by
  have he : F.comp D.subtype = D.subtype.comp (F.restrict hd) := rfl
  rw [volumeVector, ← LinearMap.comp_apply, ← exteriorPower.map_comp, he,
    exteriorPower.map_comp, LinearMap.comp_apply, LinearMap.map_exteriorPower_finrank_eq_det_smul,
    LinearMap.smul_apply, LinearMap.id_apply, map_smul]

variable {D : Submodule K V} {F : Module.End K V}

/-- An invariant restriction of a unipotent map is unipotent. -/
theorem restrict_unipotent {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {D : Submodule R M} {F : Module.End R M} (hd : ∀ x ∈ D, F x ∈ D) (hu : IsNilpotent (F - 1)) :
    IsNilpotent (F.restrict hd - 1) := by
  obtain ⟨n, hn⟩ := hu
  have h : Function.Semiconj Subtype.val (F.restrict hd - 1 : Module.End R D)
      (F - 1 : Module.End R M) := fun _ ↦ rfl
  refine ⟨n, LinearMap.ext fun x ↦ Subtype.ext ?_⟩
  rw [FunLike.coe_pow_eq_iterate, h.iterate_right n x, ← FunLike.coe_pow_eq_iterate, hn]
  rfl

/-- Unipotent maps preserve volume. -/
theorem det_eq_one_of_unipotent (hu : IsNilpotent (F - 1)) : LinearMap.det F = 1 := by
  by_cases h : Module.Finite K V
  case neg => exact LinearMap.det_eq_one_of_not_module_finite h F
  let b := Module.finBasis K V
  have hn : IsNilpotent (1 - F) := by simpa using hu.neg
  have hm := (LinearMap.isNilpotent_toMatrix_iff b _).mpr hn
  have he := Matrix.det_smul_one_sub_of_isNilpotent hm (1 : K)
  rwa [map_sub, LinearMap.toMatrix_one, one_smul, sub_sub_cancel, LinearMap.det_toMatrix,
    one_pow] at he

/-- The exterior vector of every invariant subspace is fixed by a unipotent map. -/
theorem map_volumeVector_of_unipotent [FiniteDimensional K D] (hd : ∀ x ∈ D, F x ∈ D)
    (hu : IsNilpotent (F - 1)) :
    exteriorPower.map (finrank K D) F (volumeVector D) = volumeVector D := by
  rw [map_volumeVector hd, det_eq_one_of_unipotent (restrict_unipotent hd hu), one_smul]

end exteriorPower
