/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.FinBasisWedge
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Incidence equations on exterior powers

For a subspace `U`, the equations `u ∧ p = 0` for all `u ∈ U` define a linear
subspace of each exterior power. A nonzero top wedge of a subspace `D`
satisfies these equations exactly when `U ≤ D`. The same test applies to
the image of the wedge under a linear map if that image is nonzero.

This gives the linear equations for the translates of a homogeneous
orbit whose tangent space contains a specified subspace.

## References

* N. A. Shah, *Unipotent flows on homogeneous spaces*, Notations 1.13 and 2.17,
  and Theorem 2.23.
-/

public section

open Module

namespace Submodule

section Equations

variable {K W : Type*} [CommRing K] [AddCommGroup W] [Module K W] {n : ℕ}

/-- The solutions of the linear equations `u ∧ p = 0` for all `u ∈ U`. -/
def wedgeIncidence (U : Submodule K W) (n : ℕ) : Submodule K (⋀[K]^n W) where
  carrier := {p | ∀ u ∈ U, ExteriorAlgebra.ι K u * (p : ExteriorAlgebra K W) = 0}
  zero_mem' := by simp
  add_mem' ha hb u hu := by rw [coe_add, mul_add, ha u hu, hb u hu, add_zero]
  smul_mem' c p hp u hu := by rw [coe_smul, mul_smul_comm, hp u hu, smul_zero]

/-- Membership in the incidence subspace is a family of wedge equations. -/
theorem mem_wedgeIncidence_iff {U : Submodule K W} {p : ⋀[K]^n W} :
    p ∈ U.wedgeIncidence n ↔
      ∀ u ∈ U, ExteriorAlgebra.ι K u * (p : ExteriorAlgebra K W) = 0 := Iff.rfl

end Equations

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {n : ℕ}

/-- For an independent family, the incidence equations test containment in its span. -/
theorem ιMulti_mem_wedgeIncidence_iff {w : Fin n → W} (hw : LinearIndependent K w)
    (U : Submodule K W) :
    exteriorPower.ιMulti K n w ∈ U.wedgeIncidence n ↔ U ≤ span K (Set.range w) := by
  rw [mem_wedgeIncidence_iff]
  simp only [← TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hw]
  exact ⟨fun h _ hu ↦ h _ hu, fun h _ hu ↦ h hu⟩

variable {D : Submodule K V} [FiniteDimensional K D]

/-- A nonzero image of the top wedge tests containment in the image subspace. -/
theorem map_finBasisWedge_mem_wedgeIncidence_iff {F : V →ₗ[K] W}
    (hf : exteriorPower.map _ F D.finBasisWedge ≠ 0) (U : Submodule K W) :
    exteriorPower.map _ F D.finBasisWedge ∈ U.wedgeIncidence (finrank K D) ↔ U ≤ D.map F := by
  rw [finBasisWedge_def, exteriorPower.map_apply_ιMulti,
    exteriorPower.map_apply_ιMulti] at hf ⊢
  rw [ιMulti_mem_wedgeIncidence_iff ((exteriorPower.ιMulti_ne_zero_iff _).mp hf),
    Set.range_comp, ← map_span, Set.range_comp, ← map_span, Basis.span_eq, map_subtype_top]

/-- The equations for the top wedge recover every subspace contained in `D`. -/
theorem finBasisWedge_mem_wedgeIncidence_iff (U : Submodule K V) :
    D.finBasisWedge ∈ U.wedgeIncidence (finrank K D) ↔ U ≤ D := by
  simpa only [exteriorPower.map_id, LinearMap.id_apply, map_id] using
    map_finBasisWedge_mem_wedgeIncidence_iff (D := D) (F := LinearMap.id)
      (by simpa only [exteriorPower.map_id, LinearMap.id_apply] using D.finBasisWedge_ne_zero) U

/-- A nonzero eigenvalue on the top wedge forces invariance of the subspace.
The eigenvalue is the determinant of the restriction. -/
theorem map_finBasisWedge_eq_smul_iff {F : Module.End K V} {c : K} (hc : c ≠ 0) :
    exteriorPower.map _ F D.finBasisWedge = c • D.finBasisWedge ↔
      ∃ h : ∀ x ∈ D, F x ∈ D, LinearMap.det (F.restrict h) = c := by
  constructor
  · intro he
    have hn : exteriorPower.map _ F D.finBasisWedge ≠ 0 := by
      rw [he]
      exact smul_ne_zero hc D.finBasisWedge_ne_zero
    have hs : D.map F ≤ D := by
      rw [← finBasisWedge_mem_wedgeIncidence_iff]
      have hm := (map_finBasisWedge_mem_wedgeIncidence_iff hn (D.map F)).mpr le_rfl
      rw [he] at hm
      exact (smul_mem_iff _ hc).mp hm
    have hi : ∀ x ∈ D, F x ∈ D := fun x hx ↦ hs ⟨x, hx, rfl⟩
    exact ⟨hi, smul_left_injective K D.finBasisWedge_ne_zero
      ((exteriorPower_map_finBasisWedge hi).symm.trans he)⟩
  · rintro ⟨h, rfl⟩
    exact exteriorPower_map_finBasisWedge h

end Submodule
