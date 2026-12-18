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

* N. A. Shah, *Unipotent flows on homogeneous spaces*, Ph.D. thesis,
  Tata Institute of Fundamental Research, 1994, Notations 1.13 and 2.17,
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

/-- More incidence equations give a smaller solution space. -/
theorem wedgeIncidence_anti (n : ℕ) :
    Antitone (fun U : Submodule K W ↦ U.wedgeIncidence n) :=
  fun _ _ h _ hp u hu ↦ hp u (h hu)

@[simp] theorem wedgeIncidence_bot (n : ℕ) :
    (⊥ : Submodule K W).wedgeIncidence n = ⊤ := by
  ext p
  simp [mem_wedgeIncidence_iff]

/-- Incidence with a sum of submodules is incidence with both summands. -/
theorem wedgeIncidence_sup (U U' : Submodule K W) (n : ℕ) :
    (U ⊔ U').wedgeIncidence n = U.wedgeIncidence n ⊓ U'.wedgeIncidence n := by
  refine le_antisymm (le_inf (wedgeIncidence_anti n le_sup_left)
    (wedgeIncidence_anti n le_sup_right)) ?_
  intro p hp u hu
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp hu
  rw [map_add, add_mul, hp.1 a ha, hp.2 b hb, add_zero]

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
theorem exteriorPower_map_finBasisWedge_mem_wedgeIncidence_iff {F : V →ₗ[K] W}
    (hf : exteriorPower.map _ F D.finBasisWedge ≠ 0) (U : Submodule K W) :
    exteriorPower.map _ F D.finBasisWedge ∈ U.wedgeIncidence (finrank K D) ↔ U ≤ D.map F := by
  rw [finBasisWedge_def, exteriorPower.map_apply_ιMulti,
    exteriorPower.map_apply_ιMulti] at hf ⊢
  have hs : span K (Set.range (F ∘ D.subtype ∘ finBasis K D)) = D.map F := by
    simp only [Set.range_comp, ← map_span, Basis.span_eq, map_subtype_top]
  rw [ιMulti_mem_wedgeIncidence_iff ((exteriorPower.ιMulti_ne_zero_iff _).mp hf), hs]

/-- The equations for the top wedge recover every subspace contained in `D`. -/
@[simp] theorem finBasisWedge_mem_wedgeIncidence_iff (U : Submodule K V) :
    D.finBasisWedge ∈ U.wedgeIncidence (finrank K D) ↔ U ≤ D := by
  simpa only [exteriorPower.map_id, LinearMap.id_apply, map_id] using
    exteriorPower_map_finBasisWedge_mem_wedgeIncidence_iff (D := D) (F := LinearMap.id)
      (by simpa only [exteriorPower.map_id, LinearMap.id_apply] using D.finBasisWedge_ne_zero) U

/-- A nonzero eigenvalue on the top wedge forces invariance of the subspace.
The eigenvalue is the determinant of the restriction. -/
theorem exteriorPower_map_finBasisWedge_eq_smul_iff {F : Module.End K V} {c : K} (hc : c ≠ 0) :
    exteriorPower.map _ F D.finBasisWedge = c • D.finBasisWedge ↔
      ∃ h : ∀ x ∈ D, F x ∈ D, LinearMap.det (F.restrict h) = c := by
  constructor
  · intro he
    have hn : exteriorPower.map _ F D.finBasisWedge ≠ 0 := by
      rw [he]
      exact smul_ne_zero hc D.finBasisWedge_ne_zero
    have hs : D.map F ≤ D := by
      rw [← finBasisWedge_mem_wedgeIncidence_iff]
      have hm := (exteriorPower_map_finBasisWedge_mem_wedgeIncidence_iff hn (D.map F)).mpr le_rfl
      rw [he] at hm
      exact (smul_mem_iff _ hc).mp hm
    have hi : ∀ x ∈ D, F x ∈ D := fun x hx ↦ hs ⟨x, hx, rfl⟩
    exact ⟨hi, smul_left_injective K D.finBasisWedge_ne_zero
      ((exteriorPower_map_finBasisWedge hi).symm.trans he)⟩
  · rintro ⟨h, rfl⟩
    exact exteriorPower_map_finBasisWedge h

/-- Every nonzero vector on the top exterior line is a nonzero multiple of the basis wedge. -/
theorem exists_ne_zero_smul_finBasisWedge_of_mem_span
    {p : ⋀[K]^(finrank K D) V} (hp : p ∈ span K {D.finBasisWedge}) (hp0 : p ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ p = a • D.finBasisWedge := by
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hp
  exact ⟨a, left_ne_zero_of_smul hp0, rfl⟩

/-- The incidence test holds on the entire top line when the image is nonzero. -/
theorem exteriorPower_map_mem_wedgeIncidence_iff_of_mem_span
    {p : ⋀[K]^(finrank K D) V} (hp : p ∈ span K {D.finBasisWedge}) {F : V →ₗ[K] W}
    (hf : exteriorPower.map _ F p ≠ 0) (U : Submodule K W) :
    exteriorPower.map _ F p ∈ U.wedgeIncidence (finrank K D) ↔ U ≤ D.map F := by
  have hp0 : p ≠ 0 := fun h ↦ hf (by rw [h, map_zero])
  obtain ⟨a, ha, rfl⟩ := exists_ne_zero_smul_finBasisWedge_of_mem_span hp hp0
  rw [map_smul] at hf ⊢
  rw [smul_mem_iff _ ha]
  exact exteriorPower_map_finBasisWedge_mem_wedgeIncidence_iff (fun h ↦ hf (by rw [h, smul_zero])) U

/-- The eigenvalue criterion is independent of the nonzero vector on the top line. -/
theorem exteriorPower_map_eq_smul_iff_of_mem_span
    {p : ⋀[K]^(finrank K D) V} (hp : p ∈ span K {D.finBasisWedge}) (hp0 : p ≠ 0)
    (F : Module.End K V) {c : K} (hc : c ≠ 0) :
    exteriorPower.map _ F p = c • p ↔
      ∃ h : ∀ x ∈ D, F x ∈ D, LinearMap.det (F.restrict h) = c := by
  obtain ⟨a, ha, rfl⟩ := exists_ne_zero_smul_finBasisWedge_of_mem_span hp hp0
  rw [map_smul, smul_comm c a, (smul_right_injective _ ha).eq_iff,
    exteriorPower_map_finBasisWedge_eq_smul_iff hc]

/-- An endomorphism fixes a nonzero top wedge exactly when it preserves the
subspace and its restriction has determinant one. -/
theorem exteriorPower_map_eq_self_iff_of_mem_span
    {p : ⋀[K]^(finrank K D) V} (hp : p ∈ span K {D.finBasisWedge}) (hp0 : p ≠ 0)
    (F : Module.End K V) :
    exteriorPower.map _ F p = p ↔
      ∃ h : ∀ x ∈ D, F x ∈ D, LinearMap.det (F.restrict h) = 1 := by
  simpa only [one_smul] using exteriorPower_map_eq_smul_iff_of_mem_span hp hp0 F one_ne_zero

/-- Preservation of the top wedge up to sign permits either sign for the determinant. -/
theorem exteriorPower_map_eq_or_eq_neg_iff_of_mem_span
    {p : ⋀[K]^(finrank K D) V} (hp : p ∈ span K {D.finBasisWedge}) (hp0 : p ≠ 0)
    (F : Module.End K V) :
    exteriorPower.map _ F p = p ∨ exteriorPower.map _ F p = -p ↔
      ∃ h : ∀ x ∈ D, F x ∈ D,
        LinearMap.det (F.restrict h) = 1 ∨ LinearMap.det (F.restrict h) = -1 := by
  have hneg : exteriorPower.map _ F p = -p ↔
      ∃ h : ∀ x ∈ D, F x ∈ D, LinearMap.det (F.restrict h) = -1 := by
    rw [← exteriorPower_map_eq_smul_iff_of_mem_span hp hp0 F (neg_ne_zero.mpr one_ne_zero),
      _root_.neg_one_smul K p]
  rw [exteriorPower_map_eq_self_iff_of_mem_span hp hp0, hneg, ← exists_or]

end Submodule
