/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
import TauCeti.Algebra.Star.Unitary.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Projective
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# Integral scalar matrices in the finite adelic unitary group

A norm-one integral finite idele lifts to a unitary integral adele, whose scalar matrix
lies in the integral subgroup and commutes with the finite adelic unitary group.
-/

public section

open IsDedekindDomain FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- A norm-one integral finite idele lifts to a unitary integral adele with the same
underlying finite adelic unit. -/
theorem exists_unitary_integralAdeles_of_integralUnits (x : integralUnits (𝓞 E) E)
    (hx : (x : (𝔸ᶠ[E])ˣ) ∈ unitary ((𝔸ᶠ[E])ˣ)) :
    ∃ z : unitary (integralAdeles (𝓞 E) E),
      Units.map (integralAdeles (𝓞 E) E).val.toRingHom (Unitary.toUnits z) = (x : (𝔸ᶠ[E])ˣ) := by
  obtain ⟨u, hu⟩ := (range_units_map_val_eq_integralUnits (𝓞 E) E).ge x.property
  have he : ((u : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) = (x : (𝔸ᶠ[E])ˣ) :=
    congrArg Units.val hu
  have hunit : (u : integralAdeles (𝓞 E) E) ∈ unitary (integralAdeles (𝓞 E) E) := by
    have h := mem_unitary_units_iff.mp hx
    rw [Unitary.mem_iff] at h ⊢
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · simpa only [Subalgebra.coe_mul, coe_star_integralAdeles, Subalgebra.coe_one, he] using h.1
    · simpa only [Subalgebra.coe_mul, coe_star_integralAdeles, Subalgebra.coe_one, he] using h.2
  let z : unitary (integralAdeles (𝓞 E) E) := ⟨u, hunit⟩
  have hz : Unitary.toUnits z = u := Units.ext (Unitary.val_toUnits_apply z)
  exact ⟨z, hz ▸ hu⟩

variable (E) (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- Send an integral norm-one scalar to its scalar matrix in the finite adelic unitary group. -/
noncomputable def finiteAdelicUnitaryGroup.integralScalar :
    unitary (integralAdeles (𝓞 E) E) →* finiteAdelicUnitaryGroup E ι :=
  (integralAdelicUnitaryGroup E ι).subtype.comp
    ((integralAdelicUnitaryGroupEquiv E ι).toMonoidHom.comp
      (unitarySubgroupUnitsEquiv.symm.toMonoidHom.comp (UnitaryGroup.scalarHom ι _)))

variable {E ι}

/-- The integral scalar map is the usual scalar matrix over the finite adeles. -/
@[simp] theorem finiteAdelicUnitaryGroup.coe_integralScalar
    (z : unitary (integralAdeles (𝓞 E) E)) :
    (integralScalar E ι z : GL ι 𝔸ᶠ[E]) =
      GeneralLinearGroup.scalar ι
        (Units.map (integralAdeles (𝓞 E) E).val.toRingHom (Unitary.toUnits z)) := by
  rw [integralScalar]
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
    coe_integralAdelicUnitaryGroupEquiv, coe_unitarySubgroupUnitsEquiv_symm_apply]
  have h : Unitary.toUnits (UnitaryGroup.scalarHom ι _ z) =
      GeneralLinearGroup.scalar ι (Unitary.toUnits z) := by
    apply Units.ext
    rw [Unitary.val_toUnits_apply, UnitaryGroup.coe_scalarHom, GeneralLinearGroup.coe_scalar,
      Unitary.val_toUnits_apply]
  rw [h, integralGL_def, GeneralLinearGroup.map_scalar]

/-- The scalar matrix of an integral norm-one scalar belongs to the integral subgroup. -/
@[simp] theorem finiteAdelicUnitaryGroup.integralScalar_mem_integralAdelicUnitaryGroup
    (z : unitary (integralAdeles (𝓞 E) E)) :
    integralScalar E ι z ∈ integralAdelicUnitaryGroup E ι :=
  (integralAdelicUnitaryGroupEquiv E ι
    (unitarySubgroupUnitsEquiv.symm (UnitaryGroup.scalarHom ι _ z))).property

/-- An integral norm-one scalar commutes with every finite adelic unitary matrix. -/
theorem finiteAdelicUnitaryGroup.commute_integralScalar
    (z : unitary (integralAdeles (𝓞 E) E)) (g : finiteAdelicUnitaryGroup E ι) :
    Commute (integralScalar E ι z) g := by
  rw [commute_iff_eq]
  apply Subtype.ext
  simp only [Subgroup.coe_mul, coe_integralScalar]
  exact GeneralLinearGroup.scalar_commute _ _

end TauCeti
