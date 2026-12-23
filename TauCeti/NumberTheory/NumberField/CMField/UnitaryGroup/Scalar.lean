/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
import TauCeti.Algebra.Star.Unitary.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Projective

/-!
# Scalar matrices in the finite adelic unitary group

The scalar matrix of a unitary finite adele lies in the finite adelic unitary group
(`TauCeti.finiteAdelicUnitaryGroup.scalar`) and commutes with it. The scalar matrix of a unitary
integral adele lies in the integral subgroup (`TauCeti.finiteAdelicUnitaryGroup.integralScalar`).
-/

public section

open IsDedekindDomain FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]
  (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- Send a norm-one finite adele to its scalar matrix in the finite adelic unitary group. -/
noncomputable def finiteAdelicUnitaryGroup.scalar :
    unitary 𝔸ᶠ[E] →* finiteAdelicUnitaryGroup E ι :=
  unitarySubgroupUnitsEquiv.symm.toMonoidHom.comp (UnitaryGroup.scalarHom ι _)

/-- Send an integral norm-one scalar to its scalar matrix in the finite adelic unitary group. -/
noncomputable def finiteAdelicUnitaryGroup.integralScalar :
    unitary (integralAdeles (𝓞 E) E) →* finiteAdelicUnitaryGroup E ι :=
  (integralAdelicUnitaryGroup E ι).subtype.comp
    ((integralAdelicUnitaryGroupEquiv E ι).toMonoidHom.comp
      (unitarySubgroupUnitsEquiv.symm.toMonoidHom.comp (UnitaryGroup.scalarHom ι _)))

variable {E ι}

/-- The scalar map is the usual scalar matrix over the finite adeles. -/
@[simp] theorem finiteAdelicUnitaryGroup.coe_scalar (z : unitary 𝔸ᶠ[E]) :
    (finiteAdelicUnitaryGroup.scalar E ι z : GL ι 𝔸ᶠ[E]) =
      GeneralLinearGroup.scalar ι (Unitary.toUnits z) := by
  apply Units.ext
  rw [finiteAdelicUnitaryGroup.scalar, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    coe_unitarySubgroupUnitsEquiv_symm_apply, Unitary.val_toUnits_apply,
    UnitaryGroup.coe_scalarHom, GeneralLinearGroup.coe_scalar, Unitary.val_toUnits_apply]

/-- A norm-one finite adele commutes, as a scalar, with every finite adelic unitary matrix. -/
theorem finiteAdelicUnitaryGroup.commute_scalar (z : unitary 𝔸ᶠ[E])
    (g : finiteAdelicUnitaryGroup E ι) : Commute (finiteAdelicUnitaryGroup.scalar E ι z) g := by
  rw [commute_iff_eq]
  apply Subtype.ext
  simp only [Subgroup.coe_mul, finiteAdelicUnitaryGroup.coe_scalar]
  exact GeneralLinearGroup.scalar_commute _ _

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
