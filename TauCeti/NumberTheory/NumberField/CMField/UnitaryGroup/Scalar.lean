/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Projective

/-!
# Integral scalar matrices in the finite adelic unitary group

The scalar matrix of a unitary integral adele lies in the integral subgroup and commutes
with the finite adelic unitary group. Its local components and reductions are scalar matrices.
-/

public section

open IsDedekindDomain FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.integralAdelicUnitaryGroup

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]
  (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- Send an integral norm-one scalar to its scalar matrix in the integral adelic unitary group. -/
noncomputable def integralScalar :
    unitary (integralAdeles (𝓞 E) E) →* integralAdelicUnitaryGroup E ι :=
  (integralAdelicUnitaryGroupEquiv E ι).toMonoidHom.comp
    (unitarySubgroupUnitsEquiv.symm.toMonoidHom.comp (UnitaryGroup.scalarHom ι _))

variable {E ι}

/-- The integral scalar map is the usual scalar matrix over the finite adeles. -/
@[simp] theorem coe_integralScalar (z : unitary (integralAdeles (𝓞 E) E)) :
    ((integralScalar E ι z : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
      GeneralLinearGroup.scalar ι
        (Units.map (integralAdeles (𝓞 E) E).val.toRingHom (Unitary.toUnits z)) := by
  rw [integralScalar]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, coe_integralAdelicUnitaryGroupEquiv,
    coe_unitarySubgroupUnitsEquiv_symm_apply, UnitaryGroup.toUnits_scalarHom, integralGL_def,
    GeneralLinearGroup.map_scalar]

/-- An integral norm-one scalar commutes with every finite adelic unitary matrix. -/
theorem commute_integralScalar (z : unitary (integralAdeles (𝓞 E) E))
    (g : finiteAdelicUnitaryGroup E ι) :
    Commute (integralScalar E ι z : finiteAdelicUnitaryGroup E ι) g := by
  rw [commute_iff_eq]
  apply Subtype.ext
  simp only [Subgroup.coe_mul, coe_integralScalar]
  exact GeneralLinearGroup.scalar_commute _ _

/-- The local component of an integral scalar matrix is scalar with the projected coefficient. -/
@[simp] theorem proj_integralScalar (z : unitary (integralAdeles (𝓞 E) E))
    (w : HeightOneSpectrum (𝓞 E)) :
    finiteAdelicUnitaryGroup.proj E ι w (integralScalar E ι z) =
      GeneralLinearGroup.scalar ι
        (unitsProj E w (Units.map (integralAdeles (𝓞 E) E).val.toRingHom (Unitary.toUnits z))) := by
  rw [finiteAdelicUnitaryGroup.proj_eq_map, coe_integralScalar, GeneralLinearGroup.map_scalar]
  exact congrArg (GeneralLinearGroup.scalar ι) (Units.ext (by simp))

/-- An integral scalar matrix is supported on any set outside which its coefficient is `1`. -/
theorem integralScalar_mem_supportedOn {S : Set (HeightOneSpectrum (𝓞 E))}
    {z : unitary (integralAdeles (𝓞 E) E)}
    (hz : ∀ w ∉ S, ((z : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) w = 1) :
    (integralScalar E ι z : finiteAdelicUnitaryGroup E ι) ∈
      finiteAdelicUnitaryGroup.supportedOn E ι S := by
  refine finiteAdelicUnitaryGroup.mem_supportedOn_iff.mpr fun w hw ↦ ?_
  rw [proj_integralScalar, ← map_one (GeneralLinearGroup.scalar ι)]
  exact congrArg (GeneralLinearGroup.scalar ι) (Units.ext (by
    simpa [coe_unitsProj_apply, Units.coe_map, Unitary.val_toUnits_apply] using hz w hw))

/-- The integral local component of an integral scalar matrix is scalar with the projected unit. -/
@[simp] theorem integralProj_integralScalar (z : unitary (integralAdeles (𝓞 E) E))
    (w : HeightOneSpectrum (𝓞 E)) :
    integralProj E ι w (integralScalar E ι z) = GeneralLinearGroup.scalar ι
      (Units.map (FiniteAdeleRing.integralProj E w) (Unitary.toUnits z)) := by
  rw [integralScalar]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    integralProj_integralAdelicUnitaryGroupEquiv, coe_unitarySubgroupUnitsEquiv_symm_apply,
    UnitaryGroup.toUnits_scalarHom, GeneralLinearGroup.map_scalar]

/-- Reducing an integral scalar matrix gives the scalar matrix of the reduced local unit. -/
@[simp] theorem residueProj_integralScalar (z : unitary (integralAdeles (𝓞 E) E))
    (w : HeightOneSpectrum (𝓞 E)) :
    residueProj E ι w (integralScalar E ι z) = GeneralLinearGroup.scalar ι
      (Units.map ((IsLocalRing.residue _).comp (FiniteAdeleRing.integralProj E w))
        (Unitary.toUnits z)) := by
  rw [residueProj_apply, integralProj_integralScalar, GeneralLinearGroup.map_scalar]
  exact congrArg (GeneralLinearGroup.scalar ι) (Units.ext (by simp))

end TauCeti.integralAdelicUnitaryGroup
