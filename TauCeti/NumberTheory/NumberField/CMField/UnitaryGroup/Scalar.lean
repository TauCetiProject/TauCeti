/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Units
import TauCeti.Algebra.Star.Unitary.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Projective

/-!
# Integral scalar matrices in the finite adelic unitary group

The scalar matrix of a unitary integral adele lies in the integral subgroup and commutes
with the finite adelic unitary group. The integral-idele presentation also gives scalar
projection and reduction formulas.
-/

public section

open IsDedekindDomain FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]
  (ι : Type*) [Fintype ι] [DecidableEq ι]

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

namespace TauCeti.integralAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lift a norm-one integral finite idele to the integral scalar matrix via the scalar
homomorphism on unitary integral adeles. -/
noncomputable def ofScalar (z : integralUnits (𝓞 E) E)
    (hz : (z : (𝔸ᶠ[E])ˣ) ∈ unitary ((𝔸ᶠ[E])ˣ)) : integralAdelicUnitaryGroup E ι :=
  ⟨finiteAdelicUnitaryGroup.integralScalar E ι
      (exists_unitary_integralAdeles_of_integralUnits z hz).choose,
    finiteAdelicUnitaryGroup.integralScalar_mem_integralAdelicUnitaryGroup _⟩

/-- The underlying invertible matrix of `ofScalar` is the scalar matrix of the idele. -/
@[simp] theorem coe_ofScalar (z : integralUnits (𝓞 E) E) (hz) :
    ((ofScalar (ι := ι) z hz : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
      GeneralLinearGroup.scalar ι z.val := by
  unfold ofScalar
  rw [finiteAdelicUnitaryGroup.coe_integralScalar,
    (exists_unitary_integralAdeles_of_integralUnits z hz).choose_spec]

/-- Scalar matrices commute with all finite adelic unitary matrices, not just with the level. -/
theorem ofScalar_mem_center (z : integralUnits (𝓞 E) E) (hz) :
    (ofScalar (ι := ι) z hz : finiteAdelicUnitaryGroup E ι) ∈ Subgroup.center _ := by
  rw [Subgroup.mem_center_iff]
  intro g
  exact (finiteAdelicUnitaryGroup.commute_integralScalar
    (exists_unitary_integralAdeles_of_integralUnits z hz).choose g).symm.eq

/-- The component at `w` of a scalar matrix is the scalar matrix of the component at `w`. -/
@[simp] theorem proj_ofScalar (z : integralUnits (𝓞 E) E) (hz) (w : HeightOneSpectrum (𝓞 E)) :
    finiteAdelicUnitaryGroup.proj E ι w (ofScalar (ι := ι) z hz : finiteAdelicUnitaryGroup E ι) =
      GeneralLinearGroup.scalar ι (unitsProj E w z) := by
  rw [finiteAdelicUnitaryGroup.proj_eq_map, coe_ofScalar, GeneralLinearGroup.map_scalar]
  congr 1
  exact Units.ext (by simp)

/-- Reducing a norm-one integral scalar matrix at `w` gives the scalar matrix of the residue
unit at `w`. -/
@[simp] theorem residueProj_ofScalar (z : integralUnits (𝓞 E) E) (hz)
    (w : HeightOneSpectrum (𝓞 E)) :
    residueProj E ι w (ofScalar z hz) =
      GeneralLinearGroup.scalar ι (w.integralUnitsReduction z) := by
  let u : (w.adicCompletionIntegers E).unitGroup := ⟨unitsProj E w z, by
    apply (Valuation.mem_unitGroup_iff _ Valued.v _).2
    simpa only [coe_unitsProj_apply] using (mem_integralUnits_iff.mp z.property w)⟩
  -- The subtype `u` was constructed with `unitsProj E w z` as its underlying unit.
  have hu : unitsProj E w z = (u : (w.adicCompletion E)ˣ) := rfl
  rw [residueProj_apply, w.integralUnitsReduction_eq_of_unitsProj_eq z u hu]
  let u' := (w.adicCompletionIntegers E).unitGroupMulEquiv u
  have hproj : integralProj E ι w (ofScalar z hz) = GeneralLinearGroup.scalar ι u' := by
    rw [integralProj_eq_iff, proj_ofScalar, GeneralLinearGroup.map_scalar]
    apply congrArg (GeneralLinearGroup.scalar ι)
    apply Units.ext
    rw [Units.coe_map]
    -- The ring map in `integralProj_eq_iff` is the inclusion of the valuation ring.
    change _ = ((u' : w.adicCompletionIntegers E) : w.adicCompletion E)
    exact (congrArg Units.val hu).trans (ValuationSubring.coe_unitGroupMulEquiv_apply _ u).symm
  rw [hproj, GeneralLinearGroup.map_scalar]
  apply congrArg (GeneralLinearGroup.scalar ι)
  apply Units.ext
  rw [Units.coe_map, ValuationSubring.coe_unitGroupToResidueFieldUnits_apply]
  exact IsLocalRing.residue_def _

end TauCeti.integralAdelicUnitaryGroup
