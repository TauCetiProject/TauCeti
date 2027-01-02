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

The scalar matrix of a norm-one finite adele lies in the finite adelic unitary group and commutes
with it; that of a norm-one integral adele lies in the integral subgroup.

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.scalar`: the scalar matrix `z · 1` of a norm-one finite adele.
* `TauCeti.finiteAdelicUnitaryGroup.integralScalar`: the scalar matrix of a norm-one integral
  adele.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.commute_scalar`,
  `TauCeti.finiteAdelicUnitaryGroup.scalar_mem_centralizer`: scalar matrices are central.
* `TauCeti.adelicUnitaryGroup.commute_ofFinite_scalar`: scalar matrices at the finite places are
  central in the adelic unitary group `G(s)`.
* `TauCeti.finiteAdelicUnitaryGroup.integralScalar_eq_scalar`: integral scalar matrices are the
  scalar matrices of integral adeles.
* `TauCeti.finiteAdelicUnitaryGroup.integralScalar_mem_integralAdelicUnitaryGroup`,
  `TauCeti.finiteAdelicUnitaryGroup.commute_integralScalar`: integral scalar matrices are integral
  and central.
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

/-- Send a norm-one finite adele `z` to the scalar matrix `z · 1` in the finite adelic unitary
group. -/
noncomputable def finiteAdelicUnitaryGroup.scalar : unitary 𝔸ᶠ[E] →* finiteAdelicUnitaryGroup E ι :=
  unitarySubgroupUnitsEquiv.symm.toMonoidHom.comp (UnitaryGroup.scalarHom ι _)

variable {E ι}

/-- As an invertible matrix, `scalar z` is the scalar matrix of `z`. -/
@[simp] theorem finiteAdelicUnitaryGroup.coe_scalar (z : unitary 𝔸ᶠ[E]) :
    (scalar E ι z : GL ι 𝔸ᶠ[E]) = GeneralLinearGroup.scalar ι (Unitary.toUnits z) := by
  apply Units.ext
  simp [scalar, UnitaryGroup.coe_scalarHom]

/-- A norm-one scalar commutes with every finite adelic unitary matrix. -/
theorem finiteAdelicUnitaryGroup.commute_scalar (z : unitary 𝔸ᶠ[E])
    (g : finiteAdelicUnitaryGroup E ι) : Commute (scalar E ι z) g := by
  rw [commute_iff_eq]
  apply Subtype.ext
  simp only [Subgroup.coe_mul, coe_scalar]
  exact GeneralLinearGroup.scalar_commute _ _

/-- A norm-one scalar lies in the centralizer of every subgroup of the finite adelic unitary
group. -/
theorem finiteAdelicUnitaryGroup.scalar_mem_centralizer (z : unitary 𝔸ᶠ[E])
    (K : Subgroup (finiteAdelicUnitaryGroup E ι)) :
    scalar E ι z ∈ Subgroup.centralizer (K : Set (finiteAdelicUnitaryGroup E ι)) :=
  Subgroup.mem_centralizer_iff.2 fun g _ ↦ (commute_scalar z g).symm.eq

/-- A norm-one finite scalar, embedded in `G(s)` as `(1, z)`, commutes with every element of
`G(s)`. -/
theorem adelicUnitaryGroup.commute_ofFinite_scalar {s : ι → ℤˣ} (z : unitary 𝔸ᶠ[E])
    (g : adelicUnitaryGroup E s) :
    Commute (adelicUnitaryGroup.ofFinite E s (finiteAdelicUnitaryGroup.scalar E ι z)) g := by
  rw [commute_iff_eq]
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [Subgroup.coe_mul, Subgroup.coe_mul, adelicUnitaryGroup.coe_ofFinite, Prod.fst_mul,
      Prod.fst_mul, one_mul, mul_one]
  · rw [Subgroup.coe_mul, Subgroup.coe_mul, adelicUnitaryGroup.coe_ofFinite, Prod.snd_mul,
      Prod.snd_mul, finiteAdelicUnitaryGroup.coe_scalar]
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

/-- The integral scalar matrix of `z` is the scalar matrix of the finite adele `z`. -/
theorem finiteAdelicUnitaryGroup.integralScalar_eq_scalar
    (z : unitary (integralAdeles (𝓞 E) E)) :
    integralScalar E ι z = scalar E ι (Unitary.map
      ⟨((integralAdeles (𝓞 E) E).val.toRingHom : _ →* 𝔸ᶠ[E]), coe_star_integralAdeles⟩ z) := by
  apply Subtype.ext
  rw [coe_integralScalar, coe_scalar]
  -- both scalars are the image of `z` in the finite adeles
  exact congrArg _ (Units.ext (by simp))

/-- An integral norm-one scalar commutes with every finite adelic unitary matrix. -/
theorem finiteAdelicUnitaryGroup.commute_integralScalar
    (z : unitary (integralAdeles (𝓞 E) E)) (g : finiteAdelicUnitaryGroup E ι) :
    Commute (integralScalar E ι z) g :=
  integralScalar_eq_scalar (ι := ι) z ▸ commute_scalar _ g

end TauCeti
