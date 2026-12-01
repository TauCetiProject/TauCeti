/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup

/-!
# Integral scalar matrices in the finite adelic unitary group

A norm-one integral finite idele gives a central integral unitary matrix. Projection and
reduction of this matrix are scalar matrices of the respective local components. This lets
one read the periods of scalar translations modulo a level through local residue units.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open scoped NumberField.AdeleRing

namespace TauCeti.integralAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The scalar matrix of a norm-one integral finite idele, viewed in the integral unitary group. -/
def ofScalar (z : integralUnits (𝓞 E) E) (hz : (z : (𝔸ᶠ[E])ˣ) ∈ unitary ((𝔸ᶠ[E])ˣ)) :
    integralAdelicUnitaryGroup E ι := by
  let u := unitarySubgroupUnitsEquiv ⟨z.val, hz⟩
  let g := unitaryGroupOf.scalarHom (1 : Matrix ι ι 𝔸ᶠ[E]) u
  have hg : GeneralLinearGroup.scalar ι z.val ∈ finiteAdelicUnitaryGroup E ι := by
    have he : (g : GL ι 𝔸ᶠ[E]) = GeneralLinearGroup.scalar ι z.val :=
      GeneralLinearGroup.ext fun i j ↦ by
        simp only [g, u, unitaryGroupOf.val_scalarHom, GeneralLinearGroup.coe_scalar,
          unitarySubgroupUnitsEquiv_apply_coe]
    have hU : (g : GL ι 𝔸ᶠ[E]) ∈ unitarySubgroup (GL ι 𝔸ᶠ[E]) :=
      unitaryGroupOf_one.le g.property
    exact he ▸ hU
  refine ⟨⟨GeneralLinearGroup.scalar ι z.val, hg⟩, mem_integralAdelicUnitaryGroup_iff.2 ?_⟩
  intro i j
  have hval := (mem_integralUnits_iff_val_mem_and_inv_mem.mp z.property).1
  by_cases hij : i = j
  · simpa [GeneralLinearGroup.coe_scalar, Matrix.scalar, hij] using hval
  · simp [GeneralLinearGroup.coe_scalar, Matrix.scalar, hij]

/-- The underlying invertible matrix of `ofScalar` is the scalar matrix of the idele. -/
@[simp] theorem coe_ofScalar (z : integralUnits (𝓞 E) E) (hz) :
    ((ofScalar (ι := ι) z hz : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
      GeneralLinearGroup.scalar ι z.val := (rfl)

/-- Scalar matrices commute with all finite adelic unitary matrices, not just with the level. -/
theorem ofScalar_mem_center (z : integralUnits (𝓞 E) E) (hz) :
    (ofScalar (ι := ι) z hz : finiteAdelicUnitaryGroup E ι) ∈ Subgroup.center _ := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  exact (GeneralLinearGroup.scalar_commute z.val (g : GL ι 𝔸ᶠ[E])).symm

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
    change _ = ((u' : w.adicCompletionIntegers E) : w.adicCompletion E)
    exact (congrArg Units.val hu).trans (ValuationSubring.coe_unitGroupMulEquiv_apply _ u).symm
  rw [hproj, GeneralLinearGroup.map_scalar]
  apply congrArg (GeneralLinearGroup.scalar ι)
  apply Units.ext
  rw [Units.coe_map, ValuationSubring.coe_unitGroupToResidueFieldUnits_apply]
  exact IsLocalRing.residue_def _

end TauCeti.integralAdelicUnitaryGroup
