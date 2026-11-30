/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Norm.Basic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.PadicModule
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.NumberTheory.Padics.Module
import TauCeti.RingTheory.DiscreteValuationRing.Norm

/-!
# Norms on principal units

The field norm preserves units congruent to one modulo the maximal ideal. Its restriction
is continuous and, in additive notation, is linear over the p-adic integers. These are the
transition maps of the principal-unit norm limit in a tower of local fields.
-/

public section

noncomputable section

open ValuativeRel IsLocalRing IsNonarchimedeanLocalField

namespace TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- The norm of a principal unit is a principal unit in every finite local-field extension. -/
theorem normUnits_mem_unitFiltration_one {x : Lˣ} (hx : x ∈ unitFiltration L 1) :
    Algebra.normUnits K x ∈ unitFiltration K 1 := by
  let u := unitFiltrationToIntegerUnits 1 (⟨x, hx⟩ : unitFiltration L 1)
  have hu : Units.map (Subring.subtype 𝒪[L] : 𝒪[L] →* L) u = x :=
    unitsMap_subtype_unitFiltrationToIntegerUnits 1 _
  have hres : residue 𝒪[L] (u : 𝒪[L]) = 1 :=
    (mem_unitFiltration_one_iff_residue_eq_one u).mp (hu.symm ▸ hx)
  have hnorm : Algebra.normUnits K x =
      Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) (Algebra.normUnits 𝒪[K] u) := by
    apply Units.ext
    rw [Algebra.coe_normUnits, Units.coe_map, MonoidHom.coe_ofClass, Subring.subtype_apply,
      Algebra.coe_normUnits, coe_norm_integerRing, ← hu, Units.coe_map]
    rfl
  rw [hnorm, mem_unitFiltration_one_iff_residue_eq_one, Algebra.coe_normUnits,
    IsDiscreteValuationRing.residue_norm, hres, map_one, one_pow]

variable (K L)

/-- The continuous field norm restricted to the principal units. -/
def principalUnitNorm : unitFiltration L 1 →ₜ* unitFiltration K 1 where
  toMonoidHom := ((Algebra.normUnits K).comp (unitFiltration L 1).subtype).codRestrict
    (unitFiltration K 1) fun x ↦ normUnits_mem_unitFiltration_one x.property
  continuous_toFun := ((continuous_normUnits K L).comp continuous_subtypeVal).subtype_mk _

/-- The restricted norm computes the ambient norm on field units. -/
@[simp]
theorem coe_principalUnitNorm_apply (x : unitFiltration L 1) :
    (principalUnitNorm K L x : Kˣ) = Algebra.normUnits K (x : Lˣ) :=
  (rfl)

/-- The norm from a field to itself is the identity on principal units. -/
@[simp]
theorem principalUnitNorm_self :
    principalUnitNorm K K = ContinuousMonoidHom.id (unitFiltration K 1) := by
  apply ContinuousMonoidHom.ext
  intro x
  apply Subtype.ext
  apply Units.ext
  simp [Algebra.norm_self]

section Tower

variable (M : Type*) [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [Algebra L M] [ValuativeExtension L M]
  [Algebra K M] [ValuativeExtension K M] [IsScalarTower K L M]

/-- The norm on principal units is transitive in a tower of local fields. -/
theorem principalUnitNorm_comp :
    (principalUnitNorm K L).comp (principalUnitNorm L M) = principalUnitNorm K M := by
  have := finite_of_valuativeExtension K L
  have := finite_of_valuativeExtension L M
  apply ContinuousMonoidHom.ext
  intro x
  apply Subtype.ext
  apply Units.ext
  simp [Algebra.norm_norm]

end Tower

variable (p : ℕ) [Fact p.Prime] [CharP 𝓀[K] p] [CharP 𝓀[L] p]

/-- Written additively, the principal-unit norm is a continuous linear map over the
p-adic integers. -/
def principalUnitNormLinear :
    Additive (unitFiltration L 1) →L[ℤ_[p]] Additive (unitFiltration K 1) :=
  (principalUnitNorm K L).toMonoidHom.toAdditive.toPadicIntLinearMap p
    (principalUnitNorm K L).continuous

/-- The linear norm computes the same principal-unit norm in multiplicative notation. -/
@[simp]
theorem toMul_principalUnitNormLinear_apply (x : Additive (unitFiltration L 1)) :
    (principalUnitNormLinear K L p x).toMul = principalUnitNorm K L x.toMul := by
  simp [principalUnitNormLinear]

/-- The linear norm from a field to itself is the identity. -/
@[simp]
theorem principalUnitNormLinear_self :
    principalUnitNormLinear K K p = ContinuousLinearMap.id ℤ_[p]
      (Additive (unitFiltration K 1)) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Additive.toMul.injective
  simp

/-- The continuous linear norms compose along a local-field tower. -/
theorem principalUnitNormLinear_comp (M : Type*) [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [Algebra L M] [ValuativeExtension L M]
    [Algebra K M] [ValuativeExtension K M] [IsScalarTower K L M] [CharP 𝓀[M] p] :
    (principalUnitNormLinear K L p).comp (principalUnitNormLinear L M p) =
      principalUnitNormLinear K M p := by
  apply ContinuousLinearMap.ext
  intro x
  apply Additive.toMul.injective
  simpa only [ContinuousLinearMap.comp_apply, toMul_principalUnitNormLinear_apply,
    ContinuousMonoidHom.coe_comp, Function.comp_apply] using
    DFunLike.congr_fun (principalUnitNorm_comp K L M) x.toMul

end TauCeti
