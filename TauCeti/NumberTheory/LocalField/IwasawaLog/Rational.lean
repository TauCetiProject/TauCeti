/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.IwasawaLog.Basic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Completion
import TauCeti.NumberTheory.Padics.ContinuousMapLattice
import TauCeti.NumberTheory.Padics.FractionField
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Torsion

/-!
# Base change of the Iwasawa logarithm on local units

The Iwasawa logarithm becomes a linear equivalence after extending scalars from `ℤ_[p]` to
`ℚ_[p]`. The denominator argument uses the open range of the principal-unit logarithm and
`TauCeti.exists_padicInt_pow_smul_mem`. The comparison with the completed integral units uses
`TauCeti.principalUnitsEquivMaximalProPQuotient`, whose inverse is the principal component of
the Teichmüller splitting.

## Main results

* `TauCeti.principalUnitIwasawaLogBaseChangeEquiv` is the base-changed principal-unit logarithm.
* `TauCeti.integralUnitIwasawaLogBaseChangeEquiv` is the corresponding equivalence on completed
  integral units.
-/

public section

open ValuativeRel Multiplicative
open scoped TensorProduct

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]

/-- The linear logarithm on principal units realizes the passage from `ℤ_[p]` to `ℚ_[p]`.
Every vector of the field has a nonzero integral multiple in the image, and equality of
logarithms is equality up to torsion. -/
theorem isBaseChange_principalUnitIwasawaLog :
    let _ := charP_residueField K p
    let _ := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
    let _ : IsScalarTower ℤ_[p] ℚ_[p] K := IsScalarTower.of_compHom ℤ_[p] ℚ_[p] K
    IsBaseChange ℚ_[p] (principalUnitIwasawaLog K p) := by
  have := charP_residueField K p
  let _ := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
  have : IsScalarTower ℤ_[p] ℚ_[p] K := IsScalarTower.of_compHom ℤ_[p] ℚ_[p] K
  refine (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ_[p]) ℚ_[p] _).mp ⟨?_, ?_, ?_⟩
  · exact (isLocalizedModule_id K ℚ_[p] (S := nonZeroDivisors ℤ_[p])).map_units
  · intro z
    let _ := padicNormedField K p
    let _ := padicNormedAlgebra K p
    obtain ⟨n, v, hv⟩ :=
      exists_padicInt_pow_smul_mem (isOpen_range_principalUnitIwasawaLog (K := K) p) z
    have hp : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    let s : nonZeroDivisors ℤ_[p] :=
      ⟨(p : ℤ_[p]) ^ n, mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ hp)⟩
    exact ⟨⟨v, s⟩, hv.symm⟩
  · intro v w h
    let u := (v - w).toMul
    have hu : finiteExtensionIwasawaLog K p ((u : Kˣ) : K) = 0 := by
      rw [← principalUnitIwasawaLog_apply K p (v - w), map_sub, h, sub_self]
    have hfin := (finiteExtensionIwasawaLog_eq_zero_iff p
      (unitFiltration_antitone (Nat.zero_le 1) u.property)).mp hu
    have ht : u ∈ CommGroup.torsion (unitFiltration K 1) :=
      (CommGroup.mem_torsion _).mpr (Submonoid.isOfFinOrder_coe.mp hfin)
    have hmodule := ((isProP_unitFiltration_succ p 0).mem_torsion_module_iff (v - w)).mpr ht
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff (v - w)).mp hmodule
    rw [Submonoid.smul_def, smul_sub] at ha
    exact ⟨a, sub_eq_zero.mp ha⟩

variable (K) in
/-- The rationalized logarithm identifies the scalar extension of the principal units with
the additive local field. -/
noncomputable def principalUnitIwasawaLogBaseChangeEquiv :
    letI := charP_residueField K p
    ℚ_[p] ⊗[ℤ_[p]] Additive (unitFiltration K 1) ≃ₗ[ℚ_[p]] K :=
  letI := charP_residueField K p
  letI : Module ℤ_[p] K := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
  haveI : IsScalarTower ℤ_[p] ℚ_[p] K := IsScalarTower.of_compHom ℤ_[p] ℚ_[p] K
  (isBaseChange_principalUnitIwasawaLog (K := K) p).equiv

variable (K) in
/-- The rationalized logarithm on pure tensors is scalar multiplication of the logarithm. -/
@[simp]
theorem principalUnitIwasawaLogBaseChangeEquiv_tmul (a : ℚ_[p])
    (u : Additive (unitFiltration K 1)) :
    let _ := charP_residueField K p
    principalUnitIwasawaLogBaseChangeEquiv K p (a ⊗ₜ[ℤ_[p]] u) =
      a • finiteExtensionIwasawaLog K p ((u.toMul : Kˣ) : K) := by
  have := charP_residueField K p
  let _ := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
  have : IsScalarTower ℤ_[p] ℚ_[p] K := IsScalarTower.of_compHom ℤ_[p] ℚ_[p] K
  rw [principalUnitIwasawaLogBaseChangeEquiv, IsBaseChange.equiv_tmul,
    principalUnitIwasawaLog_apply]

private noncomputable def completedUnitsLinearEquiv (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [CharP 𝓀[K] p] :
    letI := IsProP.module (p := p) (A := maximalProPQuotient p (unitFiltration K 0))
      isProP_maximalProPQuotient
    Additive (maximalProPQuotient p (unitFiltration K 0)) ≃ₗ[ℤ_[p]]
      Additive (unitFiltration K 1) := by
  letI := IsProP.module (p := p) (A := maximalProPQuotient p (unitFiltration K 0))
    isProP_maximalProPQuotient
  haveI := IsProP.continuousSMul_module (p := p) (A := maximalProPQuotient p (unitFiltration K 0))
    isProP_maximalProPQuotient
  let e := (principalUnitsEquivMaximalProPQuotient K p).symm
  let a := e.toMulEquiv.toAdditive
  have ha : Continuous a :=
    (continuous_ofMul.comp (e.continuous.comp continuous_toMul)).congr (fun _ ↦ rfl)
  have haInv : Continuous a.symm :=
    (continuous_ofMul.comp (e.symm.continuous.comp continuous_toMul)).congr (fun _ ↦ rfl)
  exact (a.toPadicIntLinearEquiv p ha haInv).toLinearEquiv

omit [FinitePadicExtension K p] in
private theorem completedUnitsLinearEquiv_apply [CharP 𝓀[K] p]
    (x : maximalProPQuotient p (unitFiltration K 0)) :
    completedUnitsLinearEquiv K p (Additive.ofMul x) =
      Additive.ofMul ((principalUnitsEquivMaximalProPQuotient K p).symm x) := by
  let _ := IsProP.module (p := p) (A := maximalProPQuotient p (unitFiltration K 0))
    isProP_maximalProPQuotient
  have := IsProP.continuousSMul_module (p := p) (A := maximalProPQuotient p (unitFiltration K 0))
    isProP_maximalProPQuotient
  simp only [completedUnitsLinearEquiv, ContinuousLinearEquiv.coe_toLinearEquiv,
    AddEquiv.coe_toPadicIntLinearEquiv, MulEquiv.toAdditive_apply_apply, toMul_ofMul]
  rfl

variable (K) in
/-- The pro-`p` completion of the integral units, tensored with `ℚ_[p]`, is identified with the
field by the Iwasawa logarithm. The inverse of the canonical comparison with principal units
provides the representative used by the logarithm. -/
noncomputable def integralUnitIwasawaLogBaseChangeEquiv :
    letI := IsProP.module (p := p) (A := maximalProPQuotient p (unitFiltration K 0))
      isProP_maximalProPQuotient
    ℚ_[p] ⊗[ℤ_[p]] Additive (maximalProPQuotient p (unitFiltration K 0)) ≃ₗ[ℚ_[p]] K := by
  letI := charP_residueField K p
  letI := IsProP.module (p := p) (A := maximalProPQuotient p (unitFiltration K 0))
    isProP_maximalProPQuotient
  exact ((completedUnitsLinearEquiv K p).baseChange ℤ_[p] ℚ_[p] _ _).trans
    (principalUnitIwasawaLogBaseChangeEquiv K p)

variable (K) in
/-- The rationalized logarithm of the class of an integral unit is its original logarithm,
extended `ℚ_[p]`-linearly. -/
theorem integralUnitIwasawaLogBaseChangeEquiv_tmul_mk
    (a : ℚ_[p]) (u : unitFiltration K 0) :
    let _ := IsProP.module (p := p) (A := maximalProPQuotient p (unitFiltration K 0))
      isProP_maximalProPQuotient
    integralUnitIwasawaLogBaseChangeEquiv K p
      (a ⊗ₜ[ℤ_[p]] Additive.ofMul (QuotientGroup.mk u)) =
      a • finiteExtensionIwasawaLog K p ((u : Kˣ) : K) := by
  have := charP_residueField K p
  let _ := IsProP.module (p := p) (A := maximalProPQuotient p (unitFiltration K 0))
      isProP_maximalProPQuotient
  simp only [integralUnitIwasawaLogBaseChangeEquiv, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, principalUnitIwasawaLogBaseChangeEquiv_tmul,
    completedUnitsLinearEquiv_apply, toMul_ofMul,
    principalUnitsEquivMaximalProPQuotient_symm_mk, finiteExtensionIwasawaLog_principalComponent]

end TauCeti
