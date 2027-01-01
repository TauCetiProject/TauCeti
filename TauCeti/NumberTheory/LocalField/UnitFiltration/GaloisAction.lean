/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.GaloisAction
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.PadicModule
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.RepresentationTheory.Rep.Basic
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.NumberTheory.Padics.Module

/-!
# The Galois action on the unit filtration

Every automorphism of a finite extension of a nonarchimedean local field preserves its valuation.
It therefore preserves every step of the unit filtration. This gives an action on each filtered
unit group, compatible with its inclusion in the units of the field.

The stability is stated both elementwise and as equality of the image subgroup. The elementwise
form installs the restricted action on `unitFiltration L i`; the image form is convenient when
passing to successive quotients in ramification theory.

On the principal units `U¹(L)` the restriction of an automorphism is moreover continuous. Written
additively it is therefore a continuous `ℤ_[p]`-linear map, where `p` is the residue
characteristic, and these maps form a continuous representation of `L ≃ₐ[K] L` on `U¹(L)`.

## Main definitions

* `TauCeti.principalUnitGaloisRep F L p`: the continuous `ℤ_[p]`-representation of
  `L ≃ₐ[F] L` on the additive group of principal units of `L`.

## Main results

* `AlgEquiv.unitsMap_mem_unitFiltration_iff`: membership in `U(L,i)` is invariant under an
  extension automorphism.
* `AlgEquiv.smul_unitFiltration`: an extension automorphism maps `U(L,i)` onto itself.
* `AlgEquiv.coe_smul_unitFiltration`: the restricted action agrees with the action on `Lˣ`.
* `AlgEquiv.val_coe_smul_unitFiltration`: the restricted action agrees with applying the
  automorphism on `L`.
* `AlgEquiv.coe_unitFiltrationToIntegerUnits_smul`: reading a filtered unit in `𝒪[L]ˣ` commutes
  with the action.
* `TauCeti.toMul_principalUnitGaloisRep_apply`: the continuous representation on principal units
  agrees with the action on the unit filtration.

## References

* J.-P. Serre, *Local Fields*, Chapter II, §2 and Chapter IV, §2.
-/

public section
noncomputable section

open ValuativeRel
open scoped Pointwise

namespace AlgEquiv

open TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Module.Finite K L]

/-- Membership in the unit filtration is invariant under every automorphism of a finite extension
of a nonarchimedean local field. The action of `σ` on `Lˣ` is `Units.map σ`, so this is also the
statement that `σ • x ∈ unitFiltration L i ↔ x ∈ unitFiltration L i`. -/
@[simp]
theorem unitsMap_mem_unitFiltration_iff (σ : L ≃ₐ[K] L) {i : ℕ} {x : Lˣ} :
    Units.map (σ : L →* L) x ∈ unitFiltration L i ↔ x ∈ unitFiltration L i := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[L])
  have hsub : valuation L (σ (x : L) - 1) = valuation L ((x : L) - 1) := by
    simpa only [map_sub, map_one] using σ.valuation_eq ((x : L) - 1)
  rw [mem_unitFiltration_iff_valuation_le hπ, mem_unitFiltration_iff_valuation_le hπ]
  simp only [Units.coe_map, MonoidHom.coe_ofClass]
  rw [σ.valuation_eq, hsub]

omit [Module.Finite K L] in
/-- Every automorphism of a finite extension of a nonarchimedean local field maps each step of
the unit filtration onto itself. -/
@[simp]
theorem smul_unitFiltration (σ : L ≃ₐ[K] L) (i : ℕ) :
    σ • unitFiltration L i = unitFiltration L i := by
  have := finite_of_valuativeExtension K L
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_units_def,
    unitsMap_mem_unitFiltration_iff]

end AlgEquiv

namespace TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Module.Finite K L]

/-- The action of extension automorphisms on `Lˣ` restricts to every step `U(L,i)` of the unit
filtration. -/
noncomputable instance unitFiltrationMulDistribMulAction (i : ℕ) :
    MulDistribMulAction (L ≃ₐ[K] L) (unitFiltration L i) := by
  letI : SMul (L ≃ₐ[K] L) (unitFiltration L i) :=
    ⟨fun σ x ↦ ⟨σ • (x : Lˣ), by
      simpa only [AlgEquiv.smul_units_def] using
        (AlgEquiv.unitsMap_mem_unitFiltration_iff σ).2 x.property⟩⟩
  exact Subtype.coe_injective.mulDistribMulAction (unitFiltration L i).subtype fun _ _ ↦ rfl

end TauCeti

namespace AlgEquiv

open TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Module.Finite K L]

/-- The action on a step of the unit filtration agrees with the ambient action on `Lˣ`. -/
@[simp]
theorem coe_smul_unitFiltration (σ : L ≃ₐ[K] L) {i : ℕ} (x : unitFiltration L i) :
    ((σ • x : unitFiltration L i) : Lˣ) = σ • (x : Lˣ) :=
  (rfl)

/-- The value in `L` of the action on a step of the unit filtration is obtained by applying the
automorphism. -/
theorem val_coe_smul_unitFiltration (σ : L ≃ₐ[K] L) {i : ℕ} (x : unitFiltration L i) :
    (((σ • x : unitFiltration L i) : Lˣ) : L) = σ ((x : Lˣ) : L) :=
  (rfl)

/-- Reading a filtered unit as a unit of the integer ring commutes with the action: the integer
of `σ • x` is `σ` applied to the integer of `x`. -/
@[simp]
theorem coe_unitFiltrationToIntegerUnits_smul (σ : L ≃ₐ[K] L) {i : ℕ} (x : unitFiltration L i) :
    ((unitFiltrationToIntegerUnits i (σ • x) : 𝒪[L]ˣ) : 𝒪[L]) =
      σ • ((unitFiltrationToIntegerUnits i x : 𝒪[L]ˣ) : 𝒪[L]) :=
  Subtype.ext (by
    rw [coe_unitFiltrationToIntegerUnits, coe_smul_integerRing, coe_unitFiltrationToIntegerUnits,
      val_coe_smul_unitFiltration])

end AlgEquiv

namespace TauCeti

open CategoryTheory

universe u

variable (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]

/-- Inclusion of the valuation-zero units in the multiplicative group, as a morphism of
integral Galois representations. -/
def unitFiltrationZeroIncl :
    Rep.ofMulDistribMulAction (L ≃ₐ[K] L) (unitFiltration L 0) ⟶
      Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (unitFiltration L 0).subtype.toAdditive.toIntLinearMap fun σ x ↦
      congrArg Additive.ofMul (AlgEquiv.coe_smul_unitFiltration σ x.toMul)

/-- The inclusion is the subgroup inclusion, written additively. -/
@[simp]
theorem unitFiltrationZeroIncl_apply (x : Additive (unitFiltration L 0)) :
    (unitFiltrationZeroIncl K L).hom x = Additive.ofMul (x.toMul : Lˣ) := (rfl)

/-- The inclusion of the valuation-zero units in the multiplicative group is injective. -/
theorem unitFiltrationZeroIncl_injective : Function.Injective (unitFiltrationZeroIncl K L).hom :=
  fun _ _ h ↦ Additive.toMul.injective (Subtype.ext (congrArg Additive.toMul h))

end TauCeti

namespace TauCeti

section PrincipalUnitGaloisRep

variable (F L : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]

variable {F L} in
/-- An automorphism of `L` over `F` restricted to the principal units, as a continuous monoid
endomorphism. -/
private def principalUnitAut (σ : L ≃ₐ[F] L) : unitFiltration L 1 →ₜ* unitFiltration L 1 :=
  have := finite_of_valuativeExtension F L
  { toMonoidHom := ((Units.map (σ : L →* L)).comp (unitFiltration L 1).subtype).codRestrict
      (unitFiltration L 1) fun x ↦ (AlgEquiv.unitsMap_mem_unitFiltration_iff σ).2 x.property
    continuous_toFun := ((Continuous.units_map _ σ.continuous_of_valuativeExtension).comp
      continuous_subtypeVal).subtype_mk _ }

variable {F L} in
private theorem coe_principalUnitAut_apply (σ : L ≃ₐ[F] L) (x : unitFiltration L 1) :
    (principalUnitAut σ x : Lˣ) = Units.map (σ : L →* L) x :=
  (rfl)

variable (p : ℕ) [Fact p.Prime] [CharP 𝓀[L] p]

/-- The Galois action on principal units. An automorphism `σ` of `L` over `F` acts on the
additive group of principal units of `L` by the continuous `ℤ_[p]`-linear map `x ↦ σ x`. -/
def principalUnitGaloisRep :
    ContRepresentation ℤ_[p] (L ≃ₐ[F] L) (Additive (unitFiltration L 1)) :=
  .ofMonoidHom
    { toFun σ := (principalUnitAut σ).toMonoidHom.toAdditive.toPadicIntLinearMap p
        (principalUnitAut σ).continuous
      map_one' := ContinuousLinearMap.ext fun x ↦ Additive.toMul.injective <| Subtype.ext <|
        Units.ext <| by simp [coe_principalUnitAut_apply]
      map_mul' σ τ := ContinuousLinearMap.ext fun x ↦ Additive.toMul.injective <| Subtype.ext <|
        Units.ext <| by simp [coe_principalUnitAut_apply] }

variable {F L p}

/-- In multiplicative notation, the Galois action on a principal unit is `Units.map σ`. -/
@[simp]
theorem coe_toMul_principalUnitGaloisRep_apply (σ : L ≃ₐ[F] L)
    (x : Additive (unitFiltration L 1)) :
    ((principalUnitGaloisRep F L p σ x).toMul : Lˣ) = Units.map (σ : L →* L) x.toMul := by
  simp [principalUnitGaloisRep, ← ContRepresentation.toMonoidHom_apply,
    coe_principalUnitAut_apply]

/-- The value in `L` of the Galois action on a principal unit is obtained by applying the
automorphism. -/
theorem val_coe_toMul_principalUnitGaloisRep_apply (σ : L ≃ₐ[F] L)
    (x : Additive (unitFiltration L 1)) :
    (((principalUnitGaloisRep F L p σ x).toMul : Lˣ) : L) = σ ((x.toMul : Lˣ) : L) := by
  simp

/-- The Galois action on principal units is the restriction of the action of `L ≃ₐ[F] L` on the
unit filtration, written additively. -/
theorem toMul_principalUnitGaloisRep_apply [Module.Finite F L] (σ : L ≃ₐ[F] L)
    (x : Additive (unitFiltration L 1)) :
    (principalUnitGaloisRep F L p σ x).toMul = σ • x.toMul :=
  Subtype.ext (by simp [AlgEquiv.smul_units_def])

end PrincipalUnitGaloisRep

end TauCeti
