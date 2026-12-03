/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.MappingCone.Homotopy
public import TauCeti.Analysis.CStarAlgebra.Homotopy.KTheory
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Prod
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Prod

/-!
# `K`-theory of mapping cones

For a `⋆`-homomorphism `φ : A →⋆ₙₐ[ℂ] B` of C⋆-algebras, the mapping cone
`C_φ = TauCeti.CStarMappingCone φ` sits in the extension `0 → SB → C_φ → A → 0`. This file
records the `K`-theoretic consequences of the homotopy theory of mapping cones:

* homotopic maps have isomorphic mapping-cone `K`-groups: a homotopy `Φ` from `φ₀` to `φ₁`
  induces `K₀(C_φ₀) ≃+ K₀(C_φ₁)` and `K₁(C_φ₀) ≃* K₁(C_φ₁)` through the homotopy equivalence
  `CStarMappingCone.homotopyEquiv Φ`;
* the mapping cone of the identity is contractible, so `K₀(C_id) = 0` and `K₁(C_id) = 0`;
* the mapping cone of the zero map splits, `K₀(C_0) ≃+ K₀(A) × K₀(SB)` and
  `K₁(C_0) ≃* K₁(A) × K₁(SB)`, and hence the same holds for every `φ` homotopic to zero;
* the composite `SB → C_φ → A` of the extension maps induces zero on `K`-theory.

These are the first `K`-theoretic properties of the cone and mapping-cone sequences of the
operator `K`-theory roadmap (§2.3, Blackadar, *K-Theory for Operator Algebras*, Theorem 8.2.2 and
Corollary 8.2.3).

## Main declarations

* `TauCeti.CStarMappingCone.unitizationKZeroEquivOfHomotopy`,
  `unitizationKOneEquivOfHomotopy`: `K₀` and `K₁` of mapping cones of homotopic maps agree.
* `TauCeti.CStarMappingCone.subsingleton_unitizationKZero_id`, `subsingleton_unitizationKOne_id`:
  `K₀(C_id) = 0` and `K₁(C_id) = 0`.
* `TauCeti.CStarMappingCone.zeroUnitizationKZeroEquiv`, `zeroUnitizationKOneEquiv`:
  `K_i(C_0) ≅ K_i(A) × K_i(SB)`.
* `TauCeti.CStarMappingCone.unitizationKZeroEquivProdOfHomotopic`,
  `unitizationKOneEquivProdOfHomotopic`: the same for `φ` homotopic to zero.
* `TauCeti.CStarMappingCone.unitizationKZero_map_fstHom_comp_map_inr`,
  `unitizationKOne_map_fstHom_comp_map_inr`: `SB → C_φ → A` induces zero.
-/

public section

noncomputable section

namespace TauCeti

namespace CStarMappingCone

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

section Homotopy

variable {φ₀ φ₁ : A →⋆ₙₐ[ℂ] B}

/-- A homotopy from `φ₀` to `φ₁` induces an isomorphism `K₀(C_φ₀) ≃+ K₀(C_φ₁)` of the `K₀`-groups
of the mapping cones. -/
def unitizationKZeroEquivOfHomotopy (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    UnitizationKZero ℂ (CStarMappingCone φ₀) ≃+ UnitizationKZero ℂ (CStarMappingCone φ₁) :=
  (homotopyEquiv Φ).unitizationKZeroEquiv

@[simp]
theorem unitizationKZeroEquivOfHomotopy_apply (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁)
    (x : UnitizationKZero ℂ (CStarMappingCone φ₀)) :
    unitizationKZeroEquivOfHomotopy Φ x =
      UnitizationKZero.map ((evalOneMap Φ).comp (inclZeroMap Φ)) x := by
  simp [unitizationKZeroEquivOfHomotopy]

/-- A homotopy from `φ₀` to `φ₁` induces an isomorphism `K₁(C_φ₀) ≃* K₁(C_φ₁)` of the `K₁`-groups
of the mapping cones. -/
def unitizationKOneEquivOfHomotopy (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    UnitizationKOne ℂ (CStarMappingCone φ₀) ≃* UnitizationKOne ℂ (CStarMappingCone φ₁) :=
  (homotopyEquiv Φ).unitizationKOneEquiv

@[simp]
theorem unitizationKOneEquivOfHomotopy_apply (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁)
    (x : UnitizationKOne ℂ (CStarMappingCone φ₀)) :
    unitizationKOneEquivOfHomotopy Φ x =
      UnitizationKOne.map ((evalOneMap Φ).comp (inclZeroMap Φ)) x := by
  simp [unitizationKOneEquivOfHomotopy]

/-- Homotopic maps have isomorphic mapping-cone `K₀`-groups. -/
theorem nonempty_unitizationKZeroEquiv_of_homotopic (h : φ₀.Homotopic φ₁) :
    Nonempty (UnitizationKZero ℂ (CStarMappingCone φ₀) ≃+
      UnitizationKZero ℂ (CStarMappingCone φ₁)) :=
  h.elim fun Φ ↦ ⟨unitizationKZeroEquivOfHomotopy Φ⟩

/-- Homotopic maps have isomorphic mapping-cone `K₁`-groups. -/
theorem nonempty_unitizationKOneEquiv_of_homotopic (h : φ₀.Homotopic φ₁) :
    Nonempty (UnitizationKOne ℂ (CStarMappingCone φ₀) ≃*
      UnitizationKOne ℂ (CStarMappingCone φ₁)) :=
  h.elim fun Φ ↦ ⟨unitizationKOneEquivOfHomotopy Φ⟩

end Homotopy

section Identity

variable (A)

/-- **`K₀` of the mapping cone of the identity vanishes**, since `C_id ≅ CStarCone A` is
contractible. -/
instance subsingleton_unitizationKZero_id :
    Subsingleton (UnitizationKZero ℂ (CStarMappingCone (.id ℂ A))) :=
  (isContractibleCStarAlgebra_id A).subsingleton_unitizationKZero

/-- **`K₁` of the mapping cone of the identity vanishes**, since `C_id ≅ CStarCone A` is
contractible. -/
instance subsingleton_unitizationKOne_id :
    Subsingleton (UnitizationKOne ℂ (CStarMappingCone (.id ℂ A))) :=
  (isContractibleCStarAlgebra_id A).subsingleton_unitizationKOne

end Identity

section Zero

variable (A B)

/-- **`K₀` of the mapping cone of the zero map**: `K₀(C_0) ≃+ K₀(A) × K₀(SB)`, through the
splitting `C_0 ≃⋆ₐ A × SB`. -/
def zeroUnitizationKZeroEquiv :
    UnitizationKZero ℂ (CStarMappingCone (0 : A →⋆ₙₐ[ℂ] B)) ≃+
      UnitizationKZero ℂ A × UnitizationKZero ℂ (CStarSuspension B) :=
  (zeroEquivProd A B).toStarHomotopyEquiv.unitizationKZeroEquiv.trans
    UnitizationKZero.prodFstSndEquiv

@[simp]
theorem zeroUnitizationKZeroEquiv_apply
    (x : UnitizationKZero ℂ (CStarMappingCone (0 : A →⋆ₙₐ[ℂ] B))) :
    zeroUnitizationKZeroEquiv A B x =
      UnitizationKZero.prodFstSndEquiv
        (UnitizationKZero.map (zeroEquivProd A B).toNonUnitalStarAlgHom x) := by
  simp [zeroUnitizationKZeroEquiv]

/-- **`K₁` of the mapping cone of the zero map**: `K₁(C_0) ≃* K₁(A) × K₁(SB)`, through the
splitting `C_0 ≃⋆ₐ A × SB`. -/
def zeroUnitizationKOneEquiv :
    UnitizationKOne ℂ (CStarMappingCone (0 : A →⋆ₙₐ[ℂ] B)) ≃*
      UnitizationKOne ℂ A × UnitizationKOne ℂ (CStarSuspension B) :=
  (zeroEquivProd A B).toStarHomotopyEquiv.unitizationKOneEquiv.trans UnitizationKOne.prodEquiv

@[simp]
theorem zeroUnitizationKOneEquiv_apply
    (x : UnitizationKOne ℂ (CStarMappingCone (0 : A →⋆ₙₐ[ℂ] B))) :
    zeroUnitizationKOneEquiv A B x =
      UnitizationKOne.prodEquiv
        (UnitizationKOne.map (zeroEquivProd A B).toNonUnitalStarAlgHom x) := by
  simp [zeroUnitizationKOneEquiv]

variable {A B}

/-- If `φ` is homotopic to zero, then `K₀(C_φ) ≅ K₀(A) × K₀(SB)`. -/
theorem nonempty_unitizationKZeroEquiv_prod_of_homotopic_zero {φ : A →⋆ₙₐ[ℂ] B}
    (h : φ.Homotopic 0) :
    Nonempty (UnitizationKZero ℂ (CStarMappingCone φ) ≃+
      UnitizationKZero ℂ A × UnitizationKZero ℂ (CStarSuspension B)) :=
  (nonempty_unitizationKZeroEquiv_of_homotopic h).map
    fun e ↦ e.trans (zeroUnitizationKZeroEquiv A B)

/-- If `φ` is homotopic to zero, then `K₁(C_φ) ≅ K₁(A) × K₁(SB)`. -/
theorem nonempty_unitizationKOneEquiv_prod_of_homotopic_zero {φ : A →⋆ₙₐ[ℂ] B}
    (h : φ.Homotopic 0) :
    Nonempty (UnitizationKOne ℂ (CStarMappingCone φ) ≃*
      UnitizationKOne ℂ A × UnitizationKOne ℂ (CStarSuspension B)) :=
  (nonempty_unitizationKOneEquiv_of_homotopic h).map
    fun e ↦ e.trans (zeroUnitizationKOneEquiv A B)

end Zero

section Extension

variable (φ : A →⋆ₙₐ[ℂ] B)

/-- The composite `SB → C_φ → A` of the maps of the mapping-cone extension induces zero on
`K₀`. -/
@[simp]
theorem unitizationKZero_map_fstHom_comp_map_inr :
    (UnitizationKZero.map (CStarPullback.fstHom φ CStarCone.evalOne)).comp
        (UnitizationKZero.map (inr φ)) = 0 := by
  rw [← UnitizationKZero.map_comp, fstHom_comp_inr, UnitizationKZero.map_zero]

/-- The composite `SB → C_φ → A` of the maps of the mapping-cone extension induces the trivial map
on `K₁`. -/
@[simp]
theorem unitizationKOne_map_fstHom_comp_map_inr :
    (UnitizationKOne.map (CStarPullback.fstHom φ CStarCone.evalOne)).comp
        (UnitizationKOne.map (inr φ)) = 1 := by
  rw [← UnitizationKOne.map_comp, fstHom_comp_inr, UnitizationKOne.map_zero_eq_one]

end Extension

end CStarMappingCone

end TauCeti
