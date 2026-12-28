/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Duality
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Continuity
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations
public import TauCeti.RepresentationTheory.Continuous.ExteriorPower

/-!
# Exterior powers of jointly continuous representations

The exterior powers of a finite module with a jointly continuous action again carry
jointly continuous actions for the module topology. In particular the top exterior power
can be compared with the determinant representation when the rank is constant.

Joint continuity follows from `Representation.continuous_exteriorPower_apply` by the orbit
criterion `TauCeti.ContinuousRep.ofOrbit` for finite modules.

For a group acting on a finite projective module of constant rank `k + l`, the wedge product
identifies `⋀ᵏ ρ` with the Hom representation from `⋀ˡ ρ` to the top exterior power
(`TauCeti.ContinuousRep.exteriorPowerIsoLinHom`), by the duality
`exteriorPower.wedgeEquiv` of complementary exterior powers. The wedge product is equivariant
because the exterior powers of an operator are multiplicative.
-/

public section

namespace TauCeti.ContinuousRep

variable {Γ A M : Type*} [Monoid Γ] [TopologicalSpace Γ] [CommRing A] [TopologicalSpace A]
  [IsTopologicalRing A] [AddCommGroup M] [Module A M] [TopologicalSpace M] [IsModuleTopology A M]
  [Module.Finite A M] (d : ℕ) [TopologicalSpace (⋀[A]^d M)] [IsModuleTopology A (⋀[A]^d M)]

/-- The action on the exterior power, taking each wedge to the wedge of the translates. -/
noncomputable def exteriorPower (ρ : ContinuousRep Γ A M) : ContinuousRep Γ A (⋀[A]^d M) :=
  have := IsModuleTopology.toContinuousAdd A (⋀[A]^d M)
  have := IsModuleTopology.toContinuousSMul A (⋀[A]^d M)
  ofOrbit (ρ.toRepresentation.exteriorPower d)
    (ρ.toRepresentation.continuous_exteriorPower_apply ρ.continuous_orbit d)

@[simp]
theorem toRepresentation_exteriorPower (ρ : ContinuousRep Γ A M) :
    (ρ.exteriorPower d).toRepresentation = ρ.toRepresentation.exteriorPower d := by
  simp [exteriorPower]

@[simp]
theorem exteriorPower_apply (ρ : ContinuousRep Γ A M) (g : Γ) :
    ρ.exteriorPower d g = _root_.exteriorPower.map d (ρ g) := by
  simp [exteriorPower]

/-- Exterior powers commute with restriction. -/
@[simp]
theorem res_exteriorPower {Γ' : Type*} [Monoid Γ'] [TopologicalSpace Γ']
    (ρ : ContinuousRep Γ A M) (φ : Γ' →ₜ* Γ) :
    (ρ.exteriorPower d).res φ = (ρ.res φ).exteriorPower d :=
  ext fun _ _ ↦ by simp

section Duality

variable {Γ A M : Type*} [Group Γ] [TopologicalSpace Γ] [ContinuousInv Γ]
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [AddCommGroup M] [Module A M] [TopologicalSpace M] [IsModuleTopology A M]
  [Module.Finite A M] [Module.Projective A M] {k l : ℕ}
  [TopologicalSpace (⋀[A]^k M)] [IsModuleTopology A (⋀[A]^k M)]
  [TopologicalSpace (⋀[A]^l M)] [IsModuleTopology A (⋀[A]^l M)]
  [TopologicalSpace (⋀[A]^(k + l) M)] [IsModuleTopology A (⋀[A]^(k + l) M)]
  [TopologicalSpace (⋀[A]^l M →ₗ[A] ⋀[A]^(k + l) M)]
  [IsModuleTopology A (⋀[A]^l M →ₗ[A] ⋀[A]^(k + l) M)]

/-- **Duality of complementary exterior powers** of a continuous representation on a finite
projective module of constant rank `k + l`: the wedge product `x ↦ (y ↦ x ∧ y)` is an isomorphism
`⋀ᵏ ρ ≅ Hom(⋀ˡ ρ, ⋀ᵏ⁺ˡ ρ)` onto the Hom representation into the top exterior power. -/
noncomputable def exteriorPowerIsoLinHom (ρ : ContinuousRep Γ A M)
    (h : ∀ p, Module.rankAtStalk (R := A) M p = k + l) :
    Iso (ρ.exteriorPower k) ((ρ.exteriorPower l).linHom (ρ.exteriorPower (k + l))) :=
  Iso.ofEquiv <| .mk (_root_.exteriorPower.wedgeEquiv h) fun g ↦ LinearMap.ext fun x ↦
    LinearMap.ext fun y ↦ by
      -- `⋀ˡ ρ g` undoes `⋀ˡ ρ g⁻¹`, and the wedge product commutes with exterior powers of maps.
      have hy := (ρ.exteriorPower l).toRepresentation.self_inv_apply g y
      simp only [coe_toRepresentation, exteriorPower_apply] at hy
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        _root_.exteriorPower.wedgeEquiv_apply, coe_toRepresentation, exteriorPower_apply,
        linHom_apply_apply, ← _root_.exteriorPower.wedge_map_apply, hy]

@[simp]
theorem exteriorPowerIsoLinHom_apply (ρ : ContinuousRep Γ A M)
    (h : ∀ p, Module.rankAtStalk (R := A) M p = k + l) (x : ⋀[A]^k M) :
    ρ.exteriorPowerIsoLinHom h x = _root_.exteriorPower.wedge A M k l x := by
  simp [exteriorPowerIsoLinHom]

/-- The inverse of `TauCeti.ContinuousRep.exteriorPowerIsoLinHom` sends `f` to the element whose
wedge product is `f`. -/
@[simp]
theorem wedge_exteriorPowerIsoLinHom_symm_apply (ρ : ContinuousRep Γ A M)
    (h : ∀ p, Module.rankAtStalk (R := A) M p = k + l)
    (f : ⋀[A]^l M →ₗ[A] ⋀[A]^(k + l) M) :
    _root_.exteriorPower.wedge A M k l ((ρ.exteriorPowerIsoLinHom h).symm f) = f := by
  rw [← exteriorPowerIsoLinHom_apply ρ h, Iso.apply_symm_apply]

/-- The inverse of `TauCeti.ContinuousRep.exteriorPowerIsoLinHom` sends the wedge product
`y ↦ x ∧ y` back to `x`. -/
@[simp]
theorem exteriorPowerIsoLinHom_symm_wedge (ρ : ContinuousRep Γ A M)
    (h : ∀ p, Module.rankAtStalk (R := A) M p = k + l) (x : ⋀[A]^k M) :
    (ρ.exteriorPowerIsoLinHom h).symm (_root_.exteriorPower.wedge A M k l x) = x := by
  rw [← exteriorPowerIsoLinHom_apply ρ h, Iso.symm_apply_apply]

end Duality

end TauCeti.ContinuousRep
