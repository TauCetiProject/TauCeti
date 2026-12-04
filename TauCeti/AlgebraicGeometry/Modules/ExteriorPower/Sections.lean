/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Localization
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.AlgebraicGeometry.Modules.LocallyBijective

/-!
# Sections of exterior powers

For an `𝒪_X`-module `M` on a scheme `X`, the exterior power sheaf `⋀ⁿ M` is the sheafification of
the presheaf of modules `V ↦ ⋀ⁿ_{Γ(X, V)} Γ(M, V)`. The sheafification unit, followed by the
defining identification `SheafOfModules.exteriorPowerIso`, is a `Γ(X, U)`-linear map

`⋀ⁿ_{Γ(X, U)} Γ(M, U) → Γ(⋀ⁿ M, U)`

on every open `U`, sending a wedge of sections of `M` to the corresponding section of the exterior
power sheaf. It commutes with restriction, and for quasi-coherent `M` it is bijective on every
affine open `U`, since the restrictions of the sectionwise exterior powers from `U` to its basic
opens are localizations (`Scheme.Modules.isLocalizedModule_exteriorPower_map_basicOpen`). This is
the exterior counterpart of `Scheme.Modules.symmetricPowerSectionsIso`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.exteriorPowerSections`: the map
  `⋀ⁿ_{Γ(X, U)} Γ(M, U) → Γ(⋀ⁿ M, U)`;
* `AlgebraicGeometry.Scheme.Modules.exteriorPowerSections_restrict_mk`: it commutes with
  restriction of wedges;
* `AlgebraicGeometry.Scheme.Modules.bijective_exteriorPowerSections`: it is bijective for
  quasi-coherent `M` and affine `U`, giving the isomorphism
  `AlgebraicGeometry.Scheme.Modules.exteriorPowerSectionsEquiv`.

This file is adapted from `QPainleve.AlgebraicGeometry.Modules.ExteriorPower.Sections` in
[QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache 2.0).

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.2 and Exercise II.5.16.
-/

public section

open CategoryTheory Opposite

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens}

/-- The map `⋀ⁿ_{Γ(X, U)} Γ(M, U) → Γ(⋀ⁿ M, U)` from the exterior power of the sections of `M` over
`U` to the sections of the exterior power sheaf: the sheafification unit of the sectionwise
exterior power at `U`, followed by `SheafOfModules.exteriorPowerIso`. -/
def exteriorPowerSections (U : X.Opens) (n : ℕ) :
    (PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)).exteriorPower n ⟶
      (sectionsFunctor U).obj ((SheafOfModules.exteriorPower X.sheaf n).obj M) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj M.val)).app' (op U) ≫
    (sectionsFunctor U).map (SheafOfModules.exteriorPowerIso n M).inv

/-- **Sections of exterior powers over affine opens.** For a quasi-coherent `M` and an affine open
`U`, the map `⋀ⁿ_{Γ(X, U)} Γ(M, U) → Γ(⋀ⁿ M, U)` is bijective. -/
theorem bijective_exteriorPowerSections [M.IsQuasicoherent] (hU : IsAffineOpen U) (n : ℕ) :
    Function.Bijective (M.exteriorPowerSections U n) := by
  refine (ConcreteCategory.bijective_of_isIso
    ((sectionsFunctor U).mapIso (SheafOfModules.exteriorPowerIso n M).symm).hom).comp ?_
  exact hU.bijective_sheafificationAdjunction_unit_app_of_isLocalizedModule _
    fun f ↦ M.isLocalizedModule_exteriorPower_map_basicOpen hU f n

/-- **Sections of exterior powers over affine opens.** For a quasi-coherent `M` and an affine open
`U`, the isomorphism of `Γ(X, U)`-modules `⋀ⁿ_{Γ(X, U)} Γ(M, U) ≃ Γ(⋀ⁿ M, U)` given by
`exteriorPowerSections`. -/
def exteriorPowerSectionsEquiv [M.IsQuasicoherent] (hU : IsAffineOpen U) (n : ℕ) :
    (⋀[Γ(X, U)]^n Γ(M, U)) ≃ₗ[Γ(X, U)]
      (sectionsFunctor U).obj ((SheafOfModules.exteriorPower X.sheaf n).obj M) :=
  LinearEquiv.ofBijective (M.exteriorPowerSections U n).hom
    (M.bijective_exteriorPowerSections hU n)

/-- The isomorphism `exteriorPowerSectionsEquiv` is the map `exteriorPowerSections`. -/
@[simp]
lemma exteriorPowerSectionsEquiv_apply [M.IsQuasicoherent] (hU : IsAffineOpen U) (n : ℕ)
    (x : ⋀[Γ(X, U)]^n Γ(M, U)) :
    M.exteriorPowerSectionsEquiv hU n x = M.exteriorPowerSections U n x :=
  (rfl)

/-- Restriction to a smaller open sends the section of `⋀ⁿ M` determined by a wedge of sections
`m₁ ∧ ⋯ ∧ mₙ` to the section determined by the wedge of the restrictions. -/
theorem exteriorPowerSections_restrict_mk (i : V ⟶ U) (n : ℕ) (m : Fin n → Γ(M, U)) :
    ((SheafOfModules.exteriorPower X.sheaf n).obj M).val.map i.op
        (M.exteriorPowerSections U n (ModuleCat.exteriorPower.mk m)) =
      M.exteriorPowerSections V n
        (ModuleCat.exteriorPower.mk (fun j ↦ M.val.map i.op (m j))) := by
  simp only [exteriorPowerSections]
  -- naturality of `exteriorPowerIso.inv`, then of the sheafification unit, then the restriction
  -- of a wedge in the sectionwise exterior power
  erw [← PresheafOfModules.naturality_apply (SheafOfModules.exteriorPowerIso n M).inv.val,
    ← PresheafOfModules.naturality_apply
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj M.val)),
    PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk]
  rfl

end AlgebraicGeometry.Scheme.Modules
