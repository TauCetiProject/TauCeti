/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Localization
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.LocallyBijective
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Sections of exterior powers

For an `𝒪_X`-module `M` on a scheme `X`, the exterior power sheaf `⋀ⁿ M` is the sheafification of
the presheaf of modules `V ↦ ⋀ⁿ_{Γ(X, V)} Γ(M, V)`. The sheafification unit, followed by the
defining identification `SheafOfModules.exteriorPowerIso`, is a `Γ(X, U)`-linear map

`⋀ⁿ_{Γ(X, U)} Γ(M, U) → Γ(⋀ⁿ M, U)`

on every open `U`, sending a wedge of sections of `M` to the corresponding section of the exterior
power sheaf. It is natural in `M` and commutes with restriction. For quasi-coherent `M` it is
bijective on every affine open `U`, since the restrictions from `U` to basic opens are localizations
(`Scheme.Modules.isLocalizedModule_exteriorPower_map_basicOpen`). This is the exterior counterpart
of `Scheme.Modules.symmetricPowerSectionsIso`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.exteriorPower n`: the `n`-th exterior power as an endofunctor
  of `X.Modules`;
* `AlgebraicGeometry.Scheme.Modules.exteriorPowerSections`: the map
  `⋀ⁿ_{Γ(X, U)} Γ(M, U) → Γ(⋀ⁿ M, U)`;
* `AlgebraicGeometry.Scheme.Modules.exteriorPowerSections_restrict_mk`: it commutes with
  restriction of wedges;
* `AlgebraicGeometry.Scheme.Modules.exteriorPower_map_app_exteriorPowerSections_mk`: the exterior
  power of a morphism acts on wedges factorwise;
* `AlgebraicGeometry.Scheme.Modules.bijective_exteriorPowerSections`: it is bijective for
  quasi-coherent `M` and affine `U`, giving the isomorphism
  `AlgebraicGeometry.Scheme.Modules.exteriorPowerSectionsEquiv`, compatible with restriction
  (`AlgebraicGeometry.Scheme.Modules.map_exteriorPowerSectionsEquiv_ιMulti`) and with morphisms
  (`AlgebraicGeometry.Scheme.Modules.appₗ_exteriorPower_map_comp`);
* `AlgebraicGeometry.Scheme.Modules.epi_exteriorPower_map`: exterior powers preserve epimorphisms of
  quasi-coherent modules.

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

variable {X : Scheme.{u}}

/-- The `n`-th exterior power of `𝒪_X`-modules on a scheme `X`, as an endofunctor of `X.Modules`.
It is `SheafOfModules.exteriorPower X.sheaf n`, whose source and target are the category of modules
over `X.sheaf`. That category is `X.Modules` only after unfolding `Scheme.sheaf`, so morphisms
`(SheafOfModules.exteriorPower X.sheaf n).map φ` are not morphisms of `X.Modules` for dot notation
and instance search. This reducible abbreviation retypes the functor, and every lemma about
`SheafOfModules.exteriorPower X.sheaf n` applies to it. -/
abbrev exteriorPower (n : ℕ) : X.Modules ⥤ X.Modules :=
  SheafOfModules.exteriorPower X.sheaf n

variable (M : X.Modules) {U V : X.Opens}

/-- The map `⋀ⁿ_{Γ(X, U)} Γ(M, U) → Γ(⋀ⁿ M, U)` from the exterior power of the sections of `M` over
`U` to the sections of the exterior power sheaf: the sheafification unit of the sectionwise
exterior power at `U`, followed by `SheafOfModules.exteriorPowerIso`. -/
def exteriorPowerSections (U : X.Opens) (n : ℕ) :
    (PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)).exteriorPower n ⟶
      (sectionsFunctor U).obj ((SheafOfModules.exteriorPower X.sheaf n).obj M) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj M.val)).app' (op U) ≫
    (sectionsFunctor U).map (SheafOfModules.exteriorPowerIso n M).inv

/-- The exterior-power sections comparison sends a wedge to the corresponding local sheaf wedge. -/
@[simp]
lemma exteriorPowerSections_mk (U : X.Opens) {n : ℕ} (m : Fin n → Γ(M, U)) :
    M.exteriorPowerSections U n (ModuleCat.exteriorPower.mk m) =
      M.exteriorPowerMk (R := X.sheaf) (op U) m :=
  (SheafOfModules.exteriorPowerMk_def (R := X.sheaf) M (op U) m).symm

/-- The exterior-power sections comparison intertwines the exterior power of the map on sections
with the map on sections of the exterior power of a sheaf morphism. -/
@[reassoc]
lemma exteriorPowerSections_naturality {N : X.Modules} (φ : M ⟶ N) (U : X.Opens) (n : ℕ) :
    ModuleCat.exteriorPower.map ((sectionsFunctor U).map φ) n ≫ N.exteriorPowerSections U n =
      M.exteriorPowerSections U n ≫
        (sectionsFunctor U).map ((SheafOfModules.exteriorPower X.sheaf n).map φ) := by
  apply ModuleCat.exteriorPower.hom_ext
  refine AlternatingMap.ext fun m ↦ ?_
  -- Write the evaluation of the two composites explicitly so `map_mk` sees the wedge.
  change N.exteriorPowerSections U n
      (ModuleCat.exteriorPower.map ((sectionsFunctor U).map φ) n (ModuleCat.exteriorPower.mk m)) =
    (sectionsFunctor U).map ((SheafOfModules.exteriorPower X.sheaf n).map φ)
      (M.exteriorPowerSections U n (ModuleCat.exteriorPower.mk m))
  rw [ModuleCat.exteriorPower.map_mk]
  -- `(SheafOfModules.exteriorPower X.sheaf n).map φ` treats `φ` as a morphism of sheaves of modules
  -- over `TauCeti.SheafOfModules.ringCatSheaf X.sheaf`, which agrees with `X.ringCatSheaf` only up
  -- to unfolding. The goal is therefore not type-correct at reducible transparency, and neither
  -- `rw` nor `simp` can match `exteriorPowerSections_mk` in it.
  erw [N.exteriorPowerSections_mk U, M.exteriorPowerSections_mk U]
  exact (SheafOfModules.exteriorPower_map_val_app_mk n φ (op U) m).symm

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
    (⋀[Γ(X, U)]^n Γ(M, U)) ≃ₗ[Γ(X, U)] Γ((exteriorPower n).obj M, U) :=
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
@[simp↓] -- Apply restriction before rewriting the wedge to `exteriorPowerMk`.
theorem exteriorPowerSections_restrict_mk (i : V ⟶ U) (n : ℕ) (m : Fin n → Γ(M, U)) :
    (presheaf (X := X) ((SheafOfModules.exteriorPower X.sheaf n).obj M)).map i.op
        (M.exteriorPowerSections U n (ModuleCat.exteriorPower.mk m)) =
      M.exteriorPowerSections V n
        (ModuleCat.exteriorPower.mk (fun k ↦ M.presheaf.map i.op (m k) : Fin n → Γ(M, V))) := by
  rw [M.exteriorPowerSections_mk U, M.exteriorPowerSections_mk V]
  exact SheafOfModules.exteriorPower_obj_map_mk (R := X.sheaf) M i.op m

/-- The exterior power `⋀ⁿ φ` of a morphism `φ : M ⟶ N` sends the section of `⋀ⁿ M` determined by
a wedge `m₁ ∧ ⋯ ∧ mₙ` to the section determined by `φ m₁ ∧ ⋯ ∧ φ mₙ`. -/
@[simp↓] -- Apply the morphism before rewriting the wedge to `exteriorPowerMk`.
theorem exteriorPower_map_app_exteriorPowerSections_mk {N : X.Modules} (φ : M ⟶ N)
    (U : X.Opens) {n : ℕ} (m : Fin n → Γ(M, U)) :
    Hom.app (X := X) ((SheafOfModules.exteriorPower X.sheaf n).map φ) U
        (M.exteriorPowerSections U n (ModuleCat.exteriorPower.mk m)) =
      N.exteriorPowerSections U n (ModuleCat.exteriorPower.mk (φ.app U ∘ m)) := by
  have h := ConcreteCategory.congr_hom (M.exteriorPowerSections_naturality φ U n)
    (ModuleCat.exteriorPower.mk m)
  -- Composites of morphisms of modules evaluate by definition, so `h` is the claim read backwards
  -- with the exterior power of the map on sections still to be evaluated on the wedge.
  exact h.symm.trans (congrArg (N.exteriorPowerSections U n).hom
    (ModuleCat.exteriorPower.map_mk ((sectionsFunctor U).map φ) m))

/-- Restriction to a smaller affine open `V` sends the section of `⋀ⁿ M` given by a wedge of
sections to the section given by the wedge of their restrictions. -/
theorem map_exteriorPowerSectionsEquiv_ιMulti [M.IsQuasicoherent] (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (h : V ≤ U) (n : ℕ) (m : Fin n → Γ(M, U)) :
    ((exteriorPower n).obj M).presheaf.map (homOfLE h).op
        (M.exteriorPowerSectionsEquiv hU n (_root_.exteriorPower.ιMulti _ n m)) =
      M.exteriorPowerSectionsEquiv hV n
        (_root_.exteriorPower.ιMulti _ n fun i ↦ M.presheaf.map (homOfLE h).op (m i)) := by
  rw [exteriorPowerSectionsEquiv_apply, exteriorPowerSectionsEquiv_apply]
  exact M.exteriorPowerSections_restrict_mk (homOfLE h) n m

/-- On sections over an affine open `U`, `⋀ⁿ φ` is the exterior power of `φ` on sections, through
the isomorphisms `exteriorPowerSectionsEquiv`. -/
theorem appₗ_exteriorPower_map_comp [M.IsQuasicoherent] {N : X.Modules} [N.IsQuasicoherent]
    (φ : M ⟶ N) (hU : IsAffineOpen U) (n : ℕ) :
    Hom.appₗ ((exteriorPower n).map φ) U ∘ₗ (M.exteriorPowerSectionsEquiv hU n).toLinearMap =
      (N.exteriorPowerSectionsEquiv hU n).toLinearMap ∘ₗ _root_.exteriorPower.map n (φ.appₗ U) := by
  refine _root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun m ↦ ?_)
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, _root_.exteriorPower.map_apply_ιMulti,
    exteriorPowerSectionsEquiv_apply]
  rw [Hom.coe_appₗ φ U]
  exact (Hom.appₗ_apply _ U _).trans (exteriorPower_map_app_exteriorPowerSections_mk M φ U m)

/-- The exterior powers of an epimorphism of quasi-coherent modules are epimorphisms. -/
instance epi_exteriorPower_map [M.IsQuasicoherent] {N : X.Modules} [N.IsQuasicoherent] (φ : M ⟶ N)
    [Epi φ] (n : ℕ) : Epi ((exteriorPower n).map φ) := by
  refine Hom.epi_of_surjective_on_affineOpens _ fun U hU ↦ ?_
  have hφ : Function.Surjective (φ.app U) := by
    rw [← Hom.coe_appₗ]
    exact φ.appₗ_surjective_of_epi_of_isAffineOpen U hU
  have h : Function.Surjective
      (ModuleCat.exteriorPower.map ((sectionsFunctor U).map φ) n ≫ N.exteriorPowerSections U n) :=
    (N.bijective_exteriorPowerSections hU n).surjective.comp
      (_root_.exteriorPower.map_surjective hφ)
  rw [exteriorPowerSections_naturality] at h
  exact Function.Surjective.of_comp h

/-- Transport along an equality `k = k'` of degrees sends the section of `⋀ᵏ M` determined by a
wedge `m₁ ∧ ⋯ ∧ mₖ` to the section of `⋀ᵏ' M` determined by the same wedge, reindexed along
`Fin.cast`. -/
theorem eqToHom_app_exteriorPowerSections_mk {k k' : ℕ} (e : k = k') (U : X.Opens)
    (m : Fin k → Γ(M, U)) :
    Hom.app (X := X) (eqToHom (congrArg
        (fun k ↦ ((SheafOfModules.exteriorPower X.sheaf k).obj M : X.Modules)) e)) U
        (M.exteriorPowerSections U k (ModuleCat.exteriorPower.mk m)) =
      M.exteriorPowerSections U k' (ModuleCat.exteriorPower.mk (m ∘ Fin.cast e.symm)) := by
  subst e
  rfl

end AlgebraicGeometry.Scheme.Modules
