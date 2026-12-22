/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Affine
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Restriction
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Restriction
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Exterior powers of quasi-coherent modules

The exterior powers of a quasi-coherent module sheaf on an arbitrary scheme are quasi-coherent,
with no finiteness or flatness assumptions
(`AlgebraicGeometry.Scheme.Modules.isQuasicoherent_exteriorPower`). Over a spectrum this is
the isomorphism `⋀ⁿ M~ ≅ (⋀ⁿ M)~` (`TauCeti.AlgebraicGeometry.tildeExteriorPowerIso`), and the
general case follows because exterior powers commute with restriction to affine opens.

The file also gives the exterior power as an endofunctor of `X.Modules`
(`AlgebraicGeometry.Scheme.Modules.exteriorPowerFunctor`) and describes it by sections over affine
opens: the sections of `⋀ⁿ M` over an affine open `U` are `⋀ⁿ Γ(M, U)`, compatibly with
restriction, with morphisms of modules and with pullback along morphisms of schemes.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.exteriorPowerFunctor n`: the `n`-th exterior power on
  `X.Modules`.
* `AlgebraicGeometry.Scheme.Modules.exteriorPowerFunctorSectionsEquiv`: the isomorphism
  `⋀ⁿ Γ(M, U) ≃ Γ(⋀ⁿ M, U)` over an affine open `U`.
* `AlgebraicGeometry.Scheme.Modules.pullbackExteriorPowerIso`: the isomorphism
  `f^* (⋀ⁿ M) ≅ ⋀ⁿ (f^* M)`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_exteriorPower`: exterior powers of
  quasi-coherent modules are quasi-coherent.
* `AlgebraicGeometry.Scheme.Modules.map_exteriorPowerFunctorSectionsEquiv_ιMulti`,
  `AlgebraicGeometry.Scheme.Modules.appₗ_exteriorPowerFunctor_map_comp` and
  `AlgebraicGeometry.Scheme.Modules.pullbackExteriorPowerIso_hom_app_pullbackSectionsLE`: the
  description by sections is compatible with restriction, morphisms and pullback.
* `AlgebraicGeometry.Scheme.Modules.epi_exteriorPowerFunctor_map`: exterior powers preserve
  epimorphisms of quasi-coherent modules.

The proof of quasicoherence is the one for symmetric powers in
`TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Quasicoherent`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

/-- Exterior powers of quasi-coherent modules on a spectrum are quasi-coherent. -/
private theorem isQuasicoherent_exteriorPower_spec {R : CommRingCat.{u}} (n : ℕ)
    (M : (Spec R).Modules) [M.IsQuasicoherent] :
    ((SheafOfModules.exteriorPower (Spec R).sheaf n).obj M).IsQuasicoherent := by
  let eΓ := @asIso _ _ _ _ M.fromTildeΓ
    (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := R) M)
  let e := tildeExteriorPowerIso n ((moduleSpecΓFunctor (R := R)).obj M) ≪≫
    (SheafOfModules.exteriorPower (Spec R).sheaf n).mapIso eΓ
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso e inferInstance

private theorem isQuasicoherent_exteriorPower_affine {X : Scheme.{u}} [IsAffine X]
    (n : ℕ) (M : X.Modules) [M.IsQuasicoherent] :
    ((SheafOfModules.exteriorPower X.sheaf n).obj M).IsQuasicoherent := by
  have : (Scheme.Modules.restrict ((SheafOfModules.exteriorPower X.sheaf n).obj M)
      X.isoSpec.inv).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec Γ(X, ⊤)).ringCatSheaf).prop_of_iso
      ((restrictExteriorPowerIso X.isoSpec.inv n).app M)
      (isQuasicoherent_exteriorPower_spec n (M.restrict X.isoSpec.inv))
  exact (Scheme.Modules.isQuasicoherent_restrict_iff_of_isIso _ X.isoSpec.inv).1 this

/-- **Exterior powers of quasi-coherent sheaves are quasi-coherent**, on an arbitrary scheme and
without finiteness or flatness assumptions. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.isQuasicoherent_exteriorPower
    {X : Scheme.{u}} (n : ℕ) (M : X.Modules) [M.IsQuasicoherent] :
    ((SheafOfModules.exteriorPower X.sheaf n).obj M : X.Modules).IsQuasicoherent := by
  refine (Scheme.Modules.isQuasicoherent_iff_forall_affineOpens _).2 fun U ↦ ?_
  have : IsAffine U.val.toScheme := U.property
  exact (SheafOfModules.isQuasicoherent U.val.toScheme.ringCatSheaf).prop_of_iso
    ((restrictExteriorPowerIso U.val.ι n).app M)
    (isQuasicoherent_exteriorPower_affine n (M.restrict U.val.ι))

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {X : Scheme.{u}}

/-- The `n`-th exterior power of `𝒪_X`-modules on a scheme `X`, as an endofunctor of `X.Modules`.
It is `SheafOfModules.exteriorPower X.sheaf n`, whose source and target are the category of modules
over `X.sheaf`; that category is `X.Modules` only after unfolding, so instances and lemmas about
`X.Modules` do not apply to its values directly. -/
@[expose] def exteriorPowerFunctor (n : ℕ) : X.Modules ⥤ X.Modules :=
  SheafOfModules.exteriorPower X.sheaf n

variable (M : X.Modules) (n : ℕ)

theorem exteriorPowerFunctor_obj :
    (exteriorPowerFunctor n).obj M = (SheafOfModules.exteriorPower X.sheaf n).obj M :=
  (rfl)

instance isQuasicoherent_exteriorPowerFunctor_obj [M.IsQuasicoherent] :
    ((exteriorPowerFunctor n).obj M).IsQuasicoherent :=
  isQuasicoherent_exteriorPower n M

section Sections

variable [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U)

/-- **Sections of exterior powers over affine opens**: for a quasi-coherent `M` and an affine open
`U`, the isomorphism `⋀ⁿ Γ(M, U) ≃ Γ(⋀ⁿ M, U)` of `Γ(X, U)`-modules. -/
def exteriorPowerFunctorSectionsEquiv :
    ⋀[Γ(X, U)]^n Γ(M, U) ≃ₗ[Γ(X, U)] Γ((exteriorPowerFunctor n).obj M, U) :=
  M.exteriorPowerSectionsEquiv hU n

theorem exteriorPowerFunctorSectionsEquiv_ιMulti (m : Fin n → Γ(M, U)) :
    M.exteriorPowerFunctorSectionsEquiv n hU (exteriorPower.ιMulti _ n m) =
      M.exteriorPowerSections U n (ModuleCat.exteriorPower.mk m) :=
  M.exteriorPowerSectionsEquiv_apply hU n _

/-- Restriction to a smaller affine open `V` sends the section of `⋀ⁿ M` given by a wedge of
sections to the section given by the wedge of their restrictions. -/
theorem map_exteriorPowerFunctorSectionsEquiv_ιMulti {V : X.Opens} (hV : IsAffineOpen V)
    (h : V ≤ U) (m : Fin n → Γ(M, U)) :
    ((exteriorPowerFunctor n).obj M).presheaf.map (homOfLE h).op
        (M.exteriorPowerFunctorSectionsEquiv n hU (exteriorPower.ιMulti _ n m)) =
      M.exteriorPowerFunctorSectionsEquiv n hV
        (exteriorPower.ιMulti _ n fun i ↦ M.presheaf.map (homOfLE h).op (m i)) := by
  rw [exteriorPowerFunctorSectionsEquiv_ιMulti, exteriorPowerFunctorSectionsEquiv_ιMulti]
  exact M.exteriorPowerSections_restrict_mk (homOfLE h) n m

/-- On sections over an affine open, `⋀ⁿ p` is the exterior power of `p` on sections. -/
theorem appₗ_exteriorPowerFunctor_map_comp {N : X.Modules} [N.IsQuasicoherent] (p : M ⟶ N) :
    Hom.appₗ ((exteriorPowerFunctor n).map p) U ∘ₗ
        (M.exteriorPowerFunctorSectionsEquiv n hU).toLinearMap =
      (N.exteriorPowerFunctorSectionsEquiv n hU).toLinearMap ∘ₗ
        exteriorPower.map n (p.appₗ U) := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun m ↦ ?_)
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, exteriorPower.map_apply_ιMulti,
    exteriorPowerFunctorSectionsEquiv_ιMulti]
  rw [Hom.coe_appₗ p U]
  exact (Hom.appₗ_apply _ U _).trans (exteriorPower_map_app_exteriorPowerSections_mk M p U m)

/-- The exterior powers of an epimorphism of quasi-coherent modules are epimorphisms. -/
instance epi_exteriorPowerFunctor_map {N : X.Modules} [N.IsQuasicoherent] (p : M ⟶ N) [Epi p] :
    Epi ((exteriorPowerFunctor n).map p) := by
  refine Hom.epi_of_surjective_on_affineOpens _ fun U hU ↦ ?_
  have h : Function.Surjective (Hom.appₗ ((exteriorPowerFunctor n).map p) U ∘ₗ
      (M.exteriorPowerFunctorSectionsEquiv n hU).toLinearMap) := by
    rw [appₗ_exteriorPowerFunctor_map_comp]
    exact (N.exteriorPowerFunctorSectionsEquiv n hU).surjective.comp
      (exteriorPower.map_surjective (p.appₗ_surjective_of_epi_of_isAffineOpen U hU))
  rw [← Hom.coe_appₗ]
  exact Function.Surjective.of_comp h

end Sections

section Pullback

variable {Y : Scheme.{u}} (f : Y ⟶ X)

/-- The canonical isomorphism `f^* (⋀ⁿ M) ≅ ⋀ⁿ (f^* M)` of `𝒪_Y`-modules, for a morphism of schemes
`f : Y ⟶ X` and an `𝒪_X`-module `M`. -/
def pullbackExteriorPowerIso :
    (pullback f).obj ((exteriorPowerFunctor n).obj M) ≅
      (exteriorPowerFunctor n).obj ((pullback f).obj M) :=
  @asIso _ _ _ _ ((pullbackExteriorPowerComparison f n).app M)
    (isIso_pullbackExteriorPowerComparison_app f n M)

@[simp]
theorem pullbackExteriorPowerIso_hom :
    (M.pullbackExteriorPowerIso n f).hom = (pullbackExteriorPowerComparison f n).app M :=
  (rfl)

/-- For affine opens `U` of `X` and `V ≤ f⁻¹ U` of `Y`, the isomorphism `f^* (⋀ⁿ M) ≅ ⋀ⁿ (f^* M)`
sends the pullback of the section given by a wedge of sections of `M` over `U` to the section given
by the wedge of their pullbacks. -/
theorem pullbackExteriorPowerIso_hom_app_pullbackSectionsLE [M.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) (h : V ≤ f ⁻¹ᵁ U)
    (m : Fin n → Γ(M, U)) :
    (M.pullbackExteriorPowerIso n f).hom.app V (f.pullbackSectionsLE _ U V h
        (M.exteriorPowerFunctorSectionsEquiv n hU (exteriorPower.ιMulti _ n m))) =
      ((pullback f).obj M).exteriorPowerFunctorSectionsEquiv n hV
        (exteriorPower.ιMulti _ n fun i ↦ f.pullbackSectionsLE M U V h (m i)) := by
  rw [Scheme.Hom.pullbackSectionsLE_apply, Hom.naturality_apply,
    exteriorPowerFunctorSectionsEquiv_ιMulti, exteriorPowerFunctorSectionsEquiv_ιMulti]
  refine (congrArg _ (pullbackExteriorPowerComparison_app_pullbackSections_mk M f U m)).trans ?_
  refine (exteriorPowerSections_restrict_mk _ (homOfLE h) n _).trans ?_
  simp only [Scheme.Hom.pullbackSectionsLE_apply]
  rfl

end Pullback

end

end AlgebraicGeometry.Scheme.Modules
