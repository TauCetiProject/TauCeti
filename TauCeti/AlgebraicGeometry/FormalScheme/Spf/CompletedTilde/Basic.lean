/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Modules
public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.ToSpec
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import Mathlib.Algebra.Category.FGModuleCat.Abelian

import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic

/-!
# The sheaf `M^Δ` on a formal spectrum associated with a module

Let `A` be an adic ring with ideal of definition `I`, and `i : Spf A ⟶ Spec A` the canonical
morphism (`TauCeti.FormalScheme.ofSpfToSpec`). An `A`-module `M` has an associated quasi-coherent
sheaf `M~` on `Spec A`, and hence an `𝒪`-module `i^* M~` on `Spf A`
(`TauCeti.FormalScheme.Spf.pullbackTilde`). For `A` noetherian and `M` finite this is the coherent
module `M^Δ` of EGA I, 10.10.1, the completion of `M~` along `V(I)`. EGA defines it as a limit of
the sheaves associated with `M ⧸ Iⁿ M`, and identifies it with `i^* M~` in Ch. I, 10.8.8. Here the
inverse image is the definition, and
`TauCeti.AlgebraicGeometry.FormalScheme.Spf.CompletedTilde.Sections` recovers the sections
`Γ(D(f), M^Δ) = A_{f} ⊗_A M`, where `A_{f}` is the completed localisation.

This file defines `M ↦ M^Δ` as a functor `TauCeti.FormalScheme.Spf.completedTilde A` from finite
`A`-modules to coherent `𝒪`-modules on `Spf A`. It is additive and exact, because `i` is flat, and
it sends `A` to the structure sheaf. The inverse image `i^* M~` makes sense for every `A`-module
`M`, and results that hold in that generality are stated for `pullbackTilde`. For an `M` that is
not finite, `i^* M~` need not be the completion of `M~`: for `A` noetherian its global sections are
`M`, which need not be `I`-adically complete.

## Main definitions

* `TauCeti.FormalScheme.Spf.pullbackTilde A`: the functor `M ↦ i^* M~` on all `A`-modules.
* `TauCeti.FormalScheme.Spf.completedTilde A`: the functor `M ↦ M^Δ` from finite `A`-modules to
  coherent modules on `Spf A`, for `A` noetherian.
* `TauCeti.FormalScheme.Spf.pullbackTildeSelfIso`: `A^Δ ≅ 𝒪`.
* `TauCeti.FormalScheme.Spf.pullbackTilde.unitApp M U`: the canonical map
  `Γ(U, M~) → Γ(i⁻¹ U, i^* M~)`.
* `TauCeti.FormalScheme.Spf.pullbackTilde.toGlobalSections M`: the canonical `A`-linear map
  `M → Γ(Spf A, i^* M~)`.

## Main results

* `TauCeti.FormalScheme.Spf.isFinitePresentation_pullbackTilde_obj`: `i^* M~` is coherent for a
  finitely presented module `M`.
* `TauCeti.FormalScheme.Spf.pullbackTilde.hom_ext`: a morphism out of `i^* M~` is determined by its
  values on the global sections given by the elements of `M`.
* `PreservesFiniteLimits (pullbackTilde A)`, for `A` noetherian. Together with the preservation of
  colimits by a left adjoint, this makes `M ↦ M^Δ` exact: `PreservesFiniteLimits (completedTilde A)`
  and `PreservesFiniteColimits (completedTilde A)`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, 10.8.8, 10.10.1
  and 10.10.2.
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace TauCeti.FormalScheme.Spf

variable (A : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]

/-- The `𝒪`-module `i^* M~` on `Spf A` associated with an `A`-module `M`: the inverse image along
`i : Spf A ⟶ Spec A` of the quasi-coherent sheaf `M~`. For `A` noetherian and `M` finite it is the
coherent module `M^Δ`; see `completedTilde`. -/
@[expose] noncomputable def pullbackTilde : ModuleCat.{u} A ⥤ (ofSpf A).Modules :=
  tilde.functor (.of A) ⋙ (Spec (.of A)).toFormalSchemeModulesEquiv.inverse ⋙
    Modules.pullback (ofSpfToSpec A)

/-- The `𝒪`-module `i^* M~` is the inverse image along `i` of `M~`, regarded as a module on the
formal scheme `Spec A`. -/
theorem pullbackTilde_obj (M : ModuleCat.{u} A) :
    (pullbackTilde A).obj M = (Modules.pullback (ofSpfToSpec A)).obj
      ((Spec (.of A)).toFormalSchemeModulesEquiv.inverse.obj (tilde (R := .of A) M)) :=
  (rfl)

/-- The functor `M ↦ i^* M~` sends `g` to the inverse image along `i` of `M~ ⟶ N~`. -/
theorem pullbackTilde_map {M N : ModuleCat.{u} A} (g : M ⟶ N) :
    (pullbackTilde A).map g = (Modules.pullback (ofSpfToSpec A)).map
      ((Spec (.of A)).toFormalSchemeModulesEquiv.inverse.map (tilde.map (R := .of A) g)) :=
  (rfl)

variable {A} in
/-- The module `i^* M~` on `Spf A` is coherent when `M` is finitely presented. -/
theorem isFinitePresentation_pullbackTilde_obj (M : ModuleCat.{u} A)
    [Module.FinitePresentation A M] : ((pullbackTilde A).obj M).IsFinitePresentation := by
  -- The equivalence of modules on the scheme `Spec A` with modules on it as a formal scheme is the
  -- identity by definition, so `M~` is also coherent there. The instance is explicit because
  -- instance search does not see through this identification.
  exact @Modules.isFinitePresentation_pullback _ _ (ofSpfToSpec A)
    ((Spec (.of A)).toFormalSchemeModulesEquiv.inverse.obj (tilde (R := .of A) M))
    (AlgebraicGeometry.isFinitePresentation_tilde (R := .of A) M)

/-- The module associated with the `A`-module `A` is the structure sheaf: `A^Δ ≅ 𝒪`. -/
noncomputable def pullbackTildeSelfIso :
    (pullbackTilde A).obj (ModuleCat.of A A) ≅ SheafOfModules.unit (ofSpf A).ringCatSheaf :=
  -- the equivalence of modules on the scheme `Spec A` with modules on it as a formal scheme is the
  -- identity by definition, so `A~ ≅ 𝒪` on the former is such an isomorphism on the latter
  letI e : (Spec (.of A)).toFormalSchemeModulesEquiv.inverse.obj
      (tilde (R := .of A) (ModuleCat.of A A)) ≅ SheafOfModules.unit _ := tildeSelf (R := .of A)
  (Modules.pullback (ofSpfToSpec A)).mapIso e ≪≫ Modules.pullbackObjUnitIso (ofSpfToSpec A)

/-- The isomorphism `A^Δ ≅ 𝒪` is the inverse image of `A~ ≅ 𝒪`, followed by `i^* 𝒪 ≅ 𝒪`. -/
theorem pullbackTildeSelfIso_hom :
    (pullbackTildeSelfIso A).hom = (Modules.pullback (ofSpfToSpec A)).map
      ((Spec (.of A)).toFormalSchemeModulesEquiv.inverse.map (tildeSelf (R := .of A)).hom) ≫
        (Modules.pullbackObjUnitIso (ofSpfToSpec A)).hom :=
  (rfl)

instance : (pullbackTilde A).IsLeftAdjoint := by
  have h : (tilde.functor (.of A)).IsLeftAdjoint :=
    (tilde.adjunction (R := .of A)).isLeftAdjoint
  have h' : ((Spec (.of A)).toFormalSchemeModulesEquiv.inverse ⋙
      Modules.pullback (ofSpfToSpec A)).IsLeftAdjoint := inferInstance
  exact Functor.isLeftAdjoint_comp _ _

instance : (pullbackTilde A).Additive :=
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (pullbackTilde A)
  Functor.additive_of_preservesBinaryBiproducts _

namespace pullbackTilde

variable {A}
variable (M : ModuleCat.{u} A)

/-- The canonical map `Γ(U, M~) → Γ(i⁻¹ U, i^* M~)` for an open `U` of `Spec A`: the unit of the
adjunction between inverse and direct image along `i : Spf A ⟶ Spec A`, on sections over `U`. -/
-- `modulesSpecToSheaf` keeps the sections and the restriction maps of a module on `Spec A` and only
-- restricts scalars to `A`. So `x` is by definition a section of `M~`, which is what
-- `pullbackUnitApp` expects.
noncomputable def unitApp (U : (Spec (.of A)).Opens) :
    (modulesSpecToSheaf.obj (tilde (R := .of A) M)).presheaf.obj (op U) →+
      (Modules.sectionsFunctor (ofSpf A) ((Opens.map (ofSpfToSpec A).hom.base).obj U)).obj
        ((pullbackTilde A).obj M) where
  toFun x := TauCeti.SheafOfModules.pullbackUnitApp (toRingCatSheafHom (ofSpfToSpec A))
    ((Spec (.of A)).toFormalSchemeModulesEquiv.inverse.obj (tilde (R := .of A) M)) U x
  map_zero' := map_zero _
  map_add' := map_add _

/-- The canonical map `Γ(U, M~) → Γ(i⁻¹ U, i^* M~)` is the value over `U` of the unit
`M~ ⟶ i_* i^* M~`. -/
theorem unitApp_apply (U : (Spec (.of A)).Opens)
    (x : (modulesSpecToSheaf.obj (tilde (R := .of A) M)).presheaf.obj (op U)) :
    unitApp M U x = TauCeti.SheafOfModules.pullbackUnitApp (toRingCatSheafHom (ofSpfToSpec A))
      ((Spec (.of A)).toFormalSchemeModulesEquiv.inverse.obj (tilde (R := .of A) M)) U x :=
  (rfl)

/-- The canonical map `Γ(U, M~) → Γ(i⁻¹ U, i^* M~)` is `A`-linear, where `A` acts on the target
through the global functions of `Spf A`. -/
theorem unitApp_smul (U : (Spec (.of A)).Opens) (a : A)
    (x : (modulesSpecToSheaf.obj (tilde (R := .of A) M)).presheaf.obj (op U)) :
    unitApp M U (a • x) =
      ((ofSpf A).presheaf.map (homOfLE le_top).op ((topSectionsIso A).inv a) :
        (ofSpf A).presheaf.obj (op ((Opens.map (ofSpfToSpec A).hom.base).obj U))) •
          unitApp M U x := by
  rw [unitApp_apply, unitApp_apply]
  let G := (Spec (.of A)).toFormalSchemeModulesEquiv.inverse.obj (tilde (R := .of A) M)
  let φ := toRingCatSheafHom (ofSpfToSpec A)
  let s := (Scheme.ΓSpecIso (.of A)).inv a
  -- `a` acts on `M~(U)` through its image in `𝒪(U)`, over which the unit is semilinear
  refine (congrArg _ (Scheme.Modules.smul_Spec_def (R := .of A)
    (M := tilde (R := .of A) M) (U := U) a x)).trans
    ((TauCeti.SheafOfModules.pullbackUnitApp_smul φ G U
      ((Spec (.of A)).presheaf.map U.leTop.op s) x).trans ?_)
  -- `φ` is on sections the map `(ofSpfToSpec A).hom.c`, by `toRingCatSheafHom_hom_app`; its source
  -- and target are the same rings regarded in `RingCat`, so the two agree by definition
  have h : (ofSpfToSpec A).hom.c.app (op U) ((Spec (.of A)).presheaf.map U.leTop.op s) =
      (ofSpf A).presheaf.map (homOfLE le_top).op ((topSectionsIso A).inv a) :=
    (ConcreteCategory.congr_hom ((ofSpfToSpec A).hom.c.naturality U.leTop.op) s).trans
      (congrArg _ (ofSpfToSpec_c_app_top a))
  exact congrArg (fun r : (ofSpf A).presheaf.obj
    (op ((Opens.map (ofSpfToSpec A).hom.base).obj U)) ↦
      r • TauCeti.SheafOfModules.pullbackUnitApp φ G U x) h

/-- The canonical maps `Γ(U, M~) → Γ(i⁻¹ U, i^* M~)` commute with restriction. -/
@[simp]
theorem res_unitApp {U V : (Spec (.of A)).Opens} (h : U ≤ V)
    (x : (modulesSpecToSheaf.obj (tilde (R := .of A) M)).presheaf.obj (op V)) :
    SheafOfModules.res _ ((Opens.map (ofSpfToSpec A).hom.base).monotone h) (unitApp M V x) =
      unitApp M U ((modulesSpecToSheaf.obj (tilde (R := .of A) M)).presheaf.map
        (homOfLE h).op x) := by
  rw [SheafOfModules.res_apply, unitApp_apply, unitApp_apply]
  -- the restriction maps of `modulesSpecToSheaf.obj M~` are by definition those of `M~`
  exact TauCeti.SheafOfModules.map_pullbackUnitApp (toRingCatSheafHom (ofSpfToSpec A)) _
    (homOfLE h) x

/-- The canonical maps `Γ(U, M~) → Γ(i⁻¹ U, i^* M~)` are natural in `M`. -/
@[simp]
theorem sectionsFunctor_map_unitApp {M N : ModuleCat.{u} A} (g : M ⟶ N)
    (U : (Spec (.of A)).Opens)
    (x : (modulesSpecToSheaf.obj (tilde (R := .of A) M)).presheaf.obj (op U)) :
    (Modules.sectionsFunctor (ofSpf A) _).map ((pullbackTilde A).map g) (unitApp M U x) =
      unitApp N U ((tilde.map (R := .of A) g).val.app (op U) x) := by
  refine (congrArg _ (unitApp_apply M U x)).trans (Eq.trans ?_ (unitApp_apply N U _).symm)
  refine (SheafOfModules.openSectionsFunctor_map_apply ((pullbackTilde A).map g) _).trans ?_
  rw [pullbackTilde_map]
  exact TauCeti.SheafOfModules.pullback_map_val_app_pullbackUnitApp
    (toRingCatSheafHom (ofSpfToSpec A))
    ((Spec (.of A)).toFormalSchemeModulesEquiv.inverse.map (tilde.map (R := .of A) g)) U x

/-- The canonical `A`-linear map `M → Γ(Spf A, i^* M~)`. It is an isomorphism for `A`
noetherian, by `TauCeti.FormalScheme.Spf.pullbackTilde.globalSectionsEquiv`. -/
-- The preimage of `⊤` under `i` is `⊤` by definition (`Opens.map_top`). So `unitApp M ⊤ _` is a
-- section over `⊤`, and the restriction map in `unitApp_smul M ⊤` is the identity.
noncomputable def toGlobalSections :
    M ⟶ (ModuleCat.restrictScalars (topSectionsIso A).inv.hom).obj
      ((Modules.sectionsFunctor (ofSpf A) ⊤).obj ((pullbackTilde A).obj M)) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (topSectionsIso A).inv.hom).obj
      ((Modules.sectionsFunctor (ofSpf A) ⊤).obj ((pullbackTilde A).obj M)))
  { toFun := fun m ↦ unitApp M ⊤ (tilde.toOpen (R := .of A) M ⊤ m)
    map_add' := fun a b ↦ (congrArg _ (map_add _ a b)).trans (map_add _ _ _)
    map_smul' := fun a m ↦ by
      refine (congrArg _ (map_smul (tilde.toOpen (R := .of A) M ⊤).hom a m)).trans
        ((unitApp_smul M ⊤ a _).trans ?_)
      let y : (Modules.sectionsFunctor (ofSpf A) ⊤).obj ((pullbackTilde A).obj M) :=
        unitApp M ⊤ (tilde.toOpen (R := .of A) M ⊤ m)
      exact (congrArg (fun r : (ofSpf A).presheaf.obj (op ⊤) ↦ r • y)
        (ConcreteCategory.congr_hom ((ofSpf A).presheaf.map_id (op ⊤)) _)).trans
          (ModuleCat.restrictScalars.smul_def' (topSectionsIso A).inv.hom a y).symm }

/-- The canonical map `M → Γ(Spf A, i^* M~)` is `M → Γ(Spec A, M~)` followed by the unit. The
preimage of `⊤` under `i` is `⊤` by definition, so both sides are sections over `⊤`. -/
theorem toGlobalSections_apply (m : M) :
    toGlobalSections M m = unitApp M ⊤ (tilde.toOpen (R := .of A) M ⊤ m) :=
  (rfl)

/-- The canonical map `M → Γ(Spf A, i^* M~)` is natural in `M`. -/
@[simp]
theorem sectionsFunctor_map_toGlobalSections {M N : ModuleCat.{u} A} (g : M ⟶ N) (m : M) :
    (Modules.sectionsFunctor (ofSpf A) ⊤).map ((pullbackTilde A).map g) (toGlobalSections M m) =
      toGlobalSections N (g m) := by
  rw [toGlobalSections_apply, toGlobalSections_apply]
  -- the preimage of `⊤` under `i` is `⊤` by definition
  exact (sectionsFunctor_map_unitApp g ⊤ _).trans
    (congrArg (unitApp N ⊤) (AlgebraicGeometry.tilde_map_val_app_toOpen (R := .of A) g ⊤ m))

/-- Two morphisms out of `i^* M~` are equal if they agree on the global sections given by the
elements of `M`. The ring `A` need not be noetherian. -/
theorem hom_ext {M : ModuleCat.{u} A} {F : (ofSpf A).Modules} {φ ψ : (pullbackTilde A).obj M ⟶ F}
    (h : ∀ m : M, (Modules.sectionsFunctor (ofSpf A) ⊤).map φ (toGlobalSections M m) =
      (Modules.sectionsFunctor (ofSpf A) ⊤).map ψ (toGlobalSections M m)) : φ = ψ := by
  let adj := SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom (ofSpfToSpec A))
  let G := (Spec (.of A)).toFormalSchemeModulesEquiv.inverse.obj (tilde (R := .of A) M)
  -- The adjoint `M~ ⟶ i_* F` of `χ` sends the section of `M~` given by `m` to the value of `χ` on
  -- the section of `i^* M~` given by `m`. By definition, `i^* M~` is the inverse image of `G`, and
  -- sections of `i_* F` over `⊤` are sections of `F` over `⊤`.
  have key (χ : (pullbackTilde A).obj M ⟶ F) (m : M) :
      (adj.homEquiv G F χ).val.app (op ⊤) (tilde.toOpen (R := .of A) M ⊤ m) =
        (Modules.sectionsFunctor (ofSpf A) ⊤).map χ (toGlobalSections M m) := by
    refine (congrArg (fun k ↦ k.val.app (op ⊤) (tilde.toOpen (R := .of A) M ⊤ m))
      (adj.homEquiv_unit G F χ)).trans ?_
    rw [toGlobalSections_apply, unitApp_apply]
    exact (SheafOfModules.openSectionsFunctor_map_apply (U := ⊤) χ _).symm
  exact (adj.homEquiv G F).injective <| AlgebraicGeometry.tilde_hom_ext (R := .of A) fun m ↦
    (key φ m).trans ((h m).trans (key ψ m).symm)

/-- The isomorphism `A^Δ ≅ 𝒪` sends the global section given by `a ∈ A` to the global function `a`
of `Spf A`. As these sections generate `A^Δ`, this determines the isomorphism. -/
@[simp]
theorem sectionsFunctor_map_pullbackTildeSelfIso_hom_toGlobalSections (a : A) :
    (Modules.sectionsFunctor (ofSpf A) ⊤).map (pullbackTildeSelfIso A).hom
      (toGlobalSections (.of A A) a) = (topSectionsIso A).inv a := by
  let φ := toRingCatSheafHom (ofSpfToSpec A)
  let G := (Spec (.of A)).toFormalSchemeModulesEquiv.inverse.obj (tilde (R := .of A) (.of A A))
  let adj := SheafOfModules.pullbackPushforwardAdjunction φ
  -- `A~` is by definition the structure sheaf of `Spec A`
  let t : G ⟶ SheafOfModules.unit _ := (tildeSelf (R := .of A)).hom
  have h : adj.unit.app G ≫ (SheafOfModules.pushforward φ).map
      ((SheafOfModules.pullback φ).map t ≫ SheafOfModules.pullbackObjUnitToUnit φ) =
        t ≫ SheafOfModules.unitToPushforwardObjUnit φ :=
    (adj.homEquiv_unit _ _ _).symm.trans ((adj.homEquiv_naturality_left t _).trans
      (congrArg (t ≫ ·)
        (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit φ)))
  have hs : (pullbackTildeSelfIso A).hom =
      (SheafOfModules.pullback φ).map t ≫ SheafOfModules.pullbackObjUnitToUnit φ :=
    congrArg (_ ≫ ·) (Modules.pullbackObjUnitIso_hom _)
  -- the section of `A~` given by `a` is by definition the constant function `a` on `Spec A`
  have ha : t.val.app (op ⊤) (tilde.toOpen (R := .of A) (.of A A) ⊤ a) =
      (Scheme.ΓSpecIso (.of A)).inv a := rfl
  rw [hs]
  refine (congrArg _ ((toGlobalSections_apply (.of A A) a).trans
    (unitApp_apply (.of A A) ⊤ _))).trans ?_
  refine (SheafOfModules.openSectionsFunctor_map_apply (U := ⊤) _ _).trans ?_
  -- evaluate `h` at that section; sections of `i_* 𝒪` over `⊤` are by definition those of `𝒪`
  refine (congrArg (fun k ↦ k.val.app (op ⊤) (tilde.toOpen (R := .of A) (.of A A) ⊤ a)) h).trans ?_
  exact (congrArg _ ha).trans ((SheafOfModules.unitToPushforwardObjUnit_val_app_apply φ _).trans
    (ofSpfToSpec_c_app_top a))

/-- The isomorphism `𝒪 ≅ A^Δ` sends the global function `a` of `Spf A` to the global section given
by `a ∈ A`. -/
@[simp]
theorem sectionsFunctor_map_pullbackTildeSelfIso_inv_topSectionsIso_inv (a : A) :
    (Modules.sectionsFunctor (ofSpf A) ⊤).map (pullbackTildeSelfIso A).inv
      ((topSectionsIso A).inv a) = toGlobalSections (.of A A) a := by
  rw [← sectionsFunctor_map_pullbackTildeSelfIso_hom_toGlobalSections]
  exact ((Modules.sectionsFunctor (ofSpf A) ⊤).mapIso (pullbackTildeSelfIso A)).hom_inv_id_apply _

end pullbackTilde

section Noetherian

variable [IsNoetherianRing A]

/-- For a noetherian adic ring `A`, the functor `M ↦ i^* M~` is left exact, since `i` is flat. It is
also right exact, being a left adjoint. -/
instance : PreservesFiniteLimits (pullbackTilde A) := by
  dsimp only [pullbackTilde]
  infer_instance

/-- The functor `M ↦ M^Δ` from finite modules over a noetherian adic ring `A` to coherent
`𝒪`-modules on `Spf A` (EGA I, Ch. I, 10.10.1): the inverse image of the coherent sheaf `M~` along
`Spf A ⟶ Spec A`. -/
-- The body is exposed so that `completedTilde_map_hom` typechecks.
@[expose] noncomputable def completedTilde : FGModuleCat.{u} A ⥤ (ofSpf A).Coh :=
  ObjectProperty.lift _ (forget₂ (FGModuleCat A) (ModuleCat A) ⋙ pullbackTilde A) fun M ↦ by
    have : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
    exact isFinitePresentation_pullbackTilde_obj M.obj

/-- Forgetting coherence, `M ↦ M^Δ` is the functor `M ↦ i^* M~`. -/
theorem completedTilde_comp_ι :
    completedTilde A ⋙ Coh.ι (ofSpf A) =
      forget₂ (FGModuleCat A) (ModuleCat A) ⋙ pullbackTilde A :=
  (rfl)

@[simp]
theorem completedTilde_obj_obj (M : FGModuleCat.{u} A) :
    ((completedTilde A).obj M).obj = (pullbackTilde A).obj M.obj :=
  (rfl)

@[simp]
theorem completedTilde_map_hom {M N : FGModuleCat.{u} A} (g : M ⟶ N) :
    ((completedTilde A).map g).hom = (pullbackTilde A).map g.hom :=
  (rfl)

instance : (completedTilde A).Additive where
  map_add {_ _ g h} :=
    ObjectProperty.hom_ext _ ((pullbackTilde A).map_add (f := g.hom) (g := h.hom))

/-- `M ↦ M^Δ` is left exact as a functor into all `𝒪`-modules on `Spf A`. -/
instance : PreservesFiniteLimits (completedTilde A ⋙ Coh.ι (ofSpf A)) :=
  inferInstanceAs (PreservesFiniteLimits (forget₂ (FGModuleCat A) (ModuleCat A) ⋙ pullbackTilde A))

/-- `M ↦ M^Δ` is right exact as a functor into all `𝒪`-modules on `Spf A`. -/
instance : PreservesFiniteColimits (completedTilde A ⋙ Coh.ι (ofSpf A)) :=
  inferInstanceAs
    (PreservesFiniteColimits (forget₂ (FGModuleCat A) (ModuleCat A) ⋙ pullbackTilde A))

/-- The functor `M ↦ M^Δ` into the category of coherent modules on `Spf A` is left exact. -/
instance : PreservesFiniteLimits (completedTilde A) :=
  preservesFiniteLimits_of_reflects_of_preserves _ (Coh.ι (ofSpf A))

/-- The functor `M ↦ M^Δ` into the category of coherent modules on `Spf A` is right exact. -/
instance : PreservesFiniteColimits (completedTilde A) :=
  preservesFiniteColimits_of_reflects_of_preserves _ (Coh.ι (ofSpf A))

end Noetherian

end TauCeti.FormalScheme.Spf
