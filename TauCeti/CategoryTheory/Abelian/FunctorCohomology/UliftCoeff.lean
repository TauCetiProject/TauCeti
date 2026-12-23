/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import TauCeti.CategoryTheory.Subfunctor.RelativeFree
public import TauCeti.Algebra.Homology.Ext.EquivFor

/-!
# Raising the universe of coefficient functors

Main's excision and derived-completeness theorems for `Ext` between functors `C ⥤ AddCommGrpCat`
need the coefficients and the presheaves `V : C ⥤ Type _` in a universe large enough for the
coproducts over the points of `C`. For a large index category `C` (Hodge pairs, test rings) the
natural objects live one universe too low. This file raises them.

Whiskering by `AddCommGrpCat.uliftFunctor` (resp. `ModuleCat.uliftFunctor`) is exact and fully
faithful, so Mathlib's `Abelian.Ext.mapExactFunctor` carries `Ext` classes along it, compatibly
with Yoneda products (`Ext.mapExactFunctor_comp`), classes of degree `0`
(`Ext.mapExactFunctor_mk₀`) and connecting classes (`Ext.mapExactFunctor_extClass`), and
bijectively in degree `0`. Raising commutes with relative free functors: the raised
`ℤ[V] / ℤ[U]` is `ℤ[V ⋙ uliftFunctor] / ℤ[U.ulift]`, compatibly with `relativeFreeMap`, so
excision at the large universe applies to raised classes.

## Main definitions

* `CategoryTheory.Functor.uliftCoeff C`, `CategoryTheory.Functor.uliftCoeffModule C R`:
  whiskering by `AddCommGrpCat.uliftFunctor` and `ModuleCat.uliftFunctor`.
* `AddCommGrpCat.freeCompUliftFunctorIso`: `ULift ℤ[X] ≅ ℤ[ULift X]`, naturally in `X`.
* `CategoryTheory.Subfunctor.ulift`: a subfunctor of `V`, seen in `V ⋙ uliftFunctor`.
* `CategoryTheory.Subfunctor.uliftCoeffRelFreeIso`: the raised `ℤ[V] / ℤ[U]` is
  `ℤ[V ⋙ uliftFunctor] / ℤ[U.ulift]`.

## Main results

* `CategoryTheory.Functor.fullyFaithfulUliftCoeff`, `fullyFaithfulUliftCoeffModule`.
* `CategoryTheory.Subfunctor.uliftCoeff_map_relativeFreeMap`,
  `CategoryTheory.Subfunctor.isExtEquivFor_uliftCoeff_map_relativeFreeMap_iff`: compatibility with
  `relativeFreeMap`, and the resulting transfer of `IsExtEquivFor`.
* `CategoryTheory.Abelian.Ext.uliftCoeff_bijective_zero`: raising is bijective in degree `0`.
* `ModuleCat.isLocalizedModule_restrictScalars_uliftFunctor_map`: raising the universe, and
  restricting scalars to `ULift R`, preserves localizations of modules.
-/

@[expose] public section

open CategoryTheory Limits

universe t t' w s v u

namespace AddCommGrpCat

/-- Raising the universe commutes with taking free abelian groups:
`ULift (ℤ[X]) ≅ ℤ[ULift X]`, naturally in `X`. -/
noncomputable def freeCompUliftFunctorIso :
    free.{s} ⋙ uliftFunctor.{w, s} ≅ CategoryTheory.uliftFunctor.{w, s} ⋙ free.{max s w} :=
  NatIso.ofComponents
    (fun X ↦
      (AddEquiv.ulift.trans (FreeAddCommGroup.equivOfEquiv Equiv.ulift.symm)).toAddCommGrpIso)
    fun {X Y} f ↦ by
      ext ⟨x⟩
      induction x using FreeAddCommGroup.induction_on with
      | zero => exact (map_zero _).trans (map_zero _).symm
      | of a => rfl
      | neg a h =>
        exact ((map_neg _ (ULift.up (FreeAddCommGroup.of a))).trans (congrArg _ h)).trans
          (map_neg _ _).symm
      | add a b ha hb =>
        exact ((map_add _ (ULift.up a) (ULift.up b)).trans (congrArg₂ _ ha hb)).trans
          (map_add _ _ _).symm

end AddCommGrpCat

namespace ModuleCat

/-- Raising the universe of a localization of `R`-modules away from `a`, and restricting scalars to
`ULift R`, gives a localization away from `ULift.up a`. -/
lemma isLocalizedModule_restrictScalars_uliftFunctor_map {R : Type s} [CommRing R] {a : R}
    {X Y : ModuleCat.{s} R} (g : X ⟶ Y) (h : IsLocalizedModule (.powers a) g.hom) :
    IsLocalizedModule (.powers (ULift.up.{w} a))
      ((restrictScalars (ULift.ringEquiv (R := R)).toRingHom).map
        ((uliftFunctor.{w} R).map g)).hom := by
  refine ⟨fun x ↦ ?_, fun y ↦ ?_, fun {x₁ x₂} hx ↦ ?_⟩
  · obtain ⟨_, n, rfl⟩ := x
    rw [Module.End.isUnit_iff]
    have := (Module.End.isUnit_iff _).1 (h.map_units ⟨a ^ n, n, rfl⟩)
    exact ULift.up_bijective.comp (this.comp ULift.down_bijective)
  · obtain ⟨⟨m, _, n, rfl⟩, hm⟩ := IsLocalizedModule.surj (.powers a) g.hom y.down
    exact ⟨⟨ULift.up m, ⟨_, n, rfl⟩⟩, congrArg ULift.up hm⟩
  · obtain ⟨⟨_, n, rfl⟩, hc⟩ := h.exists_of_eq (congrArg ULift.down hx)
    exact ⟨⟨_, n, rfl⟩, congrArg ULift.up hc⟩

end ModuleCat

namespace CategoryTheory

namespace Functor

variable (C : Type u) [Category.{v} C]

/-- Whiskering functors to abelian groups by `AddCommGrpCat.uliftFunctor`. -/
abbrev uliftCoeff : (C ⥤ AddCommGrpCat.{s}) ⥤ (C ⥤ AddCommGrpCat.{max s w}) :=
  (whiskeringRight C _ _).obj AddCommGrpCat.uliftFunctor.{w, s}

/-- Whiskering functors to `R`-modules by `ModuleCat.uliftFunctor`. -/
abbrev uliftCoeffModule (R : Type s) [Ring R] :
    (C ⥤ ModuleCat.{s} R) ⥤ (C ⥤ ModuleCat.{max s w} R) :=
  (whiskeringRight C _ _).obj (ModuleCat.uliftFunctor.{w, s} R)

example : (uliftCoeff.{w, s} C).Additive := inferInstance

/-- Whiskering by `AddCommGrpCat.uliftFunctor` preserves finite limits. Stated explicitly: for
large `C` the general instance for whiskering is found at universes the kernel rejects. -/
instance (priority := high) : PreservesFiniteLimits (uliftCoeff.{w, s} C) where
  preservesFiniteLimits J _ _ := by
    have := PreservesFiniteLimits.preservesFiniteLimits (F := AddCommGrpCat.uliftFunctor.{w, s}) J
    infer_instance

/-- Whiskering by `AddCommGrpCat.uliftFunctor` preserves finite colimits. -/
instance (priority := high) : PreservesFiniteColimits (uliftCoeff.{w, s} C) where
  preservesFiniteColimits J _ _ := by
    have := PreservesFiniteColimits.preservesFiniteColimits
      (F := AddCommGrpCat.uliftFunctor.{w, s}) J
    infer_instance

/-- Whiskering by `ModuleCat.uliftFunctor` preserves finite limits. -/
instance (R : Type s) [Ring R] : PreservesFiniteLimits (uliftCoeffModule.{w} C R) where
  preservesFiniteLimits J _ _ := by
    have := PreservesFiniteLimits.preservesFiniteLimits (F := ModuleCat.uliftFunctor.{w, s} R) J
    infer_instance

/-- Whiskering by `ModuleCat.uliftFunctor` preserves finite colimits. -/
instance (R : Type s) [Ring R] : PreservesFiniteColimits (uliftCoeffModule.{w} C R) where
  preservesFiniteColimits J _ _ := by
    have := PreservesFiniteColimits.preservesFiniteColimits (F := ModuleCat.uliftFunctor.{w, s} R) J
    infer_instance

example (R : Type s) [Ring R] : (uliftCoeffModule.{w} C R).Additive := inferInstance

/-- Whiskering by `AddCommGrpCat.uliftFunctor` is fully faithful. -/
noncomputable def fullyFaithfulUliftCoeff : (uliftCoeff.{w, s} C).FullyFaithful :=
  AddCommGrpCat.uliftFunctorFullyFaithful.whiskeringRight C

/-- Whiskering by `ModuleCat.uliftFunctor` is fully faithful. -/
noncomputable def fullyFaithfulUliftCoeffModule (R : Type s) [Ring R] :
    (uliftCoeffModule.{w} C R).FullyFaithful :=
  (ModuleCat.fullyFaithfulUliftFunctor R).whiskeringRight C

variable {C}

/-- Raising the coefficients of `ℤ[V]` gives `ℤ[V ⋙ uliftFunctor]`. -/
noncomputable def uliftCoeffFreeIso (V : C ⥤ Type s) :
    (uliftCoeff.{w} C).obj (V ⋙ AddCommGrpCat.free) ≅
      (V ⋙ CategoryTheory.uliftFunctor.{w}) ⋙ AddCommGrpCat.free :=
  isoWhiskerLeft V AddCommGrpCat.freeCompUliftFunctorIso

end Functor

namespace Subfunctor

variable {C : Type u} [Category.{v} C] {V V' : C ⥤ Type s}

/-- The subfunctor `U` of `V`, seen in `V ⋙ uliftFunctor`. -/
def ulift (U : Subfunctor V) : Subfunctor (V ⋙ uliftFunctor.{w}) where
  obj c := {x | x.down ∈ U.obj c}
  map f _ hx := U.map f hx

/-- A section lies in `U.ulift` exactly when its `down` lies in `U`. -/
@[simp]
lemma mem_ulift_obj_iff (U : Subfunctor V) {c : C} (x : ULift.{w} (V.obj c)) :
    x ∈ (U.ulift.{w}).obj c ↔ x.down ∈ U.obj c :=
  Iff.rfl

/-- The functor of the subfunctor `U.ulift` is `U ⋙ uliftFunctor`. -/
def uliftToFunctorIso (U : Subfunctor V) :
    (U.ulift.{w}).toFunctor ≅ U.toFunctor ⋙ uliftFunctor.{w} :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun x := ⟨⟨x.val.down, x.property⟩⟩
      invFun x := ⟨⟨x.down.val⟩, x.down.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ ↦ rfl

/-- `uliftToFunctorIso` is compatible with the inclusions into `V ⋙ uliftFunctor`. -/
@[reassoc (attr := simp)]
lemma uliftToFunctorIso_hom_whiskerRight_ι (U : Subfunctor V) :
    (U.uliftToFunctorIso.{w}).hom ≫ Functor.whiskerRight U.ι uliftFunctor.{w} = (U.ulift.{w}).ι :=
  rfl

/-- A map of pairs `(V', U') ⟶ (V, U)` raises to a map of the raised pairs. -/
lemma ulift_le_preimage {U' : Subfunctor V'} {U : Subfunctor V} {u : V' ⟶ V}
    (h : U' ≤ U.preimage u) :
    U'.ulift.{w} ≤ (U.ulift.{w}).preimage (Functor.whiskerRight u uliftFunctor.{w}) :=
  fun _ _ hx ↦ h _ hx

/-- `uliftCoeffFreeIso` is natural in the functor `V`. -/
@[reassoc]
lemma uliftCoeff_map_whiskerRight_free_comp_uliftCoeffFreeIso_hom (u : V' ⟶ V) :
    (Functor.uliftCoeff.{w} C).map (Functor.whiskerRight u AddCommGrpCat.free) ≫
        (Functor.uliftCoeffFreeIso V).hom =
      (Functor.uliftCoeffFreeIso V').hom ≫
        Functor.whiskerRight (Functor.whiskerRight u uliftFunctor.{w}) AddCommGrpCat.free := by
  ext c : 2
  exact AddCommGrpCat.freeCompUliftFunctorIso.hom.naturality (u.app c)

/-- The comparison isomorphism on `ℤ[U]` used to raise `ℤ[V] / ℤ[U]`. -/
noncomputable def uliftCoeffFreeSubIso (U : Subfunctor V) :
    (Functor.uliftCoeff.{w} C).obj (U.toFunctor ⋙ AddCommGrpCat.free) ≅
      (U.ulift.{w}).toFunctor ⋙ AddCommGrpCat.free :=
  Functor.uliftCoeffFreeIso U.toFunctor ≪≫
    Functor.isoWhiskerRight U.uliftToFunctorIso.symm AddCommGrpCat.free

/-- Raising `ℤ[U] ⟶ ℤ[V]` gives `ℤ[U.ulift] ⟶ ℤ[V ⋙ uliftFunctor]`. -/
lemma uliftCoeff_map_whiskerRight_ι_comp_uliftCoeffFreeIso_hom (U : Subfunctor V) :
    (Functor.uliftCoeff.{w} C).map (Functor.whiskerRight U.ι AddCommGrpCat.free) ≫
        (Functor.uliftCoeffFreeIso V).hom =
      (uliftCoeffFreeSubIso.{w} U).hom ≫
        Functor.whiskerRight (U.ulift.{w}).ι AddCommGrpCat.free := by
  have h : U.uliftToFunctorIso.{w}.inv ≫ (U.ulift.{w}).ι =
      Functor.whiskerRight U.ι uliftFunctor.{w} := by
    rw [Iso.inv_comp_eq, uliftToFunctorIso_hom_whiskerRight_ι]
  rw [uliftCoeffFreeSubIso, Iso.trans_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom,
    Category.assoc, ← Functor.whiskerRight_comp, h]
  exact uliftCoeff_map_whiskerRight_free_comp_uliftCoeffFreeIso_hom U.ι

/-- Raising the coefficients of `ℤ[V] / ℤ[U]` gives `ℤ[V ⋙ uliftFunctor] / ℤ[U.ulift]`. -/
noncomputable def uliftCoeffRelFreeIso (U : Subfunctor V) :
    (Functor.uliftCoeff.{w} C).obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)) ≅
      cokernel (Functor.whiskerRight (U.ulift.{w}).ι AddCommGrpCat.free) :=
  PreservesCokernel.iso (Functor.uliftCoeff.{w} C) _ ≪≫
    cokernel.mapIso _ _ (uliftCoeffFreeSubIso U) (Functor.uliftCoeffFreeIso V)
      (uliftCoeff_map_whiskerRight_ι_comp_uliftCoeffFreeIso_hom U)

/-- `uliftCoeffRelFreeIso` is induced by `uliftCoeffFreeIso` on cokernel projections. -/
@[reassoc]
lemma uliftCoeff_map_π_comp_uliftCoeffRelFreeIso_hom (U : Subfunctor V) :
    (Functor.uliftCoeff.{w} C).map (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)) ≫
      (uliftCoeffRelFreeIso.{w} U).hom =
      (Functor.uliftCoeffFreeIso V).hom ≫
        cokernel.π (Functor.whiskerRight (U.ulift.{w}).ι AddCommGrpCat.free) := by
  rw [uliftCoeffRelFreeIso, Iso.trans_hom, PreservesCokernel.π_iso_hom_assoc, cokernel.mapIso_hom]
  simp

/-- Raising coefficients carries `Subfunctor.relativeFreeMap` to the `relativeFreeMap` of the
raised pairs. -/
lemma uliftCoeff_map_relativeFreeMap (U' : Subfunctor V') (U : Subfunctor V) (u : V' ⟶ V)
    (h : U' ≤ U.preimage u) :
    (Functor.uliftCoeff.{w} C).map (U'.relativeFreeMap U u h) ≫ (uliftCoeffRelFreeIso.{w} U).hom =
      (uliftCoeffRelFreeIso.{w} U').hom ≫
        (U'.ulift.{w}).relativeFreeMap U.ulift (Functor.whiskerRight u uliftFunctor.{w})
          (ulift_le_preimage h) := by
  rw [← cancel_epi ((Functor.uliftCoeff.{w} C).map (cokernel.π _)), ← Functor.map_comp_assoc,
    π_comp_relativeFreeMap, Functor.map_comp_assoc,
    uliftCoeff_map_π_comp_uliftCoeffRelFreeIso_hom,
    uliftCoeff_map_π_comp_uliftCoeffRelFreeIso_hom_assoc, π_comp_relativeFreeMap]
  rw [uliftCoeff_map_whiskerRight_free_comp_uliftCoeffFreeIso_hom_assoc]

/-- `relativeFreeMap` with raised coefficients is an equivalence for `F` exactly when the
`relativeFreeMap` of the raised pairs is. Main's excision applies to the latter. -/
lemma isExtEquivFor_uliftCoeff_map_relativeFreeMap_iff
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max s w})] (F : C ⥤ AddCommGrpCat.{max s w})
    (U' : Subfunctor V') (U : Subfunctor V) (u : V' ⟶ V) (h : U' ≤ U.preimage u) :
    IsExtEquivFor.{t} F ((Functor.uliftCoeff.{w} C).map (U'.relativeFreeMap U u h)) ↔
      IsExtEquivFor.{t} F ((U'.ulift.{w}).relativeFreeMap U.ulift
        (Functor.whiskerRight u uliftFunctor.{w}) (ulift_le_preimage h)) := by
  rw [← (isExtEquivFor_of_isIso (F := F) (uliftCoeffRelFreeIso.{w} U).hom).comp_iff_left,
    uliftCoeff_map_relativeFreeMap,
    (isExtEquivFor_of_isIso (F := F) (uliftCoeffRelFreeIso.{w} U').hom).comp_iff_right]

end Subfunctor

namespace Abelian.Ext

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{s})]
  [HasExt.{t'} (C ⥤ AddCommGrpCat.{max s w})]

/-- Raising coefficients is bijective on classes of degree `0`. -/
lemma uliftCoeff_bijective_zero (M N : C ⥤ AddCommGrpCat.{s}) :
    Function.Bijective
      (Ext.mapExactFunctor.{t, t'} (Functor.uliftCoeff.{w} C) (X := M) (Y := N) (n := 0)) := by
  rw [mapExactFunctor₀]
  exact homEquiv₀.symm.bijective.comp
    (((Functor.fullyFaithfulUliftCoeff.{w} C).map_bijective M N).comp homEquiv₀.bijective)

end Abelian.Ext

end CategoryTheory
