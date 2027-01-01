/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import TauCeti.Algebra.Category.Grp.Adjunctions
public import TauCeti.Algebra.Category.ModuleCat.Basic
public import TauCeti.Algebra.Homology.Ext.EquivFor.Basic
public import TauCeti.CategoryTheory.Subfunctor.RelativeFree
public import TauCeti.CategoryTheory.Subfunctor.Ulift
import TauCeti.Algebra.Homology.Ext.Map.DegreeZero

/-!
# Raising the universe of coefficient functors

Excision (`CategoryTheory.Subfunctor.IsDenseFor.isExtEquivFor_relativeFreeMap`,
`CategoryTheory.isExtEquivFor_relFreeMap_of_isZariskiLocallyTop`) and derived completeness for
`Ext` between functors `C ⥤ AddCommGrpCat` need the coefficients and the presheaves
`V : C ⥤ Type _` in a universe large enough for the coproducts over the points of `C`. For a large
index category `C` (Hodge pairs, test rings) the natural objects live one universe too low. This
file raises them.

Whiskering by `AddCommGrpCat.uliftFunctor` is exact, and fully faithful by Mathlib's
`Functor.FullyFaithful.whiskeringRight`, so Mathlib's
`Abelian.Ext.mapExactFunctor` carries `Ext` classes along it, compatibly with Yoneda products
(`Ext.mapExactFunctor_comp`), classes of degree `0` (`Ext.mapExactFunctor_mk₀`) and connecting
classes (`Ext.mapExactFunctor_extClass`), and bijectively in degree `0`. Raising commutes with
relative free functors: the raised `ℤ[V] / ℤ[U]` is `ℤ[V ⋙ uliftFunctor] / ℤ[U.ulift]`, compatibly
with `relativeFreeMap`, so excision at the large universe applies to raised classes.

## Main definitions

* `CategoryTheory.Functor.uliftCoeff C`: whiskering by `AddCommGrpCat.uliftFunctor`.
* `CategoryTheory.Functor.uliftCoeffZeroIso`: raising to the universe of the coefficients changes
  nothing.
* `CategoryTheory.Functor.uliftCoeffFreeIso`: the raised `ℤ[V]` is `ℤ[V ⋙ uliftFunctor]`.
* `CategoryTheory.Subfunctor.uliftCoeffFreeSubIso`: the raised `ℤ[U]` is `ℤ[U.ulift]`, compatibly
  with `ℤ[U] ⟶ ℤ[V]`
  (`CategoryTheory.Subfunctor.uliftCoeff_map_whiskerRight_ι_comp_uliftCoeffFreeIso_hom`).
* `CategoryTheory.Subfunctor.uliftCoeffRelFreeIso`: the raised `ℤ[V] / ℤ[U]` is
  `ℤ[V ⋙ uliftFunctor] / ℤ[U.ulift]`.

## Main results

* `CategoryTheory.Functor.uliftCoeff_map_whiskerLeft`,
  `CategoryTheory.Functor.uliftCoeff_map_whiskerRight`: raising commutes with restriction along a
  functor and along a natural transformation of functors.
* `CategoryTheory.Functor.uliftCoeff_obj_moduleCoeff`,
  `CategoryTheory.Functor.uliftCoeff_map_moduleScalarAction`: for a module-valued functor, raising
  the underlying additive coefficients agrees with lifting the modules, compatibly with scalars.
* `CategoryTheory.Subfunctor.uliftCoeff_map_relativeFreeMap`,
  `CategoryTheory.Subfunctor.isExtEquivFor_uliftCoeff_map_relativeFreeMap_iff`: compatibility with
  `relativeFreeMap`, and the resulting transfer of `IsExtEquivFor`.
* `CategoryTheory.Abelian.Ext.mapExactFunctor_uliftCoeff_bijective_zero`: raising is bijective on
  `Ext` classes of degree `0`.
-/

public section

open CategoryTheory Limits

universe t t' w s v u v' u'

namespace CategoryTheory

namespace Functor

variable (C : Type u) [Category.{v} C]

/-- Whiskering functors to abelian groups by `AddCommGrpCat.uliftFunctor`. -/
abbrev uliftCoeff : (C ⥤ AddCommGrpCat.{s}) ⥤ (C ⥤ AddCommGrpCat.{max s w}) :=
  (whiskeringRight C _ _).obj AddCommGrpCat.uliftFunctor.{w, s}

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

variable {C}

/-- Raising coefficients commutes with restriction along a functor `φ`. -/
lemma uliftCoeff_map_whiskerLeft {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C)
    {F G : C ⥤ AddCommGrpCat.{s}} (γ : F ⟶ G) :
    (uliftCoeff.{w} C').map (φ.whiskerLeft γ) = φ.whiskerLeft ((uliftCoeff.{w} C).map γ) :=
  rfl

/-- Raising coefficients commutes with restriction along a natural transformation `η : φ ⟶ ψ`. -/
lemma uliftCoeff_map_whiskerRight {C' : Type u'} [Category.{v'} C'] {φ ψ : C' ⥤ C} (η : φ ⟶ ψ)
    (F : C ⥤ AddCommGrpCat.{s}) :
    (uliftCoeff.{w} C').map (whiskerRight η F) = whiskerRight η ((uliftCoeff.{w} C).obj F) :=
  rfl

/-- Lifting the underlying additive coefficients agrees with taking the additive coefficients of
the lifted module functor. -/
theorem uliftCoeff_obj_moduleCoeff {S : Type*} [Ring S] (Φ : C ⥤ ModuleCat.{s} S) :
    (uliftCoeff.{w} C).obj (moduleCoeff Φ) = moduleCoeff (Φ ⋙ ModuleCat.uliftFunctor.{w} S) :=
  (rfl)

/-- Raising the universe of the additive coefficients carries the scalar map of `Φ` to the
scalar map of its universe lift as a module-valued functor. The common source and target are
identified by `Functor.uliftCoeff_obj_moduleCoeff`. -/
theorem uliftCoeff_map_moduleScalarAction {S : Type*} [Ring S] (Φ : C ⥤ ModuleCat.{s} S) (a : S) :
    (uliftCoeff.{w} C).map (moduleScalarAction Φ a).asHom =
      (moduleScalarAction (Φ ⋙ ModuleCat.uliftFunctor.{w} S) a).asHom := by
  refine NatTrans.ext (funext fun A ↦ ?_)
  ext x : 2
  rw [Functor.whiskeringRight_obj_map, Functor.whiskerRight_app, AddCommGrpCat.uliftFunctor_map]
  have hleft := Functor.moduleScalarAction_app_apply Φ a A x.down
  have hright := Functor.moduleScalarAction_app_apply (Φ ⋙ ModuleCat.uliftFunctor.{w} S) a A x
  have hdown := ULift.smul_down (α := Φ.obj A) x a
  exact ULift.ext (hleft.trans ((congrArg ULift.down hright).trans hdown).symm)

/-- Raising coefficients to their own universe changes nothing: `(uliftCoeff.{0} C).obj F ≅ F`. -/
noncomputable def uliftCoeffZeroIso (F : C ⥤ AddCommGrpCat.{s}) : (uliftCoeff.{0} C).obj F ≅ F :=
  NatIso.ofComponents fun _ ↦ AddEquiv.ulift.toAddCommGrpIso

/-- `uliftCoeffZeroIso` sends a raised element to the element itself. -/
lemma uliftCoeffZeroIso_hom_app_apply (F : C ⥤ AddCommGrpCat.{s}) {c : C}
    (x : ULift.{0} (F.obj c)) : (uliftCoeffZeroIso F).hom.app c x = x.down :=
  (rfl)

/-- The inverse of `uliftCoeffZeroIso` raises an element. -/
lemma uliftCoeffZeroIso_inv_app_apply (F : C ⥤ AddCommGrpCat.{s}) {c : C} (x : F.obj c) :
    (uliftCoeffZeroIso F).inv.app c x = ULift.up x :=
  (rfl)

/-- Raising the coefficients of `ℤ[V]` gives `ℤ[V ⋙ uliftFunctor]`. -/
noncomputable def uliftCoeffFreeIso (V : C ⥤ Type s) :
    (uliftCoeff.{w} C).obj (V ⋙ AddCommGrpCat.free) ≅
      (V ⋙ CategoryTheory.uliftFunctor.{w}) ⋙ AddCommGrpCat.free :=
  isoWhiskerLeft V AddCommGrpCat.freeCompUliftFunctorIso

/-- `uliftCoeffFreeIso` sends the raised generator of a point `x` to the generator of the raised
point. Not `@[simp]`: `simp` first unfolds the types of the elements by
`AddCommGrpCat.free_obj_coe`. -/
lemma uliftCoeffFreeIso_hom_app_up_of (V : C ⥤ Type s) {c : C} (x : V.obj c) :
    (uliftCoeffFreeIso.{w} V).hom.app c (ULift.up (FreeAddCommGroup.of x)) =
      FreeAddCommGroup.of (ULift.up.{w} x) :=
  AddCommGrpCat.freeCompUliftFunctorIso_hom_app_up_of x

/-- The inverse of `uliftCoeffFreeIso` sends the generator of a raised point `x` to the raised
generator of the point. Not `@[simp]`: `simp` first unfolds the types of the elements by
`AddCommGrpCat.free_obj_coe`. -/
lemma uliftCoeffFreeIso_inv_app_of (V : C ⥤ Type s) {c : C} (x : ULift.{w} (V.obj c)) :
    (uliftCoeffFreeIso.{w} V).inv.app c (FreeAddCommGroup.of x) =
      ULift.up (FreeAddCommGroup.of x.down) :=
  AddCommGrpCat.freeCompUliftFunctorIso_inv_app_of x

/-- `uliftCoeffFreeIso` is natural in the functor `V`. -/
@[reassoc]
lemma uliftCoeff_map_whiskerRight_free_comp_uliftCoeffFreeIso_hom {V V' : C ⥤ Type s} (u : V' ⟶ V) :
    (uliftCoeff.{w} C).map (whiskerRight u AddCommGrpCat.free) ≫
        (uliftCoeffFreeIso V).hom =
      (uliftCoeffFreeIso V').hom ≫
        whiskerRight (whiskerRight u CategoryTheory.uliftFunctor.{w}) AddCommGrpCat.free := by
  ext c : 2
  exact AddCommGrpCat.freeCompUliftFunctorIso.hom.naturality (u.app c)

end Functor

namespace Subfunctor

variable {C : Type u} [Category.{v} C] {V V' : C ⥤ Type s}

/-- Raising the coefficients of `ℤ[U]` gives `ℤ[U.ulift]`, for a subfunctor `U` of `V`. -/
noncomputable def uliftCoeffFreeSubIso (U : Subfunctor V) :
    (Functor.uliftCoeff.{w} C).obj (U.toFunctor ⋙ AddCommGrpCat.free) ≅
      (U.ulift.{w}).toFunctor ⋙ AddCommGrpCat.free :=
  Functor.uliftCoeffFreeIso U.toFunctor ≪≫
    Functor.isoWhiskerRight U.uliftToFunctorIso.symm AddCommGrpCat.free

/-- Raising `ℤ[U] ⟶ ℤ[V]` gives `ℤ[U.ulift] ⟶ ℤ[V ⋙ uliftFunctor]`. -/
@[reassoc]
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
  exact Functor.uliftCoeff_map_whiskerRight_free_comp_uliftCoeffFreeIso_hom U.ι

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
  rw [Functor.uliftCoeff_map_whiskerRight_free_comp_uliftCoeffFreeIso_hom_assoc]

/-- `relativeFreeMap` with raised coefficients is an equivalence for `F` exactly when the
`relativeFreeMap` of the raised pairs is.
`CategoryTheory.isExtEquivFor_relFreeMap_of_isZariskiLocallyTop` applies to the latter. -/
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
lemma mapExactFunctor_uliftCoeff_bijective_zero (M N : C ⥤ AddCommGrpCat.{s}) :
    Function.Bijective
      (Ext.mapExactFunctor.{t, t'} (Functor.uliftCoeff.{w} C) (X := M) (Y := N) (n := 0)) :=
  mapExactFunctor_bijective_zero _ M N

end Abelian.Ext

end CategoryTheory
