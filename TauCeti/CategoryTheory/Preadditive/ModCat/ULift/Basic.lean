/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import TauCeti.CategoryTheory.Preadditive.ModCat.Restriction

import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Universe lifting for modules over a preadditive category

The universe lift of a module applies Mathlib's additive group universe lift at every object.
Its essential image consists of the modules whose values fit in the smaller universe
and is closed under quotients. Restricting a lifted representable along `AsSmall.down`
gives the corresponding representable over `AsSmall`.
Mathlib's `Functor.essImage.liftFunctor` assembles these small values into a module, and
`Functor.essImage.liftFunctorCompIso` identifies its lift with the original module.
-/

public section

open CategoryTheory Functor Limits

universe w v u t a b

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Raise the value universe of a module by applying the abelian-group universe lift
pointwise. Evaluation computes to the lifted abelian group. -/
def uliftFunctor : ModCat.{w} C ⥤ ModCat.{max t w} C :=
  ObjectProperty.lift _
    ((additiveFunctor _ _).ι ⋙ (whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor)
    fun F ↦ additiveFunctor_iff _ |>.2
      (inferInstanceAs (F.obj ⋙ AddCommGrpCat.uliftFunctor.{t, w}).Additive)

/-- The lifted module has the pointwise universe lift as its underlying functor. -/
@[simp]
theorem uliftFunctor_obj_obj (F : ModCat.{w} C) :
    (uliftFunctor.{w, v, u, t}.obj F).obj = F.obj ⋙ AddCommGrpCat.uliftFunctor.{t, w} := (rfl)

instance : (uliftFunctor.{w, v, u, t} (C := C)).Additive := by
  unfold uliftFunctor
  infer_instance

instance : (uliftFunctor.{w, v, u, t} (C := C)).Full := by
  unfold uliftFunctor
  infer_instance

instance : (uliftFunctor.{w, v, u, t} (C := C)).Faithful := by
  unfold uliftFunctor
  infer_instance

/-- After forgetting additivity, the module universe lift is right whiskering by the
abelian-group universe lift. -/
def uliftFunctorCompιIso :
    uliftFunctor.{w, v, u, t} (C := C) ⋙ (additiveFunctor Cᵒᵖ AddCommGrpCat.{max t w}).ι ≅
      (additiveFunctor Cᵒᵖ AddCommGrpCat.{w}).ι ⋙
        (whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{t, w} := by
  unfold uliftFunctor
  exact ObjectProperty.liftCompιIso _ _ _

/-- Adding the source universe to the lift parameter leaves the lifted module isomorphic.
Both lifts have values in the same universe, and the comparison acts by down and then up. -/
def uliftFunctorObjMaxIso (M : ModCat.{w} C) :
    uliftFunctor.{w, v, u, max t w}.obj M ≅ uliftFunctor.{w, v, u, t}.obj M :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ ↦
    (AddEquiv.ulift.trans AddEquiv.ulift.symm).toAddCommGrpIso)
    (fun _ ↦ AddCommGrpCat.ext fun _ ↦ rfl))

/-- Under the pointwise comparison, a lifted module morphism acts by the group lift. -/
@[reassoc (attr := simp)]
theorem uliftFunctor_map_hom_app {F G : ModCat.{w} C} (f : F ⟶ G) (X : Cᵒᵖ) :
    (uliftFunctor.{w, v, u, t}.map f).hom.app X ≫
        ((uliftFunctorCompιIso.{w, v, u, t}).hom.app G).app X =
      ((uliftFunctorCompιIso.{w, v, u, t}).hom.app F).app X ≫
        AddCommGrpCat.uliftFunctor.{t, w}.map (f.hom.app X) :=
  NatTrans.congr_app ((uliftFunctorCompιIso.{w, v, u, t}).hom.naturality f) X

noncomputable instance [UnivLE.{b, w}] :
    PreservesLimitsOfSize.{a, b} (uliftFunctor.{w, v, u, t} (C := C)) where
  preservesLimitsOfShape {J _} := by
    let I := (additiveFunctor Cᵒᵖ AddCommGrpCat.{max t w}).ι
    have := preservesLimitsOfShape_of_natIso (J := J)
      (uliftFunctorCompιIso (C := C)).symm
    exact preservesLimitsOfShape_of_reflects_of_preserves _ I

noncomputable instance [UnivLE.{b, w}] :
    PreservesColimitsOfSize.{a, b} (uliftFunctor.{w, v, u, t} (C := C)) where
  preservesColimitsOfShape {J _} := by
    let I := (additiveFunctor Cᵒᵖ AddCommGrpCat.{max t w}).ι
    have := preservesColimitsOfShape_of_natIso (J := J)
      (uliftFunctorCompιIso (C := C)).symm
    exact preservesColimitsOfShape_of_reflects_of_preserves _ I

/-- A module is in the essential image of the value-universe lift precisely when each
of its values is small in the source value universe. -/
theorem uliftFunctor_mem_essImage_iff (F : ModCat.{max t w} C) :
    (uliftFunctor.{w, v, u, t} (C := C)).essImage F ↔ ∀ X, Small.{w} (F.obj.obj X) := by
  constructor
  · rintro ⟨G, ⟨e⟩⟩ X
    have i : (uliftFunctor.{w, v, u, t}.obj G).obj.obj X ≅ F.obj.obj X :=
      ((additiveFunctor _ _).ι ⋙ (evaluation _ _).obj X).mapIso e
    rw [uliftFunctor_obj_obj, Functor.comp_obj, AddCommGrpCat.uliftFunctor_obj] at i
    exact small_of_injective (f := i.inv) ((AddCommGrpCat.mono_iff_injective _).1 inferInstance)
  · intro hF
    let L := AddCommGrpCat.uliftFunctor.{t, w}
    have h (X : Cᵒᵖ) : L.essImage (F.obj.obj X) := by
      let := hF X
      exact ⟨AddCommGrpCat.of (Shrink.{w} (F.obj.obj X)),
        ⟨(AddEquiv.ulift.trans Shrink.addEquiv).toAddCommGrpIso⟩⟩
    let G := Functor.essImage.liftFunctor F.obj L h
    let i : G ⋙ L ≅ F.obj := Functor.essImage.liftFunctorCompIso F.obj L h
    have : (G ⋙ L).Additive := Functor.additive_of_iso i.symm
    have : G.Additive := Functor.additive_of_comp_faithful G L
    refine ⟨AdditiveFunctor.of G, ⟨ObjectProperty.isoMk _ ?_⟩⟩
    rw [uliftFunctor_obj_obj]
    exact i

instance : (uliftFunctor.{w, v, u, t} (C := C)).essImage.IsClosedUnderQuotients where
  prop_of_epi {F G} f hf hF := by
    refine (uliftFunctor_mem_essImage_iff G).2 fun X ↦ ?_
    let := (uliftFunctor_mem_essImage_iff F).1 hF X
    have h : Epi f.hom := (additiveFunctor _ _).ι.map_epi f
    let := (NatTrans.epi_iff_epi_app _).1 h X
    exact small_of_surjective (f := f.hom.app X)
      ((AddCommGrpCat.epi_iff_surjective _).1 inferInstance)

end TauCeti.ModCat

namespace CategoryTheory.AsSmall

variable {C : Type u} [Category.{v} C] [Preadditive C]

open TauCeti.ModCat (restrictAsSmall uliftFunctorCompιIso)

/-- Restricting the lift of a representable to `AsSmall` gives the representable at
the corresponding object. Its inverse lifts the hom-set map of `AsSmall.down`. -/
noncomputable def restrictUliftYonedaIso (X : AsSmall.{t} C) :
    restrictAsSmall.{max t u v}.functor.obj
        (TauCeti.ModCat.uliftFunctor.{v, v, u, max t u}.obj
          ((TauCeti.ModCat.yoneda C).obj (AsSmall.down.obj X))) ≅
      (TauCeti.ModCat.yoneda (AsSmall.{t} C)).obj X :=
  (ObjectProperty.isoMk _ (NatIso.ofComponents (fun Y ↦
    ((AddEquiv.ofBijective (AsSmall.down.mapAddHom (X := Y.unop) (Y := X))
      (AsSmall.equiv.fullyFaithfulInverse.map_bijective (X := Y.unop) (Y := X))).trans
        AddEquiv.ulift.symm).toAddCommGrpIso) (fun {Y Z} f ↦ by
    -- The Yoneda maps precompose, and the group lift applies the same map under `ULift`.
    apply AddCommGrpCat.ext
    intro g
    exact congrArg ULift.up (AsSmall.down.map_comp f.unop g)))).symm

/-- In the pointwise lift, the inverse comparison applies `AsSmall.down` and lifts the result. -/
@[simp, reassoc]
theorem restrictUliftYonedaIso_inv_hom_app (X : AsSmall.{t} C) (Y : (AsSmall.{t} C)ᵒᵖ) :
    X.restrictUliftYonedaIso.inv.hom.app Y ≫
      ((uliftFunctorCompιIso.{v, v, u, max t u}).hom.app
        ((TauCeti.ModCat.yoneda C).obj (AsSmall.down.obj X))).app
          (Opposite.op (AsSmall.down.obj Y.unop)) =
      AddCommGrpCat.ofHom
        (AddEquiv.ulift.symm.toAddMonoidHom.comp
          (AsSmall.down.mapAddHom (X := Y.unop) (Y := X))) := (rfl)

end CategoryTheory.AsSmall
