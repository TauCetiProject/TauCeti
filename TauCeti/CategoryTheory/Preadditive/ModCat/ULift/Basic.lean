/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import TauCeti.CategoryTheory.Preadditive.ModCat.Restriction

import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Universe lifting for modules over a preadditive category

The universe lift of a module applies Mathlib's additive group universe lift at every object.
The values of a lifted module are identified with the original values by
`TauCeti.ModCat.uliftFunctorObjEquiv`, which intertwines the two actions.
The essential image of the lift consists of the modules whose values fit in the smaller universe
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

/-- The value of the lifted module at an object is the universe lift of the original value. -/
noncomputable def uliftFunctorObjEquiv (F : ModCat.{w} C) (X : Cᵒᵖ) :
    F.obj.obj X ≃+ (uliftFunctor.{w, v, u, t}.obj F).obj.obj X :=
  AddEquiv.ulift.symm

/-- The lifted module acts on lifted elements by the lift of the original action. -/
@[simp]
theorem uliftFunctor_obj_map_uliftFunctorObjEquiv (F : ModCat.{w} C) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : F.obj.obj X) :
    (uliftFunctor.{w, v, u, t}.obj F).obj.map f (uliftFunctorObjEquiv F X x) =
      uliftFunctorObjEquiv F Y (F.obj.map f x) := (rfl)

/-- Lowering an element after the lifted action is the original action on the lowered element. -/
@[simp]
theorem uliftFunctorObjEquiv_symm_map (F : ModCat.{w} C) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : (uliftFunctor.{w, v, u, t}.obj F).obj.obj X) :
    (uliftFunctorObjEquiv F Y).symm ((uliftFunctor.{w, v, u, t}.obj F).obj.map f x) =
      F.obj.map f ((uliftFunctorObjEquiv F X).symm x) := (rfl)

/-- A lifted morphism acts on lifted elements by the lift of the original morphism. -/
@[simp]
theorem uliftFunctor_map_hom_app_uliftFunctorObjEquiv {F G : ModCat.{w} C} (p : F ⟶ G)
    (X : Cᵒᵖ) (x : F.obj.obj X) :
    (uliftFunctor.{w, v, u, t}.map p).hom.app X (uliftFunctorObjEquiv F X x) =
      uliftFunctorObjEquiv G X (p.hom.app X x) := (rfl)

/-- Lowering an element after a lifted morphism is the original morphism on the lowered
element. -/
@[simp]
theorem uliftFunctorObjEquiv_symm_uliftFunctor_map_hom_app {F G : ModCat.{w} C} (p : F ⟶ G)
    (X : Cᵒᵖ) (x : (uliftFunctor.{w, v, u, t}.obj F).obj.obj X) :
    (uliftFunctorObjEquiv G X).symm ((uliftFunctor.{w, v, u, t}.map p).hom.app X x) =
      p.hom.app X ((uliftFunctorObjEquiv F X).symm x) := (rfl)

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

/-- Replacing the lift parameter `t` by `max t w`, where `w` is the original module-value
universe, gives a naturally isomorphic lift. The comparison acts by down and then up. -/
def uliftFunctorMaxIso :
    uliftFunctor.{w, v, u, max t w} (C := C) ≅ uliftFunctor.{w, v, u, t} :=
  NatIso.ofComponents (fun _ ↦ ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ ↦
    (AddEquiv.ulift.trans AddEquiv.ulift.symm).toAddCommGrpIso)
    (fun _ ↦ AddCommGrpCat.ext fun _ ↦ rfl)))
    (fun _ ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦
      AddCommGrpCat.ext fun _ ↦ rfl)))

/-- Under the pointwise comparisons, the max comparison sends a lifted value down and up. -/
@[simp, reassoc]
theorem uliftFunctorMaxIso_hom_app_comp_uliftFunctorCompιIso
    (M : ModCat.{w} C) (X : Cᵒᵖ) :
    ((uliftFunctorMaxIso.{w, v, u, t}).hom.app M).hom.app X ≫
        ((uliftFunctorCompιIso.{w, v, u, t}).hom.app M).app X =
      ((uliftFunctorCompιIso.{w, v, u, max t w}).hom.app M).app X ≫
        (AddEquiv.ulift.trans AddEquiv.ulift.symm).toAddCommGrpIso.hom := (rfl)

/-- Under the pointwise comparison, a lifted module morphism acts by the group lift. -/
@[reassoc (attr := simp)]
theorem uliftFunctorCompιIso_hom_naturality_app {F G : ModCat.{w} C} (f : F ⟶ G) (X : Cᵒᵖ) :
    (uliftFunctor.{w, v, u, t}.map f).hom.app X ≫
        ((uliftFunctorCompιIso.{w, v, u, t}).hom.app G).app X =
      ((uliftFunctorCompιIso.{w, v, u, t}).hom.app F).app X ≫
        AddCommGrpCat.uliftFunctor.{t, w}.map (f.hom.app X) :=
  NatTrans.congr_app ((uliftFunctorCompιIso.{w, v, u, t}).hom.naturality f) X

/-- The module lift preserves limits of any shape admitting limits in the original
value category. -/
noncomputable instance {J : Type b} [Category.{a} J] [HasLimitsOfShape J AddCommGrpCat.{w}] :
    PreservesLimitsOfShape J (uliftFunctor.{w, v, u, t} (C := C)) := by
  let I := (additiveFunctor Cᵒᵖ AddCommGrpCat.{max t w}).ι
  have := preservesLimitsOfShape_of_natIso (J := J) (uliftFunctorCompιIso (C := C)).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves _ I

/-- The module lift preserves colimits of any shape admitting colimits in the original
value category. -/
noncomputable instance {J : Type b} [Category.{a} J] [HasColimitsOfShape J AddCommGrpCat.{w}] :
    PreservesColimitsOfShape J (uliftFunctor.{w, v, u, t} (C := C)) := by
  let I := (additiveFunctor Cᵒᵖ AddCommGrpCat.{max t w}).ι
  have := preservesColimitsOfShape_of_natIso (J := J) (uliftFunctorCompιIso (C := C)).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves _ I

/-- The module lift preserves limits whose diagram object universe fits in the original
module-value universe, with no restriction on the diagram hom universe. -/
noncomputable instance [UnivLE.{b, w}] :
    PreservesLimitsOfSize.{a, b} (uliftFunctor.{w, v, u, t} (C := C)) where

/-- The module lift preserves colimits whose diagram object universe fits in the original
module-value universe, with no restriction on the diagram hom universe. -/
noncomputable instance [UnivLE.{b, w}] :
    PreservesColimitsOfSize.{a, b} (uliftFunctor.{w, v, u, t} (C := C)) where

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

namespace CategoryTheory.Equivalence

open TauCeti.ModCat (uliftFunctorCompιIso)

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {S : Type*} [Category* S] [Preadditive S]
  (e : S ≌ C) [e.functor.Additive]

/-- Lifting module values commutes with restriction along an additive equivalence. -/
noncomputable def restrictModCatUliftIso :
    TauCeti.ModCat.uliftFunctor.{w, v, u, t} ⋙ e.restrictModCat.functor ≅
      e.restrictModCat.functor ⋙ TauCeti.ModCat.uliftFunctor.{w, _, _, t} :=
  NatIso.ofComponents (fun M ↦ ObjectProperty.isoMk _
    -- Restriction precomposes the underlying functor by definition.
    ((Functor.isoWhiskerLeft _ (uliftFunctorCompιIso.app M)).trans
      ((Functor.associator _ _ _).symm.trans
        (uliftFunctorCompιIso.app (e.restrictModCat.functor.obj M)).symm)))
    (fun _ ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦
      AddCommGrpCat.ext fun _ ↦ rfl)))

end CategoryTheory.Equivalence

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Restricting the lift of a representable to `AsSmall` gives the representable at
the corresponding object. Its inverse lifts the hom-set map of `AsSmall.down`. -/
noncomputable def restrictAsSmallUliftYonedaIso :
    (AsSmall.down : AsSmall.{t} C ⥤ C) ⋙
        (yoneda C ⋙ uliftFunctor.{v, v, u, max t u} ⋙
          restrictAsSmall.{max t u v}.functor) ≅
      yoneda (AsSmall.{t} C) :=
  (NatIso.ofComponents (fun X ↦ ObjectProperty.isoMk _ (NatIso.ofComponents (fun Y ↦
    ((AddEquiv.ofBijective (AsSmall.down.mapAddHom (X := Y.unop) (Y := X))
      (AsSmall.equiv.fullyFaithfulInverse.map_bijective (X := Y.unop) (Y := X))).trans
        AddEquiv.ulift.symm).toAddCommGrpIso) (fun {Y Z} f ↦ by
    -- The Yoneda maps precompose, and the group lift applies the same map under `ULift`.
    apply AddCommGrpCat.ext
    intro g
    exact congrArg ULift.up (AsSmall.down.map_comp f.unop g))))
    (fun f ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦
      AddCommGrpCat.ext fun g ↦ congrArg ULift.up (AsSmall.down.map_comp g f))))).symm

/-- In the pointwise lift, the inverse comparison applies `AsSmall.down` and lifts the result. -/
@[simp, reassoc]
theorem restrictAsSmallUliftYonedaIso_inv_hom_app_comp_uliftFunctorCompιIso
    (X : AsSmall.{t} C) (Y : (AsSmall.{t} C)ᵒᵖ) :
    (restrictAsSmallUliftYonedaIso.inv.app X).hom.app Y ≫
      ((uliftFunctorCompιIso.{v, v, u, max t u}).hom.app
        ((yoneda C).obj (AsSmall.down.obj X))).app
          (Opposite.op (AsSmall.down.obj Y.unop)) =
      AddCommGrpCat.ofHom
        (AddEquiv.ulift.symm.toAddMonoidHom.comp
          (AsSmall.down.mapAddHom (X := Y.unop) (Y := X))) := (rfl)

end TauCeti.ModCat
