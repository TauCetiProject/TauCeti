/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic

import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Universe lifting for modules over a preadditive category

The universe lift of a module applies Mathlib's additive group universe lift at every object.
Its essential image consists of the modules whose values fit in the smaller universe.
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

/-- The lift acts on a module map by lifting its components. -/
@[simp]
theorem uliftFunctor_map_hom {F G : ModCat.{w} C} (f : F ⟶ G) :
    (uliftFunctor.{w, v, u, t}.map f).hom =
      eqToHom (uliftFunctor_obj_obj F) ≫ whiskerRight f.hom AddCommGrpCat.uliftFunctor.{t, w} ≫
        eqToHom (uliftFunctor_obj_obj G).symm := by
  -- Within this module the lift unfolds, so both equality transports are identities.
  change whiskerRight f.hom _ =
    eqToHom (rfl : _ = _) ≫ whiskerRight f.hom _ ≫ eqToHom (rfl : _ = _)
  simp

instance : (uliftFunctor.{w, v, u, t} (C := C)).Additive := by
  unfold uliftFunctor
  infer_instance

instance : (uliftFunctor.{w, v, u, t} (C := C)).Full := by
  unfold uliftFunctor
  infer_instance

instance : (uliftFunctor.{w, v, u, t} (C := C)).Faithful := by
  unfold uliftFunctor
  infer_instance

private def uliftFunctorCompιIso :
    uliftFunctor.{w, v, u, t} (C := C) ⋙ (additiveFunctor Cᵒᵖ AddCommGrpCat.{max t w}).ι ≅
      (additiveFunctor Cᵒᵖ AddCommGrpCat.{w}).ι ⋙
        (whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{t, w} := by
  unfold uliftFunctor
  exact ObjectProperty.liftCompιIso _ _ _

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
    rw [uliftFunctor_obj_obj, Functor.comp_obj] at i
    let j : AddCommGrpCat.of (ULift.{t} (G.obj.obj X)) ≅ F.obj.obj X := i
    exact small_of_injective (f := (j.inv : F.obj.obj X → ULift.{t} (G.obj.obj X)))
      ((AddCommGrpCat.mono_iff_injective _).1 inferInstance)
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

end TauCeti.ModCat
