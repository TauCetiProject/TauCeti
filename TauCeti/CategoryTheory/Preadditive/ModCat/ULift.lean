/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic

import Mathlib.Algebra.Group.Shrink
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Universe lifting for modules over a preadditive category

The universe lift of a module applies Mathlib's additive group universe lift at every object.
Its essential image consists of the modules whose values fit in the smaller universe.
-/

public section

open CategoryTheory Functor Limits

universe w v u t

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Raise the value universe of a module by applying the abelian-group universe lift
pointwise. Evaluation computes to the lifted abelian group. -/
@[expose] def uliftFunctor : ModCat.{w} C ⥤ ModCat.{max t w} C :=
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
      whiskerRight f.hom AddCommGrpCat.uliftFunctor.{t, w} := (rfl)

instance : (uliftFunctor.{w, v, u, t} (C := C)).Additive := by
  unfold uliftFunctor
  infer_instance

instance : (uliftFunctor.{w, v, u, t} (C := C)).Full := by
  unfold uliftFunctor
  infer_instance

instance : (uliftFunctor.{w, v, u, t} (C := C)).Faithful := by
  unfold uliftFunctor
  infer_instance

noncomputable instance : PreservesFiniteLimits (uliftFunctor.{w, v, u, t} (C := C)) := by
  let I := (additiveFunctor Cᵒᵖ AddCommGrpCat.{max t w}).ι
  have : PreservesFiniteLimits (uliftFunctor.{w, v, u, t} ⋙ I) :=
    preservesFiniteLimits_of_evaluation _ fun X ↦ by
      let J := (additiveFunctor Cᵒᵖ AddCommGrpCat.{w}).ι
      exact inferInstanceAs (PreservesFiniteLimits
        (J ⋙ (evaluation _ _).obj X ⋙ AddCommGrpCat.uliftFunctor.{t, w}))
  exact preservesFiniteLimits_of_reflects_of_preserves _ I

noncomputable instance : PreservesColimitsOfSize.{w, w} (uliftFunctor.{w, v, u, t} (C := C)) := by
  let I := (additiveFunctor Cᵒᵖ AddCommGrpCat.{max t w}).ι
  constructor
  intro J _
  have : PreservesColimitsOfShape J (uliftFunctor.{w, v, u, t} ⋙ I) :=
    preservesColimitsOfShape_of_evaluation _ J fun X ↦ by
      let inclusion := (additiveFunctor Cᵒᵖ AddCommGrpCat.{w}).ι
      exact inferInstanceAs (PreservesColimitsOfShape J
        (inclusion ⋙ (evaluation _ _).obj X ⋙ AddCommGrpCat.uliftFunctor.{t, w}))
  exact preservesColimitsOfShape_of_reflects_of_preserves _ I

noncomputable instance : PreservesFiniteColimits (uliftFunctor.{w, v, u, t} (C := C)) :=
  PreservesColimitsOfSize.preservesFiniteColimits _

/-- A module is in the essential image of the value-universe lift precisely when each
of its values is small in the source value universe. -/
theorem uliftFunctor_mem_essImage_iff (F : ModCat.{max t w} C) :
    (uliftFunctor.{w, v, u, t} (C := C)).essImage F ↔ ∀ X, Small.{w} (F.obj.obj X) := by
  constructor
  · rintro ⟨G, ⟨e⟩⟩ X
    let i : AddCommGrpCat.of (ULift.{t} (G.obj.obj X)) ≅ F.obj.obj X :=
      ((additiveFunctor _ _).ι ⋙ (evaluation _ _).obj X).mapIso e
    exact small_of_injective (f := (i.inv : F.obj.obj X → ULift.{t} (G.obj.obj X)))
      ((AddCommGrpCat.mono_iff_injective _).1 inferInstance)
  · intro hF
    let e (X : Cᵒᵖ) := Shrink.addEquiv (α := F.obj.obj X)
    let G : Cᵒᵖ ⥤ AddCommGrpCat.{w} :=
      { obj X := AddCommGrpCat.of (Shrink.{w} (F.obj.obj X))
        map {X Y} f := AddCommGrpCat.ofHom
          ((e Y).symm.toAddMonoidHom.comp ((F.obj.map f).hom.comp (e X).toAddMonoidHom))
        map_id X := by ext x; simp [e]
        map_comp f g := by ext x; simp [e] }
    let : G.Additive := ⟨fun {_ _ f g} ↦ AddCommGrpCat.ext fun x ↦ by
      simp [G, e, Functor.map_add]⟩
    let i : G ⋙ AddCommGrpCat.uliftFunctor.{t, w} ≅ F.obj :=
      NatIso.ofComponents (fun X ↦ (AddEquiv.ulift.trans (e X)).toAddCommGrpIso)
        (fun {X Y} f ↦ AddCommGrpCat.ext fun ⟨x⟩ ↦ by
          -- The component equivalences cancel the conjugation used in the shrunken action.
          change e Y ((e Y).symm (F.obj.map f (e X x))) = F.obj.map f (e X x)
          exact (e Y).apply_symm_apply _)
    exact ⟨AdditiveFunctor.of G, ⟨ObjectProperty.isoMk _ i⟩⟩

end TauCeti.ModCat
