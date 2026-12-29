/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import TauCeti.CategoryTheory.Sites.SheafCohomology.HigherDirectImage

/-!
# Stalks of higher direct images

A stalk of a higher direct image of an abelian sheaf is the colimit of the
cohomology groups over the base changes of the pointed neighbourhoods.
This identifies the source of the stalk comparison in étale base change.

See the Stacks Project, Section 59.53, Tag 03Q7.
-/

public noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point

universe v u₁ u₂ v₁

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (Φ : Point.{v} J) (u : C ⥤ D) [u.IsContinuous J K]
  [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]
  [HasExt.{v} (Sheaf K AddCommGrpCat.{v})]
  [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{v})]

/-- The stalk of a higher direct image is the fibre of the cohomology presheaf
precomposed with the functor defining the direct image, naturally in the coefficient sheaf. -/
def sheafHigherDirectImageFiberIso (n : ℕ) :
    u.sheafHigherDirectImage AddCommGrpCat.{v} J K n ⋙ Φ.sheafFiber ≅
      Sheaf.cohomologyPresheafFunctor K n ⋙
        (Functor.whiskeringLeft _ _ AddCommGrpCat.{v}).obj u.op ⋙ Φ.presheafFiber :=
  let P := Sheaf.cohomologyPresheafFunctor K n ⋙
    (Functor.whiskeringLeft _ _ AddCommGrpCat.{v}).obj u.op
  let e : u.sheafHigherDirectImage AddCommGrpCat.{v} J K n ≅
      P ⋙ presheafToSheaf J AddCommGrpCat.{v} :=
    NatIso.ofComponents (fun F ↦ u.sheafHigherDirectImageObjIsoSheafify J K F n)
      (fun φ ↦ u.sheafHigherDirectImageObjIsoSheafify_hom_naturality J K φ n)
  Functor.isoWhiskerRight e Φ.sheafFiber ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft P (Φ.presheafToSheafCompSheafFiberIso AddCommGrpCat.{v}) ≪≫
    Functor.associator _ _ _

/-- The inverse comparison takes the canonical germ in the sheafification and
then applies the inverse of the sheafified higher direct image comparison. -/
@[reassoc]
theorem sheafHigherDirectImageFiberIso_inv_app (n : ℕ) (F : Sheaf K AddCommGrpCat.{v}) :
    (Φ.sheafHigherDirectImageFiberIso u n).inv.app F =
      (Φ.presheafToSheafCompSheafFiberIso AddCommGrpCat.{v}).inv.app
        (u.op ⋙ F.cohomologyPresheaf n) ≫
      Φ.sheafFiber.map (u.sheafHigherDirectImageObjIsoSheafify J K F n).inv := by
  simp [sheafHigherDirectImageFiberIso]

end CategoryTheory.GrothendieckTopology.Point
