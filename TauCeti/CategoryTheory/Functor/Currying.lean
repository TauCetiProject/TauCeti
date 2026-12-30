/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Uncurrying and composition

For a bifunctor `H : B ⥤ C ⥤ D`, the uncurried functor `Functor.uncurry.obj H : B × C ⥤ D`
restricted along a functor `J ⥤ B × C` whose first coordinate is constant at `b` is the
restriction of `H.obj b` along the second coordinate
(`CategoryTheory.Functor.const_obj_prod'_comp_uncurry_obj`). Uncurrying also commutes with
postcomposition (`CategoryTheory.Functor.uncurryObjCompIso`), with identity components.
Every natural transformation is the whiskering of the one given by an arrow of a category `W`, by a
functor out of `W × C` (`CategoryTheory.NatTrans.exists_eq_whiskerRight_prod'`).
`bifunctorCompIsoOfIsoId` transports any bifunctor through a functor isomorphic to the identity.
The identity transport follows the whiskering construction in
[Tau Ceti PR #47483](https://github.com/TauCetiProject/TauCeti/pull/47483).
-/

public section

namespace CategoryTheory.Functor

variable {J B C D : Type*} [Category J] [Category B] [Category C] [Category D]

/-- On a constant first coordinate `b`, the uncurried functor of `H : B ⥤ C ⥤ D` restricts to
`H.obj b`. -/
lemma const_obj_prod'_comp_uncurry_obj (H : B ⥤ C ⥤ D) (b : B) (x : J ⥤ C) :
    ((Functor.const J).obj b).prod' x ⋙ Functor.uncurry.obj H = x ⋙ H.obj b :=
  Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp)

variable {E : Type*} [Category E]

/-- Uncurrying commutes with postcomposition by a functor. -/
def uncurryObjCompIso (H : B ⥤ C ⥤ D) (F : D ⥤ E) :
    uncurry.obj (H ⋙ (whiskeringRight C D E).obj F) ≅ uncurry.obj H ⋙ F :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by simp [Functor.map_comp])

@[simp]
lemma uncurryObjCompIso_hom_app (H : B ⥤ C ⥤ D) (F : D ⥤ E) (X : B × C) :
    (uncurryObjCompIso H F).hom.app X = 𝟙 _ := (rfl)

@[simp]
lemma uncurryObjCompIso_inv_app (H : B ⥤ C ⥤ D) (F : D ⥤ E) (X : B × C) :
    (uncurryObjCompIso H F).inv.app X = 𝟙 _ := (rfl)


variable {A : Type*} [Category* A] (T : A ⥤ A ⥤ A) {G : A ⥤ A} (e : G ≅ 𝟭 A)

/-- A functor isomorphic to the identity commutes with every bifunctor. The forward map
applies the identity comparison to each input and its inverse to the output. -/
def bifunctorCompIsoOfIsoId :
    (((whiskeringLeft₂ A).obj G).obj G).obj T ≅
      T ⋙ (whiskeringRight _ _ _).obj G := by
  let W := whiskeringLeft₂ (C₁ := A) (C₂ := A) (D₁ := A) (D₂ := A) A
  exact (((W.mapIso e).app G).app T) ≪≫
    (((W.obj (𝟭 A)).mapIso e).app T) ≪≫
    (isoWhiskerLeft T ((whiskeringRight _ _ _).mapIso e) ≪≫ rightUnitor T).symm

/-- Component formula for the comparison induced by an isomorphism to the identity. -/
@[simp]
lemma bifunctorCompIsoOfIsoId_hom_app_app (X Y : A) :
    (((T.bifunctorCompIsoOfIsoId e).hom.app X).app Y) =
      (T.map (e.hom.app X)).app (G.obj Y) ≫
        (T.obj X).map (e.hom.app Y) ≫ e.inv.app ((T.obj X).obj Y) := by
  simp [bifunctorCompIsoOfIsoId]

/-- Inverse component formula for the comparison induced by an isomorphism to the identity. -/
@[simp]
lemma bifunctorCompIsoOfIsoId_inv_app_app (X Y : A) :
    (((T.bifunctorCompIsoOfIsoId e).inv.app X).app Y) =
      e.hom.app ((T.obj X).obj Y) ≫ (T.obj X).map (e.inv.app Y) ≫
        (T.map (e.inv.app X)).app (G.obj Y) := by
  simp [bifunctorCompIsoOfIsoId]

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

universe v v₁ v₂ u u₁ u₂

/-- Every transformation between functors out of `C` is obtained from the transformation given by an
arrow of a category `W`, by a functor out of `W × C`. Such a `W` exists in any given universes. -/
lemma exists_eq_whiskerRight_prod' {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {F G : C ⥤ D} (η : F ⟶ G) :
    ∃ (W : Type u) (_ : Category.{v} W) (w w' : W) (h : w ⟶ w') (H : W × C ⥤ D)
      (hF : ((Functor.const C).obj w).prod' (𝟭 C) ⋙ H = F)
      (hG : ((Functor.const C).obj w').prod' (𝟭 C) ⋙ H = G),
      η = eqToHom hF.symm ≫
        Functor.whiskerRight (NatTrans.prod' ((Functor.const C).map h) (𝟙 (𝟭 C))) H ≫
          eqToHom hG := by
  -- Take for `W` the ordered category `0 < 1`, lifted to the given universes.
  let _ : Category (ULift.{u} (Fin 2)) := uliftCategory (Fin 2)
  let R : ULiftHom.{v} (ULift.{u} (Fin 2)) ⥤ Fin 2 := ULiftHom.down ⋙ ULift.downFunctor
  let H : ULiftHom.{v} (ULift.{u} (Fin 2)) × C ⥤ D :=
    Functor.uncurry.obj (R ⋙ ComposableArrows.mk₁ η)
  let w (i : Fin 2) : ULiftHom.{v} (ULift.{u} (Fin 2)) := ULiftHom.objUp ⟨i⟩
  let h : w 0 ⟶ w 1 := ULiftHom.up.map (ULift.upFunctor.map (homOfLE (by simp)))
  -- By definition `R ⋙ mk₁ η` sends `w 0` to `F` and `w 1` to `G`.
  have hF : ((Functor.const C).obj (w 0)).prod' (𝟭 C) ⋙ H = F :=
    Functor.const_obj_prod'_comp_uncurry_obj _ (w 0) (𝟭 C)
  have hG : ((Functor.const C).obj (w 1)).prod' (𝟭 C) ⋙ H = G :=
    Functor.const_obj_prod'_comp_uncurry_obj _ (w 1) (𝟭 C)
  refine ⟨_, inferInstance, w 0, w 1, h, H, hF, hG, ?_⟩
  ext c
  rw [NatTrans.comp_app, eqToHom_app]
  -- This `eqToHom` is the identity: `H` sends `(w 0, c)` to `F.obj c` by definition.
  refine .trans ?_ (Category.id_comp _).symm
  simp [H, R, h, w]

end CategoryTheory.NatTrans
