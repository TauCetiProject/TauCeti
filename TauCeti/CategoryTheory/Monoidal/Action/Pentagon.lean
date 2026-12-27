/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.CommSq

/-!
# The pentagon identity for a functor to endofunctors

Let `B` be a monoidal category and `F : B ⥤ C ⥤ C` a functor to the endofunctors of a category `C`,
with comparison morphisms `A M N Z : F (M ⊗ N) Z ⟶ F M (F N Z)`. For `F` and `A` to define a left
action of `B` on `C`, the comparisons have to satisfy the pentagon identity
`CategoryTheory.Functor.ActionPentagon`. This file reduces that identity for natural comparisons to
objects on which it is easier to check:

* it can be tested after composition with morphisms into one of the three objects of `B`, so it
  extends from a class of objects to the objects that jointly receive enough morphisms from it;
* it holds on the image of a monoidal functor `E : D ⥤ B` along which `F` and `A` restrict to an
  action of `D` on `C` and its associator.

## Main declarations

* `CategoryTheory.Functor.ActionPentagon`: the pentagon identity at three objects of `B` and an
  object of `C`;
* `CategoryTheory.Functor.ActionPentagon.comp_left`,
  `CategoryTheory.Functor.ActionPentagon.comp_middle` and
  `CategoryTheory.Functor.ActionPentagon.comp_right`: its transport along a morphism of `B` in one
  of the three objects;
* `CategoryTheory.Functor.actionPentagon_of_restriction`: the pentagon identity on the image of a
  monoidal functor.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction

namespace CategoryTheory.Functor

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B]
  {C : Type u₃} [Category.{v₃} C] (F : B ⥤ C ⥤ C)
  (A : ∀ (M N : B) (Z : C), (F.obj (M ⊗ N)).obj Z ⟶ (F.obj M).obj ((F.obj N).obj Z))

/-- The pentagon identity at `M`, `N`, `K` and `Z` for a comparison `A` of the values of `F` on
tensor products with composites of values of `F`. -/
def ActionPentagon (M N K : B) (Z : C) : Prop :=
  (F.map (α_ M N K).hom).app Z ≫ A M (N ⊗ K) Z ≫ (F.obj M).map (A N K Z) =
    A (M ⊗ N) K Z ≫ A M N ((F.obj K).obj Z)

/-- The equation expressed by `ActionPentagon`. -/
theorem actionPentagon_iff (M N K : B) (Z : C) :
    F.ActionPentagon A M N K Z ↔
      (F.map (α_ M N K).hom).app Z ≫ A M (N ⊗ K) Z ≫ (F.obj M).map (A N K Z) =
        A (M ⊗ N) K Z ≫ A M N ((F.obj K).obj Z) :=
  Iff.rfl

omit [MonoidalCategory B] in
/-- The components at `Z` of the image of a commutative square under `F`. -/
private theorem map_app_comm_sq (Z : C) {W X Y V : B} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ V}
    {i : Y ⟶ V} (w : f ≫ h = g ≫ i) :
    (F.map f).app Z ≫ (F.map h).app Z = (F.map g).app Z ≫ (F.map i).app Z :=
  ((F ⋙ (evaluation C C).obj Z).map_commSq ⟨w⟩).w

variable {F A}
  (hA₁ : ∀ {M M' : B} (f : M ⟶ M') (N : B) (Z : C),
    (F.map (f ▷ N)).app Z ≫ A M' N Z = A M N Z ≫ (F.map f).app _)
  (hA₂ : ∀ (M : B) {N N' : B} (g : N ⟶ N') (Z : C),
    (F.map (M ◁ g)).app Z ≫ A M N' Z = A M N Z ≫ (F.obj M).map ((F.map g).app Z))
  (hA₃ : ∀ (M N : B) {Z Z' : C} (h : Z ⟶ Z'),
    (F.obj (M ⊗ N)).map h ≫ A M N Z' = A M N Z ≫ (F.obj M).map ((F.obj N).map h))

include hA₁ in
/-- The pentagon identity at `M'` implies the one at `M` after composition with `u : M' ⟶ M`. -/
theorem ActionPentagon.comp_left {M M' N K : B} {Z : C} (h : F.ActionPentagon A M' N K Z)
    (u : M' ⟶ M) :
    (F.map (u ▷ N ▷ K)).app Z ≫
        (F.map (α_ M N K).hom).app Z ≫ A M (N ⊗ K) Z ≫ (F.obj M).map (A N K Z) =
      (F.map (u ▷ N ▷ K)).app Z ≫ A (M ⊗ N) K Z ≫ A M N ((F.obj K).obj Z) := by
  rw [actionPentagon_iff] at h
  have hα := F.map_app_comm_sq Z (associator_naturality_left u N K)
  calc
    _ = ((F.map (α_ M' N K).hom).app Z ≫ A M' (N ⊗ K) Z ≫ (F.obj M').map (A N K Z)) ≫
          (F.map u).app _ := by
      simp only [reassoc_of% hα, reassoc_of% hA₁, NatTrans.naturality, Category.assoc]
    _ = (A (M' ⊗ N) K Z ≫ A M' N _) ≫ (F.map u).app _ := by rw [h]
    _ = _ := by simp only [reassoc_of% hA₁, hA₁, Category.assoc]

include hA₁ hA₂ in
/-- The pentagon identity at `N'` implies the one at `N` after composition with `u : N' ⟶ N`. -/
theorem ActionPentagon.comp_middle {M N N' K : B} {Z : C} (h : F.ActionPentagon A M N' K Z)
    (u : N' ⟶ N) :
    (F.map ((M ◁ u) ▷ K)).app Z ≫
        (F.map (α_ M N K).hom).app Z ≫ A M (N ⊗ K) Z ≫ (F.obj M).map (A N K Z) =
      (F.map ((M ◁ u) ▷ K)).app Z ≫ A (M ⊗ N) K Z ≫ A M N ((F.obj K).obj Z) := by
  rw [actionPentagon_iff] at h
  have hα := F.map_app_comm_sq Z (associator_naturality_middle M u K)
  calc
    _ = ((F.map (α_ M N' K).hom).app Z ≫ A M (N' ⊗ K) Z ≫ (F.obj M).map (A N' K Z)) ≫
          (F.obj M).map ((F.map u).app _) := by
      simp only [reassoc_of% hα, reassoc_of% hA₂, ← Functor.map_comp, hA₁, Category.assoc]
    _ = (A (M ⊗ N') K Z ≫ A M N' _) ≫ (F.obj M).map ((F.map u).app _) := by rw [h]
    _ = _ := by simp only [reassoc_of% hA₁, hA₂, Category.assoc]

include hA₂ hA₃ in
/-- The pentagon identity at `K'` implies the one at `K` after composition with `u : K' ⟶ K`. -/
theorem ActionPentagon.comp_right {M N K K' : B} {Z : C} (h : F.ActionPentagon A M N K' Z)
    (u : K' ⟶ K) :
    (F.map ((M ⊗ N) ◁ u)).app Z ≫
        (F.map (α_ M N K).hom).app Z ≫ A M (N ⊗ K) Z ≫ (F.obj M).map (A N K Z) =
      (F.map ((M ⊗ N) ◁ u)).app Z ≫ A (M ⊗ N) K Z ≫ A M N ((F.obj K).obj Z) := by
  rw [actionPentagon_iff] at h
  have hα := F.map_app_comm_sq Z (associator_naturality_right M N u)
  calc
    _ = ((F.map (α_ M N K').hom).app Z ≫ A M (N ⊗ K') Z ≫ (F.obj M).map (A N K' Z)) ≫
          (F.obj M).map ((F.obj N).map ((F.map u).app Z)) := by
      simp only [reassoc_of% hα, reassoc_of% hA₂, ← Functor.map_comp, hA₂, Category.assoc]
    _ = (A (M ⊗ N) K' Z ≫ A M N _) ≫ (F.obj M).map ((F.obj N).map ((F.map u).app Z)) := by rw [h]
    _ = _ := by simp only [reassoc_of% hA₂, hA₃, Category.assoc]

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [MonoidalLeftAction D C]

include hA₁ hA₂ in
/-- If `F` restricts along a monoidal functor `E` to an action of `D`, and `A` restricts to the
associator of the action, then `A` satisfies the pentagon identity on the image of `E`. -/
theorem actionPentagon_of_restriction (E : D ⥤ B) [E.Monoidal]
    (e : ∀ (P : D) (Z : C), (F.obj (E.obj P)).obj Z ≅ P ⊙ₗ Z)
    (he₁ : ∀ {P P' : D} (f : P ⟶ P') (Z : C),
      (F.map (E.map f)).app Z ≫ (e P' Z).hom = (e P Z).hom ≫ f ⊵ₗ Z)
    (he₂ : ∀ (P : D) {Z Z' : C} (h : Z ⟶ Z'),
      (F.obj (E.obj P)).map h ≫ (e P Z').hom = (e P Z).hom ≫ P ⊴ₗ h)
    (hA : ∀ (P Q : D) (Z : C),
      (F.map (OplaxMonoidal.δ E P Q)).app Z ≫ A (E.obj P) (E.obj Q) Z =
        (e (P ⊗ Q) Z).hom ≫ (αₗ P Q Z).hom ≫
          (e P (Q ⊙ₗ Z)).inv ≫ (F.obj (E.obj P)).map (e Q Z).inv)
    (P Q R : D) (Z : C) : F.ActionPentagon A (E.obj P) (E.obj Q) (E.obj R) Z := by
  have he₂' (P : D) {Z Z' : C} (h : Z ⟶ Z') :
      (e P Z).inv ≫ (F.obj (E.obj P)).map h = P ⊴ₗ h ≫ (e P Z').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← he₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hδ := (F ⋙ (evaluation C C).obj Z).congr_map (OplaxMonoidal.associativity E P Q R)
  simp only [comp_map, evaluation_obj_map, Functor.map_comp, NatTrans.comp_app] at hδ
  -- After composition with the comparison from `E.obj ((P ⊗ Q) ⊗ R)`, each side is a composite of
  -- action associators of `D`, conjugated by `e`.
  have hl : (F.map (OplaxMonoidal.δ E (P ⊗ Q) R)).app Z ≫
        (F.map (OplaxMonoidal.δ E P Q ▷ E.obj R)).app Z ≫
          (F.map (α_ (E.obj P) (E.obj Q) (E.obj R)).hom).app Z ≫
            A (E.obj P) (E.obj Q ⊗ E.obj R) Z ≫ (F.obj (E.obj P)).map (A (E.obj Q) (E.obj R) Z) =
      (e ((P ⊗ Q) ⊗ R) Z).hom ≫
        ((α_ P Q R).hom ⊵ₗ Z ≫ (αₗ P (Q ⊗ R) Z).hom ≫ P ⊴ₗ (αₗ Q R Z).hom) ≫
          P ⊴ₗ Q ⊴ₗ (e R Z).inv ≫ P ⊴ₗ (e Q _).inv ≫ (e P _).inv := by
    simp only [reassoc_of% hδ, reassoc_of% hA₂, ← Functor.map_comp, hA, reassoc_of% hA,
      reassoc_of% he₁, Iso.inv_hom_id_assoc, he₂', MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
  have hr : (F.map (OplaxMonoidal.δ E (P ⊗ Q) R)).app Z ≫
        (F.map (OplaxMonoidal.δ E P Q ▷ E.obj R)).app Z ≫
          A (E.obj P ⊗ E.obj Q) (E.obj R) Z ≫ A (E.obj P) (E.obj Q) ((F.obj (E.obj R)).obj Z) =
      (e ((P ⊗ Q) ⊗ R) Z).hom ≫ ((αₗ (P ⊗ Q) R Z).hom ≫ (αₗ P Q (R ⊙ₗ Z)).hom) ≫
          P ⊴ₗ Q ⊴ₗ (e R Z).inv ≫ P ⊴ₗ (e Q _).inv ≫ (e P _).inv := by
    simp only [reassoc_of% hA₁, hA, reassoc_of% hA, reassoc_of% he₂', Iso.inv_hom_id_assoc, he₂',
      MonoidalLeftAction.tensor_actionHomRight, Category.assoc]
  rw [actionPentagon_iff, ← cancel_epi ((F.map (OplaxMonoidal.δ E P Q ▷ E.obj R)).app Z),
    ← cancel_epi ((F.map (OplaxMonoidal.δ E (P ⊗ Q) R)).app Z), hl, hr,
    MonoidalLeftAction.associator_actionHom]

end CategoryTheory.Functor
