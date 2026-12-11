/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Profunctor.Comp
public import TauCeti.CategoryTheory.Limits.Types.End

/-!
# Evaluation and extensionality lemmas for `Profunctor.comp`

This file provides public extensionality and `chosenCoend.ι` evaluation lemmas for Mathlib's
profunctor composition `Profunctor.comp`, whiskering, unitors, and associator. To prove equality
of transformations out of a composite, use `comp_hom_ext` (or `comp_comp_hom_ext` for a nested
composite), then compute on the generators with the evaluation lemmas without unfolding coends.

## References

* `Mathlib.CategoryTheory.Profunctor.Comp`
-/

public section

universe w u u₁

open Opposite

namespace CategoryTheory.Profunctor

open Limits Types

/-- Extensionality for natural transformations out of `P.comp P'` on chosen coend inclusions
`chosenCoend.ι`. -/
@[ext]
lemma comp_hom_ext {A : Type*} [Category* A] {B : Type u} [Category* B]
    {C : Type*} [Category* C] {P : Profunctor.{max u w} A B} {P' : Profunctor.{max u w} B C}
    {R : Profunctor.{max u w} A C} {α β : P.comp P' ⟶ R}
    (h : ∀ (X : A) (Y : Cᵒᵖ) (b : B) (p : (P.obj X).obj (op b)) (p' : (P'.obj b).obj Y),
      ((α.app X).app Y) (chosenCoend.ι (P.compDiagram P' X Y.unop) b (p, p')) =
        ((β.app X).app Y) (chosenCoend.ι (P.compDiagram P' X Y.unop) b (p, p'))) :
    α = β := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext Y
  apply chosenCoend.hom_ext
  intro b
  ext ⟨p, p'⟩
  exact (types_comp_apply _ _ (p, p')).trans
    ((h X Y b p p').trans (types_comp_apply _ _ (p, p')).symm)

/-- Extensionality for natural transformations out of `(P.comp P').comp P''` on double
`chosenCoend.ι` inclusions. -/
lemma comp_comp_hom_ext {A : Type*} [Category* A] {B : Type u} [Category* B]
    {C : Type u₁} [Category* C] {D : Type*} [Category* D]
    {P : Profunctor.{max u u₁ w} A B} {P' : Profunctor.{max u u₁ w} B C}
    {P'' : Profunctor.{max u u₁ w} C D}
    {R : Profunctor.{max u u₁ w} A D} {α β : (P.comp.{max u u₁ w} P').comp.{max u u₁ w} P'' ⟶ R}
    (h : ∀ (X : A) (Y : Dᵒᵖ) (b : B) (c : C)
      (p : (P.obj X).obj (op b)) (q : (P'.obj b).obj (op c)) (r : (P''.obj c).obj Y),
      ((α.app X).app Y) (chosenCoend.ι ((P.comp.{max u u₁ w} P').compDiagram P'' X Y.unop) c
          (chosenCoend.ι (P.compDiagram P' X c) b (p, q), r)) =
        ((β.app X).app Y) (chosenCoend.ι ((P.comp.{max u u₁ w} P').compDiagram P'' X Y.unop) c
          (chosenCoend.ι (P.compDiagram P' X c) b (p, q), r))) :
    α = β := by
  refine comp_hom_ext.{max u u₁ w} (P := P.comp.{max u u₁ w} P') (P' := P'')
    fun X Y c y r ↦ ?_
  -- Apply coend extensionality to the inner coend variable.
  have keyFun : (↾fun y ↦ ((α.app X).app Y)
        (chosenCoend.ι ((P.comp.{max u u₁ w} P').compDiagram P'' X Y.unop) c (y, r))) =
      (↾fun y ↦ ((β.app X).app Y)
        (chosenCoend.ι ((P.comp.{max u u₁ w} P').compDiagram P'' X Y.unop) c (y, r))) := by
    apply chosenCoend.hom_ext
    intro b
    ext ⟨p, q⟩
    dsimp
    exact h X Y b c p q r
  exact types_congr_hom keyFun y

/-- Evaluation of `((P.comp P').obj X).map g` on a chosen coend inclusion `chosenCoend.ι`. -/
lemma comp_obj_map_ι {A : Type*} [Category* A] {B : Type u} [Category* B]
    {C : Type*} [Category* C] (P : Profunctor.{max u w} A B) (P' : Profunctor.{max u w} B C)
    (X : A) {Y Y' : Cᵒᵖ} (g : Y ⟶ Y') (b : B)
    (p : (P.obj X).obj (op b)) (p' : (P'.obj b).obj Y) :
    ((P.comp P').obj X).map g (chosenCoend.ι (P.compDiagram P' X Y.unop) b (p, p')) =
      chosenCoend.ι (P.compDiagram P' X Y'.unop) b (p, (P'.obj b).map g p') := by
  rcases Y with ⟨Y⟩
  rcases Y' with ⟨Y'⟩
  exact (chosenCoend.ι_map_apply (P.compDiagramMap P' (𝟙 X) g.unop) b (p, p')).trans
    (by simp)

/-- Evaluation of `((P.comp P').map f).app Y` on a chosen coend inclusion `chosenCoend.ι`. -/
lemma comp_map_app_ι {A : Type*} [Category* A] {B : Type u} [Category* B]
    {C : Type*} [Category* C] (P : Profunctor.{max u w} A B) (P' : Profunctor.{max u w} B C)
    {X X' : A} (f : X ⟶ X') (Y : Cᵒᵖ) (b : B)
    (p : (P.obj X).obj (op b)) (p' : (P'.obj b).obj Y) :
    ((P.comp P').map f).app Y (chosenCoend.ι (P.compDiagram P' X Y.unop) b (p, p')) =
      chosenCoend.ι (P.compDiagram P' X' Y.unop) b ((P.map f).app (op b) p, p') := by
  rcases Y with ⟨Y⟩
  exact (chosenCoend.ι_map_apply (P.compDiagramMap P' f (𝟙 Y)) b (p, p')).trans
    (by simp)

/-- Evaluation of `P.whiskerLeft f` on a chosen coend inclusion `chosenCoend.ι`. -/
lemma whiskerLeft_app_app_ι {A B C : Type u}
    [Category* A] [Category* B] [Category* C]
    (P : Profunctor.{max u w} A B) {Q R : Profunctor.{max u w} B C} (f : Q ⟶ R)
    (X : A) (Y : Cᵒᵖ) (b : B) (p : (P.obj X).obj (op b)) (q : (Q.obj b).obj Y) :
    ((P.whiskerLeft f).app X).app Y (chosenCoend.ι (P.compDiagram Q X Y.unop) b (p, q)) =
      chosenCoend.ι (P.compDiagram R X Y.unop) b (p, (f.app b).app Y q) := by
  rcases Y with ⟨Y⟩
  rw [whiskerLeft_app_app]
  exact chosenCoend.ι_map_apply
    (F := P.compDiagram Q X Y) (G := P.compDiagram R X Y) _ b (p, q)

/-- Evaluation of `Profunctor.whiskerRight R f` on a chosen coend inclusion `chosenCoend.ι`. -/
lemma whiskerRight_app_app_ι {A B C : Type u}
    [Category* A] [Category* B] [Category* C]
    {P Q : Profunctor.{max u w} A B} (R : Profunctor.{max u w} B C) (f : P ⟶ Q)
    (X : A) (Y : Cᵒᵖ) (b : B) (p : (P.obj X).obj (op b)) (r : (R.obj b).obj Y) :
    ((Profunctor.whiskerRight R f).app X).app Y
        (chosenCoend.ι (P.compDiagram R X Y.unop) b (p, r)) =
      chosenCoend.ι (Q.compDiagram R X Y.unop) b ((f.app X).app (op b) p, r) := by
  rcases Y with ⟨Y⟩
  rw [whiskerRight_app_app]
  exact chosenCoend.ι_map_apply
    (F := P.compDiagram R X Y) (G := Q.compDiagram R X Y) _ b (p, r)

/-- Evaluation of `P.leftUnitor.hom` on a chosen coend inclusion `chosenCoend.ι`. -/
@[simp]
lemma leftUnitor_hom_app_app_ι {A : Type u} [Category.{u} A] {B : Type u} [Category* B]
    (P : Profunctor.{u} A B) (X : A) (Y : Bᵒᵖ) (a : A) (f : a ⟶ X) (p : (P.obj a).obj Y) :
    dsimp% ((P.leftUnitor).hom.app X).app Y
        (chosenCoend.ι (Profunctor.id.compDiagram P X Y.unop) a (f, p)) =
      (P.map f).app Y p := by
  rw [chosenCoend.ι_apply]
  exact leftUnitor_hom_app_app_mk P X Y a f p

-- Mathlib already simplifies `leftUnitor.inv` to a quotient constructor. Keep this
-- generator-form rule explicit, since tagging it simp would violate simpNF.
/-- The inverse left unitor inserts the identity morphism at the covariant endpoint. -/
lemma leftUnitor_inv_app_app_apply {A : Type u} [Category.{u} A] {B : Type u} [Category* B]
    (P : Profunctor.{u} A B) (X : A) (Y : Bᵒᵖ) (p : (P.obj X).obj Y) :
    dsimp% ((P.leftUnitor.inv.app X).app Y) p =
      chosenCoend.ι (Profunctor.id.compDiagram P X Y.unop) X (𝟙 X, p) := by
  rw [leftUnitor_inv_app_app, chosenCoend.ι_apply]
  -- The remaining coercion evaluates the displayed type-valued function.
  rfl

/-- Evaluation of `P.rightUnitor.hom` on a chosen coend inclusion `chosenCoend.ι`. -/
@[simp]
lemma rightUnitor_hom_app_app_ι {A : Type u} [Category* A] {B : Type u} [Category.{u} B]
    (P : Profunctor.{u} A B) (X : A) (Y : Bᵒᵖ) (b : B) (p : (P.obj X).obj (op b))
    (g : Y.unop ⟶ b) :
    dsimp% ((P.rightUnitor).hom.app X).app Y
        (chosenCoend.ι (P.compDiagram Profunctor.id X Y.unop) b (p, g)) =
      (P.obj X).map g.op p := by
  rw [chosenCoend.ι_apply]
  exact rightUnitor_hom_app_app_mk P X Y b p g

/-- The inverse right unitor inserts the identity morphism at the contravariant endpoint. -/
lemma rightUnitor_inv_app_app_apply {A : Type u} [Category* A] {B : Type u} [Category.{u} B]
    (P : Profunctor.{u} A B) (X : A) (Y : Bᵒᵖ) (p : (P.obj X).obj Y) :
    dsimp% ((P.rightUnitor.inv.app X).app Y) p =
      chosenCoend.ι (P.compDiagram Profunctor.id X Y.unop) Y.unop (p, 𝟙 Y.unop) := by
  rw [rightUnitor_inv_app_app, chosenCoend.ι_apply]
  -- The remaining coercion evaluates the displayed type-valued function.
  rfl

/-- Evaluation of `(associator P Q R).hom` on nested chosen coend inclusions `chosenCoend.ι`. -/
@[simp]
lemma associator_hom_app_app_ι {A B C D : Type u}
    [Category* A] [Category* B] [Category* C] [Category* D]
    (P : Profunctor.{max w u} A B) (Q : Profunctor.{max w u} B C) (R : Profunctor.{max w u} C D)
    (X : A) (Y : Dᵒᵖ) (b : B) (c : C)
    (p : (P.obj X).obj (op b)) (q : (Q.obj b).obj (op c)) (r : (R.obj c).obj Y) :
    dsimp% (((associator.{w} P Q R).hom.app X).app Y)
        (chosenCoend.ι ((P.comp Q).compDiagram R X Y.unop) c
          (chosenCoend.ι (P.compDiagram Q X c) b (p, q), r)) =
      chosenCoend.ι (P.compDiagram (Q.comp R) X Y.unop) b
        (p, chosenCoend.ι (Q.compDiagram R b Y.unop) c (q, r)) := by
  exact associator_hom_app_app_mk P Q R X Y b c p q r

/-- Evaluation of `(associator P Q R).inv` on nested chosen coend inclusions `chosenCoend.ι`. -/
@[simp]
lemma associator_inv_app_app_ι {A B C D : Type u}
    [Category* A] [Category* B] [Category* C] [Category* D]
    (P : Profunctor.{max w u} A B) (Q : Profunctor.{max w u} B C) (R : Profunctor.{max w u} C D)
    (X : A) (Y : Dᵒᵖ) (b : B) (c : C)
    (p : (P.obj X).obj (op b)) (q : (Q.obj b).obj (op c)) (r : (R.obj c).obj Y) :
    dsimp% (((associator.{w} P Q R).inv.app X).app Y)
        (chosenCoend.ι (P.compDiagram (Q.comp R) X Y.unop) b
          (p, chosenCoend.ι (Q.compDiagram R b Y.unop) c (q, r))) =
      chosenCoend.ι ((P.comp Q).compDiagram R X Y.unop) c
        (chosenCoend.ι (P.compDiagram Q X c) b (p, q), r) := by
  exact associator_inv_app_app_mk P Q R X Y b c p q r

end CategoryTheory.Profunctor
