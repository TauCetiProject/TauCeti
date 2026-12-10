/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Profunctor.Basic
public import TauCeti.CategoryTheory.Profunctor.Comp

/-!
# Horizontal framed morphisms of profunctors

This file develops horizontal composition `framedHComp` of framed cells, its interchange law
with the vertical composition from `Profunctor.Basic`, and naturality of the profunctor unitors
and associator against arbitrary framed cells.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories 20 (2008), no. 18, 650–738, Examples 2.5 and 4.15.
-/

public section

universe w v u u₁ u₂

open Opposite

namespace CategoryTheory.Profunctor

section Horizontal

open Limits Types

-- The two middle categories have independent object universes. Explicit residual universes
-- select the same standard type-valued coend instances on both rows without inverting maxima.
private def framedHCompAppMap {A : Type*} [Category* A] {B : Type u} [Category* B]
    {C : Type*} [Category* C] {A' : Type*} [Category* A'] {B' : Type u₁} [Category* B']
    {C' : Type*} [Category* C']
    {P : Profunctor.{max u u₁ w} A B} {P' : Profunctor.{max u u₁ w} B C}
    {Q : Profunctor.{max u u₁ w} A' B'} {Q' : Profunctor.{max u u₁ w} B' C'}
    {F : A ⥤ A'} {G : B ⥤ B'} {H : C ⥤ C'}
    (α : P ⟶ Q.whiskerLeft₂ F G) (β : P' ⟶ Q'.whiskerLeft₂ G H)
    (X : A) (Y : C) (b : B) :
    ((P.compDiagram P' X Y).obj (op b)).obj b ⟶
      @chosenCoend _ _ _ _ (Q.compDiagram Q' (F.obj X) (H.obj Y))
        (instChosenCoendsType.{max u u₁ w}) :=
  ↾fun x : (P.obj X).obj (op b) × (P'.obj b).obj (op Y) ↦
    @chosenCoend.ι _ _ _ _ (Q.compDiagram Q' (F.obj X) (H.obj Y))
        (instChosenCoendsType.{max u u₁ w})
      (G.obj b) ((α.app X).app (op b) x.1, (β.app b).app (op Y) x.2)

private lemma framedHCompAppMap_condition {A : Type*} [Category* A] {B : Type u} [Category* B]
    {C : Type*} [Category* C] {A' : Type*} [Category* A'] {B' : Type u₁} [Category* B']
    {C' : Type*} [Category* C']
    {P : Profunctor.{max u u₁ w} A B} {P' : Profunctor.{max u u₁ w} B C}
    {Q : Profunctor.{max u u₁ w} A' B'} {Q' : Profunctor.{max u u₁ w} B' C'}
    {F : A ⥤ A'} {G : B ⥤ B'} {H : C ⥤ C'}
    (α : P ⟶ Q.whiskerLeft₂ F G) (β : P' ⟶ Q'.whiskerLeft₂ G H)
    (X : A) (Y : C) ⦃b₁ b₂ : B⦄ (g : b₁ ⟶ b₂) :
    ((P.compDiagram P' X Y).map g.op).app b₁ ≫
        framedHCompAppMap.{w} α β X Y b₁ =
      ((P.compDiagram P' X Y).obj (op b₂)).map g ≫
        framedHCompAppMap.{w} α β X Y b₂ := by
  ext ⟨p, p'⟩
  have hα := types_congr_hom ((α.app X).naturality g.op) p
  have hβ := types_congr_hom (NatTrans.congr_app (β.naturality g) (op Y)) p'
  have hcond := types_congr_hom
    (@chosenCoend.condition _ _ _ _ (Q.compDiagram Q' (F.obj X) (H.obj Y))
        (instChosenCoendsType.{max u u₁ w}) _ _ (G.map g))
    ((α.app X).app (op b₂) p, (β.app b₁).app (op Y) p')
  -- Expand the product diagram maps so the dinaturality condition has pointwise arguments.
  dsimp [framedHCompAppMap, compDiagram] at hcond ⊢
  dsimp at hα hβ hcond
  erw [hα, hβ]
  exact hcond

private def framedHCompApp {A : Type*} [Category* A] {B : Type u} [Category* B]
    {C : Type*} [Category* C] {A' : Type*} [Category* A'] {B' : Type u₁} [Category* B']
    {C' : Type*} [Category* C']
    {P : Profunctor.{max u u₁ w} A B} {P' : Profunctor.{max u u₁ w} B C}
    {Q : Profunctor.{max u u₁ w} A' B'} {Q' : Profunctor.{max u u₁ w} B' C'}
    {F : A ⥤ A'} {G : B ⥤ B'} {H : C ⥤ C'}
    (α : P ⟶ Q.whiskerLeft₂ F G) (β : P' ⟶ Q'.whiskerLeft₂ G H)
    (X : A) (Y : Cᵒᵖ) :
    ((P.comp.{max u u₁ w} P').obj X).obj Y ⟶
      (((Q.comp.{max u u₁ w} Q').whiskerLeft₂ F H).obj X).obj Y :=
  chosenCoend.desc (framedHCompAppMap.{w} α β X Y.unop)
    (framedHCompAppMap_condition.{w} α β X Y.unop)

private lemma framedHCompApp_ι {A : Type*} [Category* A] {B : Type u} [Category* B]
    {C : Type*} [Category* C] {A' : Type*} [Category* A'] {B' : Type u₁} [Category* B']
    {C' : Type*} [Category* C']
    {P : Profunctor.{max u u₁ w} A B} {P' : Profunctor.{max u u₁ w} B C}
    {Q : Profunctor.{max u u₁ w} A' B'} {Q' : Profunctor.{max u u₁ w} B' C'}
    {F : A ⥤ A'} {G : B ⥤ B'} {H : C ⥤ C'}
    (α : P ⟶ Q.whiskerLeft₂ F G) (β : P' ⟶ Q'.whiskerLeft₂ G H)
    (X : A) (Y : Cᵒᵖ) (b : B) (p : (P.obj X).obj (op b)) (p' : (P'.obj b).obj Y) :
    framedHCompApp.{w} α β X Y (@chosenCoend.ι _ _ _ _ (P.compDiagram P' X Y.unop)
        (instChosenCoendsType.{max u u₁ w}) b (p, p')) =
      @chosenCoend.ι _ _ _ _ (Q.compDiagram Q' (F.obj X) (H.obj Y.unop))
        (instChosenCoendsType.{max u u₁ w}) (G.obj b)
        ((α.app X).app (op b) p, (β.app b).app Y p') := by
  rcases Y with ⟨Y⟩
  let : ChosenCoendsOfShape B (Type (max u u₁ w)) := instChosenCoendsType.{max u u₁ w}
  exact congrArg (fun φ ↦ φ (p, p')) (chosenCoend.ι_desc
    (framedHCompAppMap.{w} α β X Y)
    (framedHCompAppMap_condition.{w} α β X Y) b)

/-- Horizontal composition of framed morphisms of profunctors. -/
def framedHComp {A : Type*} [Category* A] {B : Type u} [Category* B] {C : Type*} [Category* C]
    {A' : Type*} [Category* A'] {B' : Type u₁} [Category* B'] {C' : Type*} [Category* C']
    {P : Profunctor.{max u u₁ w} A B} {P' : Profunctor.{max u u₁ w} B C}
    {Q : Profunctor.{max u u₁ w} A' B'} {Q' : Profunctor.{max u u₁ w} B' C'}
    {F : A ⥤ A'} {G : B ⥤ B'} {H : C ⥤ C'}
    (α : P ⟶ Q.whiskerLeft₂ F G) (β : P' ⟶ Q'.whiskerLeft₂ G H) :
    P.comp.{max u u₁ w} P' ⟶ (Q.comp.{max u u₁ w} Q').whiskerLeft₂ F H where
  app X :=
    { app Y := framedHCompApp.{w} α β X Y
      naturality Y Y' g := by
        apply chosenCoend.hom_ext
        intro b
        ext ⟨p, p'⟩
        have hβ := types_congr_hom ((β.app b).naturality g) p'
        -- The composition-map lemmas identify chosen-coend types with composite objects;
        -- use their instantiated equations so simp need not unfold that boundary.
        have lhs := (congrArg (framedHCompApp.{w} α β X Y')
          (comp_obj_map_ι.{max u u₁ w} P P' X g b p p')).trans
          (framedHCompApp_ι.{w} α β X Y' b p ((P'.obj b).map g p'))
        have rhs := (congrArg (((Q.comp.{max u u₁ w} Q').whiskerLeft₂ F H).obj X |>.map g)
          (framedHCompApp_ι.{w} α β X Y b p p')).trans
          (comp_obj_map_ι Q Q' (F.obj X) (H.map g.unop).op (G.obj b) _ _)
        exact lhs.trans ((congrArg (fun v ↦ chosenCoend.ι
          (Q.compDiagram Q' (F.obj X) (H.obj Y'.unop)) (G.obj b) ((α.app X).app (op b) p, v))
          hβ).trans rhs.symm) }
  naturality X X' f := by
    apply NatTrans.ext
    funext Y
    apply chosenCoend.hom_ext
    intro b
    ext ⟨p, p'⟩
    have hα := types_congr_hom (NatTrans.congr_app (α.naturality f) (op b)) p
    -- The same coend/composite-object identification is needed in the covariant variable.
    have lhs := (congrArg (framedHCompApp.{w} α β X' Y)
      (comp_map_app_ι.{max u u₁ w} P P' f Y b p p')).trans
      (framedHCompApp_ι.{w} α β X' Y b ((P.map f).app (op b) p) p')
    have rhs := (congrArg ((((Q.comp.{max u u₁ w} Q').whiskerLeft₂ F H).map f).app Y)
      (framedHCompApp_ι.{w} α β X Y b p p')).trans
      (comp_map_app_ι Q Q' (F.map f) (op (H.obj Y.unop)) (G.obj b) _ _)
    exact lhs.trans ((congrArg (fun u ↦ chosenCoend.ι
      (Q.compDiagram Q' (F.obj X') (H.obj Y.unop)) (G.obj b) (u, (β.app b).app Y p'))
      hα).trans rhs.symm)

@[simp]
lemma framedHComp_app_app_ι {A : Type*} [Category* A] {B : Type u} [Category* B]
    {C : Type*} [Category* C] {A' : Type*} [Category* A'] {B' : Type u₁} [Category* B']
    {C' : Type*} [Category* C']
    {P : Profunctor.{max u u₁ w} A B} {P' : Profunctor.{max u u₁ w} B C}
    {Q : Profunctor.{max u u₁ w} A' B'} {Q' : Profunctor.{max u u₁ w} B' C'}
    {F : A ⥤ A'} {G : B ⥤ B'} {H : C ⥤ C'}
    (α : P ⟶ Q.whiskerLeft₂ F G) (β : P' ⟶ Q'.whiskerLeft₂ G H)
    (X : A) (Y : Cᵒᵖ) (b : B) (p : (P.obj X).obj (op b)) (p' : (P'.obj b).obj Y) :
    dsimp% ((framedHComp.{w} α β).app X).app Y
        (@chosenCoend.ι _ _ _ _ (P.compDiagram P' X Y.unop)
        (instChosenCoendsType.{max u u₁ w}) b (p, p')) =
      @chosenCoend.ι _ _ _ _ (Q.compDiagram Q' (F.obj X) (H.obj Y.unop))
        (instChosenCoendsType.{max u u₁ w}) (G.obj b)
        ((α.app X).app (op b) p, (β.app b).app Y p') :=
  framedHCompApp_ι.{w} α β X Y b p p'

/-- Horizontal composition preserves vertical identity cells. -/
@[simp]
lemma framedHComp_framedId {A : Type*} [Category* A] {B : Type u} [Category* B]
    {C : Type*} [Category* C] (P : Profunctor.{max u w} A B)
    (P' : Profunctor.{max u w} B C) :
    framedHComp.{w} (framedId P) (framedId P') = framedId (P.comp.{max u w} P') := by
  refine comp_hom_ext.{max u w} fun X Y b p p' ↦ ?_
  -- `erw` crosses the coend/composite-object boundary to apply the framed evaluation rules.
  erw [framedHComp_app_app_ι.{w}, framedId_app_app_apply, framedId_app_app_apply,
    framedId_app_app_apply]
  -- Identity functors reduce definitionally on objects.
  rfl

/-- Interchange law for vertical and horizontal composition of framed morphisms of profunctors. -/
lemma framedHComp_framedVComp {A : Type*} [Category* A] {B : Type u} [Category* B]
    {C : Type*} [Category* C] {A' : Type*} [Category* A'] {B' : Type u₁} [Category* B']
    {C' : Type*} [Category* C'] {A'' : Type*} [Category* A''] {B'' : Type u₂} [Category* B'']
    {C'' : Type*} [Category* C'']
    {P : Profunctor.{max u u₁ u₂ w} A B} {P' : Profunctor.{max u u₁ u₂ w} B C}
    {Q : Profunctor.{max u u₁ u₂ w} A' B'} {Q' : Profunctor.{max u u₁ u₂ w} B' C'}
    {R : Profunctor.{max u u₁ u₂ w} A'' B''} {R' : Profunctor.{max u u₁ u₂ w} B'' C''}
    {F : A ⥤ A'} {G : B ⥤ B'} {H : C ⥤ C'}
    {F' : A' ⥤ A''} {G' : B' ⥤ B''} {H' : C' ⥤ C''}
    {F'' : A ⥤ A''} {G'' : B ⥤ B''} {H'' : C ⥤ C''}
    (α : P ⟶ Q.whiskerLeft₂ F G) (α' : Q ⟶ R.whiskerLeft₂ F' G')
    (β : P' ⟶ Q'.whiskerLeft₂ G H) (β' : Q' ⟶ R'.whiskerLeft₂ G' H')
    (hF : F ⋙ F' = F'') (hG : G ⋙ G' = G'') (hH : H ⋙ H' = H'') :
    framedHComp.{max u u₁ u₂ w} (framedVComp α α' hF hG) (framedVComp β β' hG hH) =
      framedVComp (framedHComp.{max u u₁ u₂ w} α β) (framedHComp.{max u u₁ u₂ w} α' β') hF hH := by
  subst hF hG hH
  refine comp_hom_ext.{max u u₁ u₂ w} fun X Y b p p' ↦ ?_
  -- `erw` crosses the coend/composite-object boundary before evaluating vertical/horizontal cells.
  erw [framedHComp_app_app_ι.{max u u₁ u₂ w}, framedVComp_app_app_apply,
    framedVComp_app_app_apply, framedVComp_app_app_apply, framedHComp_app_app_ι.{max u u₁ u₂ w},
    framedHComp_app_app_ι.{max u u₁ u₂ w}]
  -- Reflexive frame casts and `unop (op Y.unop)` reduce definitionally to the same generator.
  rfl

/-- Naturality of `Profunctor.leftUnitor` against an arbitrary framed morphism. -/
lemma leftUnitor_naturality_framed {A B C D : Type u}
    [Category.{u} A] [Category* B] [Category.{u} C] [Category* D]
    {P : Profunctor.{u} A B} {Q : Profunctor.{u} C D} {F : A ⥤ C} {G : B ⥤ D}
    (α : P ⟶ Q.whiskerLeft₂ F G) :
    framedHComp F.profunctorUnitMap α ≫ whiskerLeft₂Map Q.leftUnitor.hom F G =
      P.leftUnitor.hom ≫ α := by
  refine comp_hom_ext fun X Y a f p ↦ ?_
  -- `erw` identifies composite objects with the chosen coend before evaluating generators.
  erw [NatTrans.comp_app_app_apply, NatTrans.comp_app_app_apply, whiskerLeft₂Map_app_app,
    framedHComp_app_app_ι, Functor.profunctorUnitMap_app_app_apply,
    leftUnitor_hom_app_app_ι, leftUnitor_hom_app_app_ι]
  exact (types_congr_hom (NatTrans.congr_app (α.naturality f) Y) p).symm

/-- Naturality of `Profunctor.leftUnitor` phrased via `framedVComp`. -/
lemma framedVComp_leftUnitor_naturality {A B C D : Type u}
    [Category.{u} A] [Category* B] [Category.{u} C] [Category* D]
    {P : Profunctor.{u} A B} {Q : Profunctor.{u} C D} {F : A ⥤ C} {G : B ⥤ D}
    (α : P ⟶ Q.whiskerLeft₂ F G) :
    framedVComp (framedHComp F.profunctorUnitMap α) (Q.leftUnitor.hom ≫ Q.whiskerLeft₂IdIso.inv)
        (Functor.comp_id F) (Functor.comp_id G) =
      framedVComp (P.leftUnitor.hom ≫ P.whiskerLeft₂IdIso.inv) α
        (Functor.id_comp F) (Functor.id_comp G) := by
  rw [framedVComp_globular_right, framedVComp_globular_left]
  exact leftUnitor_naturality_framed α

/-- Naturality of `Profunctor.rightUnitor` against an arbitrary framed morphism. -/
lemma rightUnitor_naturality_framed {A B C D : Type u}
    [Category* A] [Category.{u} B] [Category* C] [Category.{u} D]
    {P : Profunctor.{u} A B} {Q : Profunctor.{u} C D} {F : A ⥤ C} {G : B ⥤ D}
    (α : P ⟶ Q.whiskerLeft₂ F G) :
    framedHComp α G.profunctorUnitMap ≫ whiskerLeft₂Map Q.rightUnitor.hom F G =
      P.rightUnitor.hom ≫ α := by
  refine comp_hom_ext fun X Y b p g ↦ ?_
  -- `erw` identifies composite objects with the chosen coend before evaluating generators.
  erw [NatTrans.comp_app_app_apply, NatTrans.comp_app_app_apply, whiskerLeft₂Map_app_app,
    framedHComp_app_app_ι, Functor.profunctorUnitMap_app_app_apply,
    rightUnitor_hom_app_app_ι, rightUnitor_hom_app_app_ι]
  exact (types_congr_hom ((α.app X).naturality g.op) p).symm

/-- Naturality of `Profunctor.rightUnitor` phrased via `framedVComp`. -/
lemma framedVComp_rightUnitor_naturality {A B C D : Type u}
    [Category* A] [Category.{u} B] [Category* C] [Category.{u} D]
    {P : Profunctor.{u} A B} {Q : Profunctor.{u} C D} {F : A ⥤ C} {G : B ⥤ D}
    (α : P ⟶ Q.whiskerLeft₂ F G) :
    framedVComp (framedHComp α G.profunctorUnitMap) (Q.rightUnitor.hom ≫ Q.whiskerLeft₂IdIso.inv)
        (Functor.comp_id F) (Functor.comp_id G) =
      framedVComp (P.rightUnitor.hom ≫ P.whiskerLeft₂IdIso.inv) α
        (Functor.id_comp F) (Functor.id_comp G) := by
  rw [framedVComp_globular_right, framedVComp_globular_left]
  exact rightUnitor_naturality_framed α

/-- Naturality of `Profunctor.associator` against arbitrary framed morphisms. -/
lemma associator_naturality_framed {A B C D A' B' C' D' : Type u}
    [Category* A] [Category* B] [Category* C] [Category* D]
    [Category* A'] [Category* B'] [Category* C'] [Category* D']
    {P : Profunctor.{max u w} A B} {P' : Profunctor.{max u w} B C}
    {P'' : Profunctor.{max u w} C D}
    {Q : Profunctor.{max u w} A' B'} {Q' : Profunctor.{max u w} B' C'}
    {Q'' : Profunctor.{max u w} C' D'}
    {F : A ⥤ A'} {G : B ⥤ B'} {H : C ⥤ C'} {K : D ⥤ D'}
    (α : P ⟶ Q.whiskerLeft₂ F G) (β : P' ⟶ Q'.whiskerLeft₂ G H)
    (γ : P'' ⟶ Q''.whiskerLeft₂ H K) :
    framedHComp (framedHComp α β) γ ≫ whiskerLeft₂Map (Q.associator Q' Q'').hom F K =
      (P.associator P' P'').hom ≫ framedHComp α (framedHComp β γ) := by
  refine comp_comp_hom_ext fun X Y b c p q r ↦ ?_
  -- `erw` identifies nested composite objects with chosen coends before evaluating maps.
  erw [NatTrans.comp_app_app_apply, NatTrans.comp_app_app_apply, whiskerLeft₂Map_app_app,
    framedHComp_app_app_ι.{max u w}, framedHComp_app_app_ι.{max u w},
    associator_hom_app_app_ι, associator_hom_app_app_ι,
    framedHComp_app_app_ι.{max u w}, framedHComp_app_app_ι.{max u w}]

/-- Naturality of `Profunctor.associator` phrased via `framedVComp`. -/
lemma framedVComp_associator_naturality {A B C D A' B' C' D' : Type u}
    [Category* A] [Category* B] [Category* C] [Category* D]
    [Category* A'] [Category* B'] [Category* C'] [Category* D']
    {P : Profunctor.{max u w} A B} {P' : Profunctor.{max u w} B C}
    {P'' : Profunctor.{max u w} C D}
    {Q : Profunctor.{max u w} A' B'} {Q' : Profunctor.{max u w} B' C'}
    {Q'' : Profunctor.{max u w} C' D'}
    {F : A ⥤ A'} {G : B ⥤ B'} {H : C ⥤ C'} {K : D ⥤ D'}
    (α : P ⟶ Q.whiskerLeft₂ F G) (β : P' ⟶ Q'.whiskerLeft₂ G H)
    (γ : P'' ⟶ Q''.whiskerLeft₂ H K) :
    framedVComp (framedHComp (framedHComp α β) γ)
        ((Q.associator Q' Q'').hom ≫ ((Q.comp (Q'.comp Q'')).whiskerLeft₂IdIso.inv))
        (Functor.comp_id F) (Functor.comp_id K) =
      framedVComp ((P.associator P' P'').hom ≫ ((P.comp (P'.comp P'')).whiskerLeft₂IdIso.inv))
        (framedHComp α (framedHComp β γ)) (Functor.id_comp F) (Functor.id_comp K) := by
  rw [framedVComp_globular_right, framedVComp_globular_left]
  exact associator_naturality_framed α β γ

end Horizontal

end CategoryTheory.Profunctor
