/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.CategoryTheory.Center.Basic
public import Mathlib.CategoryTheory.Profunctor.Bicategory
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.GroupTheory.Submonoid.Center
public import TauCeti.CategoryTheory.Profunctor.Comp

/-!
# Framed morphisms of profunctors

A framed morphism (or cell) from a profunctor `P : Profunctor C D` to `Q : Profunctor C' D'`
along functors `F : C ⥤ C'` and `G : D ⥤ D'` is a natural transformation
`P ⟶ Q.whiskerLeft₂ F G`. This file develops the double-categorical algebra of these framed
morphisms on Mathlib's `CategoryTheory.Profunctor`:

* Functoriality of `Profunctor.whiskerLeft₂` (`whiskerLeft₂Map`, `whiskerLeft₂IdIso`,
  `whiskerLeft₂CompIso`).
* Vertical identity `framedId`, vertical composition `framedVComp` (with supplied composite
  functors so no `eqToHom` leaks into globular cells), unit cells
  `CategoryTheory.Functor.profunctorUnitMap`, and the vertical unit, associativity, and
  functoriality laws.
* Horizontal composition `framedHComp` on `Profunctor.comp`, the interchange law
  `framedHComp_framedVComp`, and naturality of `Profunctor.leftUnitor`, `Profunctor.rightUnitor`,
  and `Profunctor.associator` against arbitrary framed cells.
* The Yoneda equivalence `TauCeti.CategoryTheory.Profunctor.idHomWhiskerLeft₂Equiv` identifying
  framed morphisms `Profunctor.id ⟶ Profunctor.id.whiskerLeft₂ F G` with natural transformations
  `G ⟶ F` (compatibly with `CategoryTheory.Functor.profunctorUnitMap` and `framedVComp`), the
  monoid isomorphism `TauCeti.CategoryTheory.Profunctor.idEndMulEquiv :
  End (Profunctor.id (C := C)) ≃* CatCenter C`, and its specialization
  `TauCeti.CategoryTheory.Profunctor.singleObjIdEndMulEquiv` to `SingleObj M`, yielding a concrete
  witness (`M = Multiplicative ℕ`) that globular endomorphisms of `Profunctor.id` need not be
  subsingleton.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories 20 (2008), no. 18, 650–738, Examples 2.5 and 4.15.
* `Mathlib.CategoryTheory.Profunctor.Basic`, `Comp`, `Bicategory`.
-/

public section

universe w v u

open Opposite

namespace CategoryTheory.Profunctor

section WhiskerLeft₂

variable {A : Type*} [Category* A] {B : Type*} [Category* B]
  {C : Type*} [Category* C] {D : Type*} [Category* D]
  {E : Type*} [Category* E] {F' : Type*} [Category* F']

/-- Action of `Profunctor.whiskerLeft₂` on natural transformations of profunctors. -/
def whiskerLeft₂Map {P Q : Profunctor.{w} C D} (α : P ⟶ Q) (F : A ⥤ C) (G : B ⥤ D) :
    P.whiskerLeft₂ F G ⟶ Q.whiskerLeft₂ F G :=
  (((Functor.whiskeringLeft₂ _).obj F).obj G.op).map α

@[simp]
lemma whiskerLeft₂Map_app_app {P Q : Profunctor.{w} C D} (α : P ⟶ Q) (F : A ⥤ C) (G : B ⥤ D)
    (X : A) (Y : Bᵒᵖ) :
    ((whiskerLeft₂Map α F G).app X).app Y = (α.app (F.obj X)).app (op (G.obj Y.unop)) := by
  dsimp only [whiskerLeft₂Map]
  rfl

@[simp]
lemma whiskerLeft₂Map_id (P : Profunctor.{w} C D) (F : A ⥤ C) (G : B ⥤ D) :
    whiskerLeft₂Map (𝟙 P) F G = 𝟙 (P.whiskerLeft₂ F G) := by
  dsimp only [whiskerLeft₂Map]
  exact (((Functor.whiskeringLeft₂ _).obj F).obj G.op).map_id P

@[simp]
lemma whiskerLeft₂Map_comp {P Q R : Profunctor.{w} C D} (α : P ⟶ Q) (β : Q ⟶ R)
    (F : A ⥤ C) (G : B ⥤ D) :
    whiskerLeft₂Map (α ≫ β) F G = whiskerLeft₂Map α F G ≫ whiskerLeft₂Map β F G := by
  dsimp only [whiskerLeft₂Map]
  exact (((Functor.whiskeringLeft₂ _).obj F).obj G.op).map_comp α β

/-- Whiskering a profunctor with identity functors is naturally isomorphic to itself. -/
def whiskerLeft₂IdIso (P : Profunctor.{w} C D) : P.whiskerLeft₂ (𝟭 C) (𝟭 D) ≅ P where
  hom :=
    { app _ :=
        { app _ := TypeCat.ofHom id
          naturality _ _ _ := rfl }
      naturality _ _ _ := rfl }
  inv :=
    { app _ :=
        { app _ := TypeCat.ofHom id
          naturality _ _ _ := rfl }
      naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

@[simp]
lemma whiskerLeft₂IdIso_hom_app_app_apply (P : Profunctor.{w} C D) (X : C) (Y : Dᵒᵖ)
    (p : ((P.whiskerLeft₂ (𝟭 C) (𝟭 D)).obj X).obj Y) :
    ((P.whiskerLeft₂IdIso).hom.app X).app Y p = p := by
  dsimp only [whiskerLeft₂IdIso]
  rfl

@[simp]
lemma whiskerLeft₂IdIso_inv_app_app_apply (P : Profunctor.{w} C D) (X : C) (Y : Dᵒᵖ)
    (p : (P.obj X).obj Y) :
    ((P.whiskerLeft₂IdIso).inv.app X).app Y p = p := by
  dsimp only [whiskerLeft₂IdIso]
  rfl

@[reassoc (attr := simp)]
lemma whiskerLeft₂IdIso_hom_naturality {P Q : Profunctor.{w} C D} (α : P ⟶ Q) :
    whiskerLeft₂Map α (𝟭 C) (𝟭 D) ≫ Q.whiskerLeft₂IdIso.hom = P.whiskerLeft₂IdIso.hom ≫ α := by
  ext X Y x
  -- `whiskerLeft₂IdIso` is componentwise `id`, so both sides evaluate to `(α.app X).app Y x`.
  rfl

@[reassoc (attr := simp)]
lemma whiskerLeft₂IdIso_inv_naturality {P Q : Profunctor.{w} C D} (α : P ⟶ Q) :
    P.whiskerLeft₂IdIso.inv ≫ whiskerLeft₂Map α (𝟭 C) (𝟭 D) = α ≫ Q.whiskerLeft₂IdIso.inv := by
  ext X Y x
  -- `whiskerLeft₂IdIso` is componentwise `id`, so both sides evaluate to `(α.app X).app Y x`.
  rfl

/-- Whiskering a profunctor twice on both sides is naturally isomorphic to whiskering with the
composite functors. -/
def whiskerLeft₂CompIso (P : Profunctor.{w} E F')
    (F₁ : A ⥤ C) (G₁ : B ⥤ D) (F₂ : C ⥤ E) (G₂ : D ⥤ F') :
    (P.whiskerLeft₂ F₂ G₂).whiskerLeft₂ F₁ G₁ ≅ P.whiskerLeft₂ (F₁ ⋙ F₂) (G₁ ⋙ G₂) where
  hom :=
    { app _ :=
        { app _ := TypeCat.ofHom id
          naturality _ _ _ := rfl }
      naturality _ _ _ := rfl }
  inv :=
    { app _ :=
        { app _ := TypeCat.ofHom id
          naturality _ _ _ := rfl }
      naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

@[simp]
lemma whiskerLeft₂CompIso_hom_app_app_apply (P : Profunctor.{w} E F')
    (F₁ : A ⥤ C) (G₁ : B ⥤ D) (F₂ : C ⥤ E) (G₂ : D ⥤ F')
    (X : A) (Y : Bᵒᵖ) (p : (((P.whiskerLeft₂ F₂ G₂).whiskerLeft₂ F₁ G₁).obj X).obj Y) :
    ((P.whiskerLeft₂CompIso F₁ G₁ F₂ G₂).hom.app X).app Y p = p := by
  dsimp only [whiskerLeft₂CompIso]
  rfl

@[simp]
lemma whiskerLeft₂CompIso_inv_app_app_apply (P : Profunctor.{w} E F')
    (F₁ : A ⥤ C) (G₁ : B ⥤ D) (F₂ : C ⥤ E) (G₂ : D ⥤ F')
    (X : A) (Y : Bᵒᵖ) (p : ((P.whiskerLeft₂ (F₁ ⋙ F₂) (G₁ ⋙ G₂)).obj X).obj Y) :
    ((P.whiskerLeft₂CompIso F₁ G₁ F₂ G₂).inv.app X).app Y p = p := by
  dsimp only [whiskerLeft₂CompIso]
  rfl

@[reassoc (attr := simp)]
lemma whiskerLeft₂CompIso_hom_naturality {P Q : Profunctor.{w} E F'} (α : P ⟶ Q)
    (F₁ : A ⥤ C) (G₁ : B ⥤ D) (F₂ : C ⥤ E) (G₂ : D ⥤ F') :
    whiskerLeft₂Map (whiskerLeft₂Map α F₂ G₂) F₁ G₁ ≫
        (Q.whiskerLeft₂CompIso F₁ G₁ F₂ G₂).hom =
      (P.whiskerLeft₂CompIso F₁ G₁ F₂ G₂).hom ≫ whiskerLeft₂Map α (F₁ ⋙ F₂) (G₁ ⋙ G₂) := by
  ext X Y x
  -- `whiskerLeft₂CompIso` is componentwise `id`, so both sides evaluate identically.
  rfl

end WhiskerLeft₂

section Vertical

variable {A : Type*} [Category* A] {B : Type*} [Category* B]
  {C : Type*} [Category* C] {D : Type*} [Category* D]
  {E : Type*} [Category* E] {F' : Type*} [Category* F']
  {A' : Type*} [Category* A'] {B' : Type*} [Category* B']

/-- The vertical identity framed cell of a profunctor `P`. -/
def framedId (P : Profunctor.{w} C D) : P ⟶ P.whiskerLeft₂ (𝟭 C) (𝟭 D) :=
  P.whiskerLeft₂IdIso.inv

@[simp]
lemma framedId_app_app_apply (P : Profunctor.{w} C D) (X : C) (Y : Dᵒᵖ) (p : (P.obj X).obj Y) :
    ((framedId P).app X).app Y p = p := by
  dsimp only [framedId]
  exact whiskerLeft₂IdIso_inv_app_app_apply P X Y p

/-- Vertical composition of framed morphisms of profunctors, taking the composite frame functors
explicitly so that no `eqToHom` is required in downstream globular identities. -/
def framedVComp {P : Profunctor.{w} A B} {Q : Profunctor.{w} C D} {R : Profunctor.{w} E F'}
    {F₁ : A ⥤ C} {G₁ : B ⥤ D} {F₂ : C ⥤ E} {G₂ : D ⥤ F'} {F₃ : A ⥤ E} {G₃ : B ⥤ F'}
    (α : P ⟶ Q.whiskerLeft₂ F₁ G₁) (β : Q ⟶ R.whiskerLeft₂ F₂ G₂)
    (hF : F₁ ⋙ F₂ = F₃ := by cat_disch) (hG : G₁ ⋙ G₂ = G₃ := by cat_disch) :
    P ⟶ R.whiskerLeft₂ F₃ G₃ :=
  α ≫ whiskerLeft₂Map β F₁ G₁ ≫ (R.whiskerLeft₂CompIso F₁ G₁ F₂ G₂).hom ≫
    eqToHom (by rw [hF, hG])

@[simp]
lemma framedVComp_app_app_apply {P : Profunctor.{w} A B} {Q : Profunctor.{w} C D}
    {R : Profunctor.{w} E F'}
    {F₁ : A ⥤ C} {G₁ : B ⥤ D} {F₂ : C ⥤ E} {G₂ : D ⥤ F'} {F₃ : A ⥤ E} {G₃ : B ⥤ F'}
    (α : P ⟶ Q.whiskerLeft₂ F₁ G₁) (β : Q ⟶ R.whiskerLeft₂ F₂ G₂)
    (hF : F₁ ⋙ F₂ = F₃) (hG : G₁ ⋙ G₂ = G₃)
    (X : A) (Y : Bᵒᵖ) (p : (P.obj X).obj Y) :
    ((framedVComp α β hF hG).app X).app Y p =
      cast (by rw [← hF, ← hG]; rfl)
        (((β.app (F₁.obj X)).app (op (G₁.obj Y.unop))) (((α.app X).app Y) p)) := by
  subst hF hG
  rfl

lemma framedVComp_congr {P : Profunctor.{w} A B} {Q : Profunctor.{w} C D}
    {R : Profunctor.{w} E F'}
    {F₁ : A ⥤ C} {G₁ : B ⥤ D} {F₂ : C ⥤ E} {G₂ : D ⥤ F'} {F₃ : A ⥤ E} {G₃ : B ⥤ F'}
    {F₃' : A ⥤ E} {G₃' : B ⥤ F'}
    (α : P ⟶ Q.whiskerLeft₂ F₁ G₁) (β : Q ⟶ R.whiskerLeft₂ F₂ G₂)
    (hF : F₁ ⋙ F₂ = F₃) (hG : G₁ ⋙ G₂ = G₃) (hF' : F₃ = F₃') (hG' : G₃ = G₃') :
    framedVComp α β (hF.trans hF') (hG.trans hG') =
      framedVComp α β hF hG ≫ eqToHom (by rw [hF', hG']) := by
  subst hF' hG'
  simp [framedVComp]

@[simp]
lemma framedId_framedVComp {P : Profunctor.{w} A B} {Q : Profunctor.{w} C D}
    {F : A ⥤ C} {G : B ⥤ D} (α : P ⟶ Q.whiskerLeft₂ F G) :
    framedVComp (framedId P) α (Functor.id_comp F) (Functor.id_comp G) = α := by
  ext X Y p
  dsimp only [framedVComp, framedId, whiskerLeft₂IdIso, whiskerLeft₂CompIso, whiskerLeft₂Map]
  rfl

@[simp]
lemma framedVComp_framedId {P : Profunctor.{w} A B} {Q : Profunctor.{w} C D}
    {F : A ⥤ C} {G : B ⥤ D} (α : P ⟶ Q.whiskerLeft₂ F G) :
    framedVComp α (framedId Q) (Functor.comp_id F) (Functor.comp_id G) = α := by
  ext X Y p
  dsimp only [framedVComp, framedId, whiskerLeft₂IdIso, whiskerLeft₂CompIso, whiskerLeft₂Map]
  rfl

lemma framedVComp_assoc {P : Profunctor.{w} A B} {Q : Profunctor.{w} C D}
    {R : Profunctor.{w} E F'} {S : Profunctor.{w} A' B'}
    {F₁ : A ⥤ C} {G₁ : B ⥤ D} {F₂ : C ⥤ E} {G₂ : D ⥤ F'} {F₃ : E ⥤ A'} {G₃ : F' ⥤ B'}
    {F₁₂ : A ⥤ E} {G₁₂ : B ⥤ F'} {F₂₃ : C ⥤ A'} {G₂₃ : D ⥤ B'}
    {F₁₂₃ : A ⥤ A'} {G₁₂₃ : B ⥤ B'}
    (α : P ⟶ Q.whiskerLeft₂ F₁ G₁) (β : Q ⟶ R.whiskerLeft₂ F₂ G₂)
    (γ : R ⟶ S.whiskerLeft₂ F₃ G₃)
    (hF₁₂ : F₁ ⋙ F₂ = F₁₂) (hG₁₂ : G₁ ⋙ G₂ = G₁₂)
    (hF₂₃ : F₂ ⋙ F₃ = F₂₃) (hG₂₃ : G₂ ⋙ G₃ = G₂₃)
    (hF : F₁₂ ⋙ F₃ = F₁₂₃) (hG : G₁₂ ⋙ G₃ = G₁₂₃)
    (hF' : F₁ ⋙ F₂₃ = F₁₂₃) (hG' : G₁ ⋙ G₂₃ = G₁₂₃) :
    framedVComp (framedVComp α β hF₁₂ hG₁₂) γ hF hG =
      framedVComp α (framedVComp β γ hF₂₃ hG₂₃) hF' hG' := by
  subst hF₁₂ hG₁₂ hF₂₃ hG₂₃ hF hG
  ext X Y p
  dsimp only [framedVComp, whiskerLeft₂CompIso, whiskerLeft₂Map]
  rfl

end Vertical

end CategoryTheory.Profunctor

namespace CategoryTheory.Functor

open Profunctor

/-- The unit cell of a functor `F : C ⥤ D` as a framed morphism
`Profunctor.id (C := C) ⟶ (Profunctor.id (C := D)).whiskerLeft₂ F F`. -/
def profunctorUnitMap {C : Type*} [Category.{v} C] {D : Type*} [Category.{v} D] (F : C ⥤ D) :
    Profunctor.id (C := C) ⟶ (Profunctor.id (C := D)).whiskerLeft₂ F F where
  app X :=
    { app Y := TypeCat.ofHom fun f ↦ F.map f
      naturality Y Y' g := by
        ext f
        exact F.map_comp g.unop f }
  naturality X X' f := by
    ext Y g
    exact F.map_comp g f

@[simp]
lemma profunctorUnitMap_app_app_apply {C : Type*} [Category.{v} C] {D : Type*} [Category.{v} D]
    (F : C ⥤ D) (X : C) (Y : Cᵒᵖ) (f : Y.unop ⟶ X) :
    ((F.profunctorUnitMap.app X).app Y f) = F.map f := by
  dsimp only [profunctorUnitMap]
  rfl

@[simp]
lemma profunctorUnitMap_id (C : Type*) [Category.{v} C] :
    (𝟭 C).profunctorUnitMap = Profunctor.framedId (Profunctor.id (C := C)) := by
  ext X Y f
  dsimp only [profunctorUnitMap, Profunctor.framedId, Profunctor.whiskerLeft₂IdIso]

@[simp]
lemma profunctorUnitMap_comp {C : Type*} [Category.{v} C] {D : Type*} [Category.{v} D]
    {E : Type*} [Category.{v} E] (F : C ⥤ D) (G : D ⥤ E) (FG : C ⥤ E) (h : F ⋙ G = FG) :
    Profunctor.framedVComp F.profunctorUnitMap G.profunctorUnitMap h h =
      FG.profunctorUnitMap := by
  subst h
  ext X Y f
  exact Profunctor.framedVComp_app_app_apply F.profunctorUnitMap G.profunctorUnitMap rfl rfl X Y f

end CategoryTheory.Functor

namespace CategoryTheory.Profunctor

section Horizontal

open Limits Types

private def framedHCompAppMap {A : Type*} [Category* A] {B : Type u} [Category* B]
    {C : Type*} [Category* C] {A' : Type*} [Category* A'] {B' : Type u} [Category* B']
    {C' : Type*} [Category* C']
    {P : Profunctor.{max u w} A B} {P' : Profunctor.{max u w} B C}
    {Q : Profunctor.{max u w} A' B'} {Q' : Profunctor.{max u w} B' C'}
    {F : A ⥤ A'} {G : B ⥤ B'} {H : C ⥤ C'}
    (α : P ⟶ Q.whiskerLeft₂ F G) (β : P' ⟶ Q'.whiskerLeft₂ G H)
    (X : A) (Y : C) (b : B) :
    ((P.compDiagram P' X Y).obj (op b)).obj b ⟶
      chosenCoend (Q.compDiagram Q' (F.obj X) (H.obj Y)) :=
  ↾fun x : (P.obj X).obj (op b) × (P'.obj b).obj (op Y) ↦
    chosenCoend.ι (Q.compDiagram Q' (F.obj X) (H.obj Y))
      (G.obj b) ((α.app X).app (op b) x.1, (β.app b).app (op Y) x.2)

private lemma framedHCompAppMap_condition {A : Type*} [Category* A] {B : Type u} [Category* B]
    {C : Type*} [Category* C] {A' : Type*} [Category* A'] {B' : Type u} [Category* B']
    {C' : Type*} [Category* C']
    {P : Profunctor.{max u w} A B} {P' : Profunctor.{max u w} B C}
    {Q : Profunctor.{max u w} A' B'} {Q' : Profunctor.{max u w} B' C'}
    {F : A ⥤ A'} {G : B ⥤ B'} {H : C ⥤ C'}
    (α : P ⟶ Q.whiskerLeft₂ F G) (β : P' ⟶ Q'.whiskerLeft₂ G H)
    (X : A) (Y : C) ⦃b₁ b₂ : B⦄ (g : b₁ ⟶ b₂) :
    ((P.compDiagram P' X Y).map g.op).app b₁ ≫
        framedHCompAppMap α β X Y b₁ =
      ((P.compDiagram P' X Y).obj (op b₂)).map g ≫
        framedHCompAppMap α β X Y b₂ := by
  ext ⟨p, p'⟩
  have hα := types_congr_hom ((α.app X).naturality g.op) p
  have hβ := types_congr_hom (NatTrans.congr_app (β.naturality g) (op Y)) p'
  have hcond := types_congr_hom
    (chosenCoend.condition (Q.compDiagram Q' (F.obj X) (H.obj Y)) (G.map g))
    ((α.app X).app (op b₂) p, (β.app b₁).app (op Y) p')
  have step₁ : chosenCoend.ι (Q.compDiagram Q' (F.obj X) (H.obj Y)) (G.obj b₁)
      ((α.app X).app (op b₁) ((P.obj X).map g.op p), (β.app b₁).app (op Y) p') =
    chosenCoend.ι (Q.compDiagram Q' (F.obj X) (H.obj Y)) (G.obj b₁)
      ((Q.obj (F.obj X)).map (G.map g).op ((α.app X).app (op b₂) p), (β.app b₁).app (op Y) p') :=
    congrArg (fun u ↦ chosenCoend.ι (Q.compDiagram Q' (F.obj X) (H.obj Y))
      (G.obj b₁) (u, (β.app b₁).app (op Y) p')) hα
  have step₃ : chosenCoend.ι (Q.compDiagram Q' (F.obj X) (H.obj Y)) (G.obj b₂)
      ((α.app X).app (op b₂) p, (Q'.map (G.map g)).app _ ((β.app b₁).app (op Y) p')) =
    chosenCoend.ι (Q.compDiagram Q' (F.obj X) (H.obj Y)) (G.obj b₂)
      ((α.app X).app (op b₂) p, (β.app b₂).app (op Y) ((P'.map g).app (op Y) p')) :=
    congrArg (fun v ↦ chosenCoend.ι (Q.compDiagram Q' (F.obj X) (H.obj Y))
      (G.obj b₂) ((α.app X).app (op b₂) p, v)) hβ.symm
  exact step₁.trans (hcond.trans step₃)

private def framedHCompApp {A : Type*} [Category* A] {B : Type u} [Category* B]
    {C : Type*} [Category* C] {A' : Type*} [Category* A'] {B' : Type u} [Category* B']
    {C' : Type*} [Category* C']
    {P : Profunctor.{max u w} A B} {P' : Profunctor.{max u w} B C}
    {Q : Profunctor.{max u w} A' B'} {Q' : Profunctor.{max u w} B' C'}
    {F : A ⥤ A'} {G : B ⥤ B'} {H : C ⥤ C'}
    (α : P ⟶ Q.whiskerLeft₂ F G) (β : P' ⟶ Q'.whiskerLeft₂ G H)
    (X : A) (Y : Cᵒᵖ) :
    ((P.comp P').obj X).obj Y ⟶ (((Q.comp Q').whiskerLeft₂ F H).obj X).obj Y :=
  chosenCoend.desc (framedHCompAppMap α β X Y.unop) (framedHCompAppMap_condition α β X Y.unop)

private lemma framedHCompApp_ι {A : Type*} [Category* A] {B : Type u} [Category* B]
    {C : Type*} [Category* C] {A' : Type*} [Category* A'] {B' : Type u} [Category* B']
    {C' : Type*} [Category* C']
    {P : Profunctor.{max u w} A B} {P' : Profunctor.{max u w} B C}
    {Q : Profunctor.{max u w} A' B'} {Q' : Profunctor.{max u w} B' C'}
    {F : A ⥤ A'} {G : B ⥤ B'} {H : C ⥤ C'}
    (α : P ⟶ Q.whiskerLeft₂ F G) (β : P' ⟶ Q'.whiskerLeft₂ G H)
    (X : A) (Y : Cᵒᵖ) (b : B) (p : (P.obj X).obj (op b)) (p' : (P'.obj b).obj Y) :
    framedHCompApp α β X Y (chosenCoend.ι (P.compDiagram P' X Y.unop) b (p, p')) =
      chosenCoend.ι (Q.compDiagram Q' (F.obj X) (H.obj Y.unop)) (G.obj b)
        ((α.app X).app (op b) p, (β.app b).app Y p') := by
  rcases Y with ⟨Y⟩
  exact congrArg (fun φ ↦ φ (p, p')) (chosenCoend.ι_desc (framedHCompAppMap α β X Y)
    (framedHCompAppMap_condition α β X Y) b)

/-- Horizontal composition of framed morphisms of profunctors. -/
def framedHComp {A : Type*} [Category* A] {B : Type u} [Category* B] {C : Type*} [Category* C]
    {A' : Type*} [Category* A'] {B' : Type u} [Category* B'] {C' : Type*} [Category* C']
    {P : Profunctor.{max u w} A B} {P' : Profunctor.{max u w} B C}
    {Q : Profunctor.{max u w} A' B'} {Q' : Profunctor.{max u w} B' C'}
    {F : A ⥤ A'} {G : B ⥤ B'} {H : C ⥤ C'}
    (α : P ⟶ Q.whiskerLeft₂ F G) (β : P' ⟶ Q'.whiskerLeft₂ G H) :
    P.comp P' ⟶ (Q.comp Q').whiskerLeft₂ F H where
  app X :=
    { app Y := framedHCompApp α β X Y
      naturality Y Y' g := by
        apply chosenCoend.hom_ext
        intro b
        ext ⟨p, p'⟩
        have hβ := types_congr_hom ((β.app b).naturality g) p'
        have lhs := (congrArg (framedHCompApp α β X Y') (comp_obj_map_ι P P' X g b p p')).trans
          (framedHCompApp_ι α β X Y' b p ((P'.obj b).map g p'))
        have rhs := (congrArg (((Q.comp Q').whiskerLeft₂ F H).obj X |>.map g)
          (framedHCompApp_ι α β X Y b p p')).trans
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
    have lhs := (congrArg (framedHCompApp α β X' Y) (comp_map_app_ι P P' f Y b p p')).trans
      (framedHCompApp_ι α β X' Y b ((P.map f).app (op b) p) p')
    have rhs := (congrArg ((((Q.comp Q').whiskerLeft₂ F H).map f).app Y)
      (framedHCompApp_ι α β X Y b p p')).trans
      (comp_map_app_ι Q Q' (F.map f) (op (H.obj Y.unop)) (G.obj b) _ _)
    exact lhs.trans ((congrArg (fun u ↦ chosenCoend.ι
      (Q.compDiagram Q' (F.obj X') (H.obj Y.unop)) (G.obj b) (u, (β.app b).app Y p'))
      hα).trans rhs.symm)

@[simp]
lemma framedHComp_app_app_ι {A : Type*} [Category* A] {B : Type u} [Category* B]
    {C : Type*} [Category* C] {A' : Type*} [Category* A'] {B' : Type u} [Category* B']
    {C' : Type*} [Category* C']
    {P : Profunctor.{max u w} A B} {P' : Profunctor.{max u w} B C}
    {Q : Profunctor.{max u w} A' B'} {Q' : Profunctor.{max u w} B' C'}
    {F : A ⥤ A'} {G : B ⥤ B'} {H : C ⥤ C'}
    (α : P ⟶ Q.whiskerLeft₂ F G) (β : P' ⟶ Q'.whiskerLeft₂ G H)
    (X : A) (Y : Cᵒᵖ) (b : B) (p : (P.obj X).obj (op b)) (p' : (P'.obj b).obj Y) :
    dsimp% ((framedHComp α β).app X).app Y
        (chosenCoend.ι (P.compDiagram P' X Y.unop) b (p, p')) =
      chosenCoend.ι (Q.compDiagram Q' (F.obj X) (H.obj Y.unop)) (G.obj b)
        ((α.app X).app (op b) p, (β.app b).app Y p') :=
  framedHCompApp_ι α β X Y b p p'

@[simp]
lemma framedHComp_framedId {A : Type*} [Category* A] {B : Type u} [Category* B]
    {C : Type*} [Category* C] (P : Profunctor.{max u w} A B) (P' : Profunctor.{max u w} B C) :
    framedHComp (framedId P) (framedId P') = framedId (P.comp P') := by
  refine comp_hom_ext fun X Y b p p' ↦ ?_
  exact framedHComp_app_app_ι (framedId P) (framedId P') X Y b p p'

/-- Interchange law for vertical and horizontal composition of framed morphisms of profunctors. -/
lemma framedHComp_framedVComp {A : Type*} [Category* A] {B : Type u} [Category* B]
    {C : Type*} [Category* C] {A' : Type*} [Category* A'] {B' : Type u} [Category* B']
    {C' : Type*} [Category* C'] {A'' : Type*} [Category* A''] {B'' : Type u} [Category* B'']
    {C'' : Type*} [Category* C'']
    {P : Profunctor.{max u w} A B} {P' : Profunctor.{max u w} B C}
    {Q : Profunctor.{max u w} A' B'} {Q' : Profunctor.{max u w} B' C'}
    {R : Profunctor.{max u w} A'' B''} {R' : Profunctor.{max u w} B'' C''}
    {F : A ⥤ A'} {G : B ⥤ B'} {H : C ⥤ C'}
    {F' : A' ⥤ A''} {G' : B' ⥤ B''} {H' : C' ⥤ C''}
    {F'' : A ⥤ A''} {G'' : B ⥤ B''} {H'' : C ⥤ C''}
    (α : P ⟶ Q.whiskerLeft₂ F G) (α' : Q ⟶ R.whiskerLeft₂ F' G')
    (β : P' ⟶ Q'.whiskerLeft₂ G H) (β' : Q' ⟶ R'.whiskerLeft₂ G' H')
    (hF : F ⋙ F' = F'') (hG : G ⋙ G' = G'') (hH : H ⋙ H' = H'') :
    framedHComp (framedVComp α α' hF hG) (framedVComp β β' hG hH) =
      framedVComp (framedHComp α β) (framedHComp α' β') hF hH := by
  subst hF hG hH
  refine comp_hom_ext fun X Y b p p' ↦ ?_
  have hR : ((framedVComp (framedHComp α β) (framedHComp α' β') rfl rfl).app X).app Y
        (chosenCoend.ι (P.compDiagram P' X Y.unop) b (p, p')) =
      ((framedHComp α' β').app (F.obj X)).app (op (H.obj Y.unop))
        (((framedHComp α β).app X).app Y (chosenCoend.ι (P.compDiagram P' X Y.unop) b (p, p'))) :=
    framedVComp_app_app_apply (framedHComp α β) (framedHComp α' β') rfl rfl X Y
      (chosenCoend.ι (P.compDiagram P' X Y.unop) b (p, p'))
  have hL₁ : ((framedVComp α α' rfl rfl).app X).app (op b) p =
      (α'.app (F.obj X)).app (op (G.obj b)) ((α.app X).app (op b) p) :=
    framedVComp_app_app_apply α α' rfl rfl X (op b) p
  have hL₂ : ((framedVComp β β' rfl rfl).app b).app Y p' =
      (β'.app (G.obj b)).app (op (H.obj Y.unop)) ((β.app b).app Y p') :=
    framedVComp_app_app_apply β β' rfl rfl b Y p'
  have hR' := framedHComp_app_app_ι α' β' (F.obj X) (op (H.obj Y.unop)) (G.obj b)
    ((α.app X).app (op b) p) ((β.app b).app Y p')
  rw [hR, framedHComp_app_app_ι, hL₁, hL₂, framedHComp_app_app_ι, hR']
  rfl

/-- Naturality of `Profunctor.leftUnitor` against an arbitrary framed morphism. -/
lemma leftUnitor_naturality_framed {A B C D : Type u}
    [Category.{u} A] [Category* B] [Category.{u} C] [Category* D]
    {P : Profunctor.{u} A B} {Q : Profunctor.{u} C D} {F : A ⥤ C} {G : B ⥤ D}
    (α : P ⟶ Q.whiskerLeft₂ F G) :
    framedHComp F.profunctorUnitMap α ≫ whiskerLeft₂Map Q.leftUnitor.hom F G =
      P.leftUnitor.hom ≫ α := by
  refine comp_hom_ext fun X Y a f p ↦ ?_
  have h1 := types_comp_apply (((framedHComp F.profunctorUnitMap α).app X).app Y)
    (((whiskerLeft₂Map Q.leftUnitor.hom F G).app X).app Y)
    (chosenCoend.ι (Profunctor.id.compDiagram P X Y.unop) a (f, p))
  have h2 := types_comp_apply ((P.leftUnitor.hom.app X).app Y) ((α.app X).app Y)
    (chosenCoend.ι (Profunctor.id.compDiagram P X Y.unop) a (f, p))
  have hL₁ := framedHComp_app_app_ι F.profunctorUnitMap α X Y a f p
  have hu := Functor.profunctorUnitMap_app_app_apply F X (op a) f
  have hL₂ := leftUnitor_hom_app_app_ι Q (F.obj X) (op (G.obj Y.unop))
    (F.obj a) (F.map f) ((α.app a |>.app Y) p)
  have hR₁ := leftUnitor_hom_app_app_ι P X Y a f p
  have lhsEq :
      ((framedHComp F.profunctorUnitMap α ≫ whiskerLeft₂Map Q.leftUnitor.hom F G).app X).app Y
        (chosenCoend.ι (Profunctor.id.compDiagram P X Y.unop) a (f, p)) =
      ((Q.map (F.map f)).app (op (G.obj Y.unop))) ((α.app a |>.app Y) p) := by
    rw [NatTrans.comp_app, NatTrans.comp_app, h1, whiskerLeft₂Map_app_app, hL₁, hu]
    exact hL₂
  have rhsEq : ((P.leftUnitor.hom ≫ α).app X).app Y
      (chosenCoend.ι (Profunctor.id.compDiagram P X Y.unop) a (f, p)) =
      (α.app X |>.app Y) (((P.map f).app Y) p) := by
    rw [NatTrans.comp_app, NatTrans.comp_app, h2]
    exact congrArg _ hR₁
  rw [lhsEq, rhsEq]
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
  refine NatTrans.ext (funext fun X ↦ NatTrans.ext (funext fun Y ↦
    ConcreteCategory.hom_ext _ _ fun x ↦ ?_))
  exact types_congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (leftUnitor_naturality_framed α) X) Y) x

/-- Naturality of `Profunctor.rightUnitor` against an arbitrary framed morphism. -/
lemma rightUnitor_naturality_framed {A B C D : Type u}
    [Category* A] [Category.{u} B] [Category* C] [Category.{u} D]
    {P : Profunctor.{u} A B} {Q : Profunctor.{u} C D} {F : A ⥤ C} {G : B ⥤ D}
    (α : P ⟶ Q.whiskerLeft₂ F G) :
    framedHComp α G.profunctorUnitMap ≫ whiskerLeft₂Map Q.rightUnitor.hom F G =
      P.rightUnitor.hom ≫ α := by
  refine comp_hom_ext fun X Y b p g ↦ ?_
  have h1 := types_comp_apply (((framedHComp α G.profunctorUnitMap).app X).app Y)
    (((whiskerLeft₂Map Q.rightUnitor.hom F G).app X).app Y)
    (chosenCoend.ι (P.compDiagram Profunctor.id X Y.unop) b (p, g))
  have h2 := types_comp_apply ((P.rightUnitor.hom.app X).app Y) ((α.app X).app Y)
    (chosenCoend.ι (P.compDiagram Profunctor.id X Y.unop) b (p, g))
  have hL₁ := framedHComp_app_app_ι α G.profunctorUnitMap X Y b p g
  have hu := Functor.profunctorUnitMap_app_app_apply G b Y g
  have hL₂ := rightUnitor_hom_app_app_ι Q (F.obj X) (op (G.obj Y.unop))
    (G.obj b) ((α.app X |>.app (op b)) p) (G.map g)
  have hR₁ := rightUnitor_hom_app_app_ι P X Y b p g
  have lhsEq :
      ((framedHComp α G.profunctorUnitMap ≫ whiskerLeft₂Map Q.rightUnitor.hom F G).app X).app Y
        (chosenCoend.ι (P.compDiagram Profunctor.id X Y.unop) b (p, g)) =
      ((Q.obj (F.obj X)).map (G.map g).op) ((α.app X |>.app (op b)) p) := by
    rw [NatTrans.comp_app, NatTrans.comp_app, h1, whiskerLeft₂Map_app_app, hL₁, hu]
    exact hL₂
  have rhsEq : ((P.rightUnitor.hom ≫ α).app X).app Y
      (chosenCoend.ι (P.compDiagram Profunctor.id X Y.unop) b (p, g)) =
      (α.app X |>.app Y) ((P.obj X |>.map g.op) p) := by
    rw [NatTrans.comp_app, NatTrans.comp_app, h2]
    exact congrArg _ hR₁
  rw [lhsEq, rhsEq]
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
  refine NatTrans.ext (funext fun X ↦ NatTrans.ext (funext fun Y ↦
    ConcreteCategory.hom_ext _ _ fun x ↦ ?_))
  exact types_congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (rightUnitor_naturality_framed α) X) Y) x

/-- Naturality of `Profunctor.associator` against arbitrary framed morphisms. -/
lemma associator_naturality_framed {A B C D A' B' C' D' : Type u}
    [Category* A] [Category* B] [Category* C] [Category* D]
    [Category* A'] [Category* B'] [Category* C'] [Category* D']
    {P : Profunctor.{max u w} A B} {P' : Profunctor.{max u w} B C} {P'' : Profunctor.{max u w} C D}
    {Q : Profunctor.{max u w} A' B'} {Q' : Profunctor.{max u w} B' C'}
    {Q'' : Profunctor.{max u w} C' D'}
    {F : A ⥤ A'} {G : B ⥤ B'} {H : C ⥤ C'} {K : D ⥤ D'}
    (α : P ⟶ Q.whiskerLeft₂ F G) (β : P' ⟶ Q'.whiskerLeft₂ G H)
    (γ : P'' ⟶ Q''.whiskerLeft₂ H K) :
    framedHComp (framedHComp α β) γ ≫ whiskerLeft₂Map (Q.associator Q' Q'').hom F K =
      (P.associator P' P'').hom ≫ framedHComp α (framedHComp β γ) := by
  refine comp_comp_hom_ext fun X Y b c p q r ↦ ?_
  have h1 := types_comp_apply (((framedHComp (framedHComp α β) γ).app X).app Y)
    (((whiskerLeft₂Map (Q.associator Q' Q'').hom F K).app X).app Y)
    (chosenCoend.ι ((P.comp P').compDiagram P'' X Y.unop) c
      (chosenCoend.ι (P.compDiagram P' X c) b (p, q), r))
  have h2 := types_comp_apply (((P.associator P' P'').hom.app X).app Y)
    (((framedHComp α (framedHComp β γ)).app X).app Y)
    (chosenCoend.ι ((P.comp P').compDiagram P'' X Y.unop) c
      (chosenCoend.ι (P.compDiagram P' X c) b (p, q), r))
  have hL₁ := framedHComp_app_app_ι (framedHComp α β) γ X Y c
    (chosenCoend.ι (P.compDiagram P' X c) b (p, q)) r
  have hL₂ := framedHComp_app_app_ι α β X (op c) b p q
  have hL₃ := associator_hom_app_app_ι Q Q' Q'' (F.obj X) (op (K.obj Y.unop))
    (G.obj b) (H.obj c) ((α.app X |>.app (op b)) p) ((β.app b |>.app (op c)) q)
    ((γ.app c |>.app Y) r)
  have hR₁ := associator_hom_app_app_ι P P' P'' X Y b c p q r
  have hR₂ := framedHComp_app_app_ι α (framedHComp β γ) X Y b p
    (chosenCoend.ι (P'.compDiagram P'' b Y.unop) c (q, r))
  have hR₃ := framedHComp_app_app_ι β γ b Y c q r
  have lhsEq : ((framedHComp (framedHComp α β) γ ≫
      whiskerLeft₂Map (Q.associator Q' Q'').hom F K).app X).app Y
      (chosenCoend.ι ((P.comp P').compDiagram P'' X Y.unop) c
        (chosenCoend.ι (P.compDiagram P' X c) b (p, q), r)) =
      chosenCoend.ι (Q.compDiagram (Q'.comp Q'') (F.obj X) (K.obj Y.unop)) (G.obj b)
        ((α.app X |>.app (op b)) p,
          chosenCoend.ι (Q'.compDiagram Q'' (G.obj b) (K.obj Y.unop)) (H.obj c)
            ((β.app b |>.app (op c)) q, (γ.app c |>.app Y) r)) := by
    rw [NatTrans.comp_app, NatTrans.comp_app, h1, whiskerLeft₂Map_app_app, hL₁, hL₂]
    exact hL₃
  have rhsEq : (((P.associator P' P'').hom ≫ framedHComp α (framedHComp β γ)).app X).app Y
      (chosenCoend.ι ((P.comp P').compDiagram P'' X Y.unop) c
        (chosenCoend.ι (P.compDiagram P' X c) b (p, q), r)) =
      chosenCoend.ι (Q.compDiagram (Q'.comp Q'') (F.obj X) (K.obj Y.unop)) (G.obj b)
        ((α.app X |>.app (op b)) p,
          chosenCoend.ι (Q'.compDiagram Q'' (G.obj b) (K.obj Y.unop)) (H.obj c)
            ((β.app b |>.app (op c)) q, (γ.app c |>.app Y) r)) := by
    rw [NatTrans.comp_app, NatTrans.comp_app, h2, hR₁, hR₂, hR₃]
  exact lhsEq.trans rhsEq.symm

/-- Naturality of `Profunctor.associator` phrased via `framedVComp`. -/
lemma framedVComp_associator_naturality {A B C D A' B' C' D' : Type u}
    [Category* A] [Category* B] [Category* C] [Category* D]
    [Category* A'] [Category* B'] [Category* C'] [Category* D']
    {P : Profunctor.{max u w} A B} {P' : Profunctor.{max u w} B C} {P'' : Profunctor.{max u w} C D}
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
  refine NatTrans.ext (funext fun X ↦ NatTrans.ext (funext fun Y ↦
    ConcreteCategory.hom_ext _ _ fun x ↦ ?_))
  exact types_congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (associator_naturality_framed α β γ) X) Y) x

end Horizontal

end CategoryTheory.Profunctor

namespace TauCeti.CategoryTheory.Profunctor

open _root_.CategoryTheory _root_.CategoryTheory.Profunctor Opposite

section YonedaAndCenter

/-- Framed cells between identity profunctors from `C` to `D` with frames `(F, G)` are in
bijection with natural transformations `G ⟶ F`. -/
def idHomWhiskerLeft₂Equiv {C : Type*} [Category.{v} C] {D : Type*} [Category.{v} D]
    (F G : C ⥤ D) :
    (_root_.CategoryTheory.Profunctor.id (C := C) ⟶
      (_root_.CategoryTheory.Profunctor.id (C := D)).whiskerLeft₂ F G) ≃ (G ⟶ F) where
  toFun α :=
    { app X := (α.app X).app (op X) (𝟙 X)
      naturality X Y f := by
        have h₁ := types_congr_hom ((α.app Y).naturality f.op) (𝟙 Y)
        have h₂ := types_congr_hom (NatTrans.congr_app (α.naturality f) (op X)) (𝟙 X)
        have hs₁ := congrArg ((α.app Y).app (op X)) (Category.comp_id f)
        have hs₂ := congrArg ((α.app Y).app (op X)) (Category.id_comp f)
        exact h₁.symm.trans (hs₁.trans (hs₂.symm.trans h₂)) }
  invFun τ :=
    { app X :=
        { app Y := TypeCat.ofHom fun f ↦ G.map f ≫ τ.app X
          naturality Y Y' g := by
            ext f
            dsimp only [_root_.CategoryTheory.Profunctor.id, whiskerLeft₂]
            exact G.map_comp_assoc g.unop f (τ.app X) }
      naturality X X' f := by
        ext Y g
        -- `Profunctor.id` acts by pre-composition with `f` and `whiskerLeft₂` by post-composition.
        change Y.unop ⟶ X at g
        change G.map (g ≫ f) ≫ τ.app X' = (G.map g ≫ τ.app X) ≫ F.map f
        rw [G.map_comp, Category.assoc, τ.naturality, Category.assoc] }
  left_inv α := by
    ext X Y f
    rcases Y with ⟨Y⟩
    have h := types_congr_hom ((α.app X).naturality f.op) (𝟙 X)
    exact h.symm.trans (congrArg ((α.app X).app (op Y)) (Category.comp_id f))
  right_inv τ := by
    ext X
    change G.map (𝟙 X) ≫ τ.app X = τ.app X
    simp

@[simp]
lemma idHomWhiskerLeft₂Equiv_apply_app {C : Type*} [Category.{v} C] {D : Type*} [Category.{v} D]
    (F G : C ⥤ D)
    (α : _root_.CategoryTheory.Profunctor.id (C := C) ⟶
      (_root_.CategoryTheory.Profunctor.id (C := D)).whiskerLeft₂ F G)
    (X : C) :
    (idHomWhiskerLeft₂Equiv F G α).app X = (α.app X).app (op X) (𝟙 X) := by
  dsimp only [idHomWhiskerLeft₂Equiv]
  rfl

@[simp]
lemma idHomWhiskerLeft₂Equiv_symm_apply_app_app_apply {C : Type*} [Category.{v} C]
    {D : Type*} [Category.{v} D] (F G : C ⥤ D) (τ : G ⟶ F)
    (X : C) (Y : Cᵒᵖ) (f : Y.unop ⟶ X) :
    ((idHomWhiskerLeft₂Equiv F G).symm τ |>.app X).app Y f = G.map f ≫ τ.app X := by
  dsimp only [idHomWhiskerLeft₂Equiv]
  rfl

@[simp]
lemma idHomWhiskerLeft₂Equiv_profunctorUnitMap {C : Type*} [Category.{v} C]
    {D : Type*} [Category.{v} D] (F : C ⥤ D) :
    idHomWhiskerLeft₂Equiv F F F.profunctorUnitMap = 𝟙 F := by
  ext X
  simp

lemma idHomWhiskerLeft₂Equiv_framedVComp {C : Type*} [Category.{v} C]
    {D : Type*} [Category.{v} D] {E : Type*} [Category.{v} E]
    {F₁ G₁ : C ⥤ D} {F₂ G₂ : D ⥤ E}
    (α : _root_.CategoryTheory.Profunctor.id (C := C) ⟶
      (_root_.CategoryTheory.Profunctor.id (C := D)).whiskerLeft₂ F₁ G₁)
    (β : _root_.CategoryTheory.Profunctor.id (C := D) ⟶
      (_root_.CategoryTheory.Profunctor.id (C := E)).whiskerLeft₂ F₂ G₂) :
    idHomWhiskerLeft₂Equiv (F₁ ⋙ F₂) (G₁ ⋙ G₂) (framedVComp α β rfl rfl) =
      idHomWhiskerLeft₂Equiv F₁ G₁ α ◫ idHomWhiskerLeft₂Equiv F₂ G₂ β := by
  ext X
  have h := types_congr_hom ((β.app (F₁.obj X)).naturality
    ((α.app X).app (op X) (𝟙 X)).op) (𝟙 (F₁.obj X))
  have hM : (β.app (F₁.obj X)).app (op (G₁.obj X)) ((α.app X).app (op X) (𝟙 X)) =
      (β.app (F₁.obj X)).app (op (G₁.obj X))
        (((_root_.CategoryTheory.Profunctor.id (C := D)).obj (F₁.obj X)).map
          ((α.app X).app (op X) (𝟙 X)).op (𝟙 (F₁.obj X))) :=
    congrArg ((β.app (F₁.obj X)).app (op (G₁.obj X))) (Category.comp_id _).symm
  have hnat := (idHomWhiskerLeft₂Equiv F₂ G₂ β).naturality ((α.app X).app (op X) (𝟙 X))
  have hL : ((framedVComp α β rfl rfl).app X).app (op X) (𝟙 X) =
      (β.app (F₁.obj X)).app (op (G₁.obj X)) ((α.app X).app (op X) (𝟙 X)) :=
    framedVComp_app_app_apply α β rfl rfl X (op X) (𝟙 X)
  have htot : (β.app (F₁.obj X)).app (op (G₁.obj X)) ((α.app X).app (op X) (𝟙 X)) =
      (idHomWhiskerLeft₂Equiv F₂ G₂ β).app (G₁.obj X) ≫
        F₂.map ((α.app X).app (op X) (𝟙 X)) :=
    hM.trans (h.trans hnat)
  change ((framedVComp α β rfl rfl).app X).app (op X) (𝟙 X) =
    (idHomWhiskerLeft₂Equiv F₁ G₁ α ◫ idHomWhiskerLeft₂Equiv F₂ G₂ β).app X
  rw [hL, htot, NatTrans.hcomp_app]
  rfl

/-- The monoid of endomorphisms of `Profunctor.id (C := C)` is isomorphic to the center
`CatCenter C` of `C`. -/
def idEndMulEquiv (C : Type u) [Category.{v} C] :
    End (_root_.CategoryTheory.Profunctor.id (C := C)) ≃* CatCenter C :=
  let eIso : (_root_.CategoryTheory.Profunctor.id (C := C) ⟶
        _root_.CategoryTheory.Profunctor.id (C := C)) ≃
      (_root_.CategoryTheory.Profunctor.id (C := C) ⟶
        (_root_.CategoryTheory.Profunctor.id (C := C)).whiskerLeft₂ (𝟭 C) (𝟭 C)) :=
    { toFun := (· ≫ (_root_.CategoryTheory.Profunctor.id (C := C)).whiskerLeft₂IdIso.inv)
      invFun := (· ≫ (_root_.CategoryTheory.Profunctor.id (C := C)).whiskerLeft₂IdIso.hom)
      left_inv := fun η ↦ by simp
      right_inv := fun η ↦ by simp }
  let e : End (_root_.CategoryTheory.Profunctor.id (C := C)) ≃ CatCenter C :=
    (Equiv.mk End.asHom End.of (fun _ ↦ rfl) (fun _ ↦ rfl) :
        End (_root_.CategoryTheory.Profunctor.id (C := C)) ≃
          (_root_.CategoryTheory.Profunctor.id (C := C) ⟶
            _root_.CategoryTheory.Profunctor.id (C := C))).trans
      (eIso.trans ((idHomWhiskerLeft₂Equiv (𝟭 C) (𝟭 C)).trans
        (Equiv.mk End.of End.asHom (fun _ ↦ rfl) (fun _ ↦ rfl))))
  { toEquiv := e
    map_mul' α β := by
      have hcomp :
          (α * β).asHom ≫ (_root_.CategoryTheory.Profunctor.id (C := C)).whiskerLeft₂IdIso.inv =
            framedVComp
              (β.asHom ≫ (_root_.CategoryTheory.Profunctor.id (C := C)).whiskerLeft₂IdIso.inv)
              (α.asHom ≫ (_root_.CategoryTheory.Profunctor.id (C := C)).whiskerLeft₂IdIso.inv)
              rfl rfl := by
        rw [End.mul_asHom]
        rfl
      ext X
      dsimp only [e, eIso, Equiv.trans, Equiv.coe_fn_mk, Function.comp_apply]
      rw [hcomp]
      have hmul := NatTrans.congr_app (idHomWhiskerLeft₂Equiv_framedVComp
        (β.asHom ≫ (_root_.CategoryTheory.Profunctor.id (C := C)).whiskerLeft₂IdIso.inv)
        (α.asHom ≫ (_root_.CategoryTheory.Profunctor.id (C := C)).whiskerLeft₂IdIso.inv)) X
      rw [NatTrans.hcomp_app] at hmul
      dsimp only [Functor.id_obj, Functor.id_map] at hmul
      have hmul' : (idHomWhiskerLeft₂Equiv (𝟭 C) (𝟭 C)
          (framedVComp
            (β.asHom ≫ (_root_.CategoryTheory.Profunctor.id (C := C)).whiskerLeft₂IdIso.inv)
            (α.asHom ≫ (_root_.CategoryTheory.Profunctor.id (C := C)).whiskerLeft₂IdIso.inv)
            rfl rfl)).app X =
          (idHomWhiskerLeft₂Equiv (𝟭 C) (𝟭 C) (α.asHom ≫
            (_root_.CategoryTheory.Profunctor.id (C := C)).whiskerLeft₂IdIso.inv)).app X ≫
          (idHomWhiskerLeft₂Equiv (𝟭 C) (𝟭 C) (β.asHom ≫
            (_root_.CategoryTheory.Profunctor.id (C := C)).whiskerLeft₂IdIso.inv)).app X :=
        hmul
      have hnat := ((idHomWhiskerLeft₂Equiv (𝟭 C) (𝟭 C)
        (β.asHom ≫ (_root_.CategoryTheory.Profunctor.id (C := C)).whiskerLeft₂IdIso.inv)).naturality
        ((idHomWhiskerLeft₂Equiv (𝟭 C) (𝟭 C)
          (α.asHom ≫ (_root_.CategoryTheory.Profunctor.id (C := C)).whiskerLeft₂IdIso.inv)).app X))
      dsimp only [Functor.id_obj, Functor.id_map] at hnat
      dsimp only [CatCenter.app]
      rw [End.mul_asHom, NatTrans.comp_app]
      exact hmul'.trans hnat }

@[simp]
lemma idEndMulEquiv_apply_app {C : Type u} [Category.{v} C]
    (α : End (_root_.CategoryTheory.Profunctor.id (C := C))) (X : C) :
    (idEndMulEquiv C α).app X = (α.asHom.app X).app (op X) (𝟙 X) := by
  dsimp only [idEndMulEquiv, CatCenter.app, idHomWhiskerLeft₂Equiv]
  rfl

@[simp]
lemma idEndMulEquiv_symm_apply_asHom_app_app_apply {C : Type u} [Category.{v} C]
    (z : CatCenter C) (X : C) (Y : Cᵒᵖ) (f : Y.unop ⟶ X) :
    (((idEndMulEquiv C).symm z).asHom.app X).app Y f = f ≫ z.app X := by
  dsimp only [idEndMulEquiv, idHomWhiskerLeft₂Equiv]
  rfl

/-- For a monoid `M`, the endomorphisms of `Profunctor.id` on `SingleObj M` are isomorphic as a
monoid to the center `Submonoid.center M`. -/
def singleObjIdEndMulEquiv (M : Type u) [Monoid M] :
    End (_root_.CategoryTheory.Profunctor.id (C := SingleObj M)) ≃* Submonoid.center M :=
  (idEndMulEquiv (SingleObj M)).trans
    { toFun := fun z ↦ ⟨z.app (SingleObj.star M), Submonoid.mem_center_iff.mpr fun g ↦ by
        have h : (g : SingleObj.star M ⟶ SingleObj.star M) ≫ z.app (SingleObj.star M) =
            z.app (SingleObj.star M) ≫ g := z.naturality g
        simpa [SingleObj.comp_as_mul] using h.symm⟩
      invFun := fun z ↦ End.of (SingleObj.natTrans z.val fun g ↦ by
        have h : g * z.val = z.val * g := Submonoid.mem_center_iff.mp z.property g
        simpa [SingleObj.comp_as_mul] using h.symm)
      left_inv := fun z ↦ by
        ext ⟨⟩
        rfl
      right_inv := fun z ↦ by
        ext
        rfl
      map_mul' := fun x y ↦ by
        ext
        rfl }

@[simp]
lemma singleObjIdEndMulEquiv_apply_coe {M : Type u} [Monoid M]
    (α : End (_root_.CategoryTheory.Profunctor.id (C := SingleObj M))) :
    (singleObjIdEndMulEquiv M α : M) = (α.asHom.app (SingleObj.star M)).app (op (SingleObj.star M))
      (𝟙 (SingleObj.star M)) := by
  dsimp only [singleObjIdEndMulEquiv]
  exact idEndMulEquiv_apply_app α (SingleObj.star M)

@[simp]
lemma singleObjIdEndMulEquiv_symm_apply_asHom_app_app_apply {M : Type u} [Monoid M]
    (z : Submonoid.center M) (X : SingleObj M) (Y : (SingleObj M)ᵒᵖ) (f : Y.unop ⟶ X) :
    (((singleObjIdEndMulEquiv M).symm z).asHom.app X).app Y f = (z : M) * f := by
  dsimp only [singleObjIdEndMulEquiv]
  exact idEndMulEquiv_symm_apply_asHom_app_app_apply _ X Y f

/-- Whenever the center of a monoid `M` is nontrivial, the globular endomorphisms of
`Profunctor.id (C := SingleObj M)` do not form a subsingleton. -/
theorem not_subsingleton_id_hom_of_nontrivial_center (M : Type u) [Monoid M]
    [Nontrivial (Submonoid.center M)] :
    ¬ Subsingleton (_root_.CategoryTheory.Profunctor.id (C := SingleObj M) ⟶
      _root_.CategoryTheory.Profunctor.id) := by
  intro h
  have : Subsingleton (End (_root_.CategoryTheory.Profunctor.id (C := SingleObj M))) :=
    ⟨fun α β ↦ End.ext (Subsingleton.elim α.asHom β.asHom)⟩
  have hsub : Subsingleton (Submonoid.center M) :=
    (singleObjIdEndMulEquiv M).symm.injective.subsingleton
  exact not_subsingleton (Submonoid.center M) hsub

/-- The globular endomorphisms of `Profunctor.id` on `SingleObj (Multiplicative ℕ)` do not form a
subsingleton. -/
theorem not_subsingleton_id_hom_singleObj_multiplicative_nat :
    ¬ Subsingleton (_root_.CategoryTheory.Profunctor.id (C := SingleObj (Multiplicative ℕ)) ⟶
      _root_.CategoryTheory.Profunctor.id) := by
  have : Nontrivial (Submonoid.center (Multiplicative ℕ)) := by
    refine ⟨⟨⟨Multiplicative.ofAdd 0, Submonoid.one_mem _⟩,
      ⟨Multiplicative.ofAdd 1, Submonoid.mem_center_iff.mpr fun g ↦ mul_comm g _⟩, ?_⟩⟩
    intro h
    have h' : (0 : ℕ) = 1 := congrArg (fun x : Submonoid.center (Multiplicative ℕ) ↦
      Multiplicative.toAdd (x : Multiplicative ℕ)) h
    omega
  exact not_subsingleton_id_hom_of_nontrivial_center (Multiplicative ℕ)

end YonedaAndCenter

end TauCeti.CategoryTheory.Profunctor
