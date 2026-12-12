/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Profunctor.Basic

/-!
# Restriction and vertical framed morphisms of profunctors

A framed cell with frames `(F, G)` is a natural transformation `P ⟶ Q.whiskerLeft₂ F G`.
This file supplies restriction functoriality, vertical identity and composition and their laws,
and the functor unit cell `CategoryTheory.Functor.profunctorUnitMap`. The framed Yoneda
equivalence `CategoryTheory.Functor.idHomWhiskerLeft₂Equiv` identifies cells between identity
profunctors with natural transformations `G ⟶ F`.

Horizontal composition and its coherence laws are in `Profunctor.Framed`.
-/

public section

universe w v u u₁ u₂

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

/-- Evaluate a composite of transformations of profunctors at an element. -/
lemma _root_.CategoryTheory.NatTrans.comp_app_app_apply {P Q R : Profunctor.{w} A B}
    (α : P ⟶ Q) (β : Q ⟶ R) (X : A) (Y : Bᵒᵖ) (p : (P.obj X).obj Y) :
    ((α ≫ β).app X).app Y p = (β.app X).app Y ((α.app X).app Y p) := rfl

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

/-- Restricting a profunctor along identity functors gives back the same profunctor. -/
@[simp]
theorem whiskerLeft₂_id {C D : Type*} [Category* C] [Category* D] (P : Profunctor.{w} C D) :
    P.whiskerLeft₂ (𝟭 C) (𝟭 D) = P := by
  refine Functor.ext (fun X => Functor.ext (fun Y => rfl) fun Y Y' g => ?_)
    fun X X' f => ?_
  · simp only [whiskerLeft₂]
    rfl
  · ext Y
    simp only [whiskerLeft₂]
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

/-- Vertical composition of framed morphisms of profunctors. The result frames are implicit and
selected by explicit equality witnesses. Transport remains in the general operation; canonical
globular identities can be stated without casts when the frame equalities are reflexive. -/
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

/-- Changing the chosen output frames factors vertical composition through their transport. -/
lemma framedVComp_trans_eq_comp_eqToHom {P : Profunctor.{w} A B} {Q : Profunctor.{w} C D}
    {R : Profunctor.{w} E F'}
    {F₁ : A ⥤ C} {G₁ : B ⥤ D} {F₂ : C ⥤ E} {G₂ : D ⥤ F'} {F₃ : A ⥤ E} {G₃ : B ⥤ F'}
    {F₃' : A ⥤ E} {G₃' : B ⥤ F'}
    (α : P ⟶ Q.whiskerLeft₂ F₁ G₁) (β : Q ⟶ R.whiskerLeft₂ F₂ G₂)
    (hF : F₁ ⋙ F₂ = F₃) (hG : G₁ ⋙ G₂ = G₃) (hF' : F₃ = F₃') (hG' : G₃ = G₃') :
    framedVComp α β (hF.trans hF') (hG.trans hG') =
      framedVComp α β hF hG ≫ eqToHom (by rw [hF', hG']) := by
  subst hF' hG'
  simp [framedVComp]

/-- Postcomposing a framed cell with a globular cell is ordinary composition after restriction. -/
@[simp]
lemma framedVComp_globular_right {P : Profunctor.{w} A B} {Q R : Profunctor.{w} C D}
    {F : A ⥤ C} {G : B ⥤ D} (α : P ⟶ Q.whiskerLeft₂ F G) (β : Q ⟶ R) :
    framedVComp α (β ≫ R.whiskerLeft₂IdIso.inv) (Functor.comp_id F) (Functor.comp_id G) =
      α ≫ whiskerLeft₂Map β F G := by
  ext X Y p
  -- Identity frames and their transports reduce to identity functions on each component.
  rfl

/-- Precomposing a framed cell with a globular cell is ordinary composition. -/
@[simp]
lemma framedVComp_globular_left {P Q : Profunctor.{w} A B} {R : Profunctor.{w} C D}
    {F : A ⥤ C} {G : B ⥤ D} (α : P ⟶ Q) (β : Q ⟶ R.whiskerLeft₂ F G) :
    framedVComp (α ≫ Q.whiskerLeft₂IdIso.inv) β (Functor.id_comp F) (Functor.id_comp G) =
      α ≫ β := by
  ext X Y p
  -- The identity-frame isomorphism and the transports act identically on components.
  rfl

/-- An identity-framed cell becomes the identity after transport through isomorphisms
when its composite with the output isomorphism is the input isomorphism. -/
lemma framedVComp_iso_sandwich {P Q R : Profunctor.{w} A B}
    (e : Q ≅ P) (f : R ≅ P) (α : Q ⟶ R.whiskerLeft₂ (𝟭 A) (𝟭 B))
    (h : α ≫ whiskerLeft₂Map f.hom (𝟭 A) (𝟭 B) = e.hom ≫ framedId P) :
    framedVComp
        (framedVComp (e.inv ≫ Q.whiskerLeft₂IdIso.inv) α
          (Functor.id_comp _) (Functor.id_comp _))
        (f.hom ≫ P.whiskerLeft₂IdIso.inv) (Functor.id_comp _) (Functor.id_comp _) =
      framedId P := by
  rw [framedVComp_globular_left, framedVComp_globular_right, Category.assoc, h,
    e.inv_hom_id_assoc]

/-- The vertical identity is a left unit, with the output frames chosen to be those of the cell. -/
@[simp]
lemma framedId_framedVComp {P : Profunctor.{w} A B} {Q : Profunctor.{w} C D}
    {F : A ⥤ C} {G : B ⥤ D} (α : P ⟶ Q.whiskerLeft₂ F G) :
    framedVComp (framedId P) α (Functor.id_comp F) (Functor.id_comp G) = α := by
  ext X Y p
  -- Identity composition is definitionally the original frame, so its transport is reflexive.
  rfl

/-- The vertical identity is a right unit, with the output frames chosen to be those of the cell. -/
@[simp]
lemma framedVComp_framedId {P : Profunctor.{w} A B} {Q : Profunctor.{w} C D}
    {F : A ⥤ C} {G : B ⥤ D} (α : P ⟶ Q.whiskerLeft₂ F G) :
    framedVComp α (framedId Q) (Functor.comp_id F) (Functor.comp_id G) = α := by
  ext X Y p
  -- Identity composition is definitionally the original frame, so its transport is reflexive.
  rfl

/-- Vertical composition is associative when both sides use the same output frames. -/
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
  -- After substituting the frame equalities, both composites evaluate to the same nested function.
  rfl

end Vertical

end CategoryTheory.Profunctor

namespace CategoryTheory.Functor

open Profunctor

/-- The covariant profunctor of the identity functor is the identity profunctor. -/
@[simp]
theorem toProfunctor_id (C : Type*) [Category.{v} C] :
    (𝟭 C).toProfunctor = Profunctor.id :=
  whiskerLeft₂_id (Profunctor.id (C := C))

/-- The contravariant profunctor of the identity functor is the identity profunctor. -/
@[simp]
theorem toProfunctorRev_id (C : Type*) [Category.{v} C] :
    (𝟭 C).toProfunctorRev = Profunctor.id :=
  whiskerLeft₂_id (Profunctor.id (C := C))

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

/-- The unit cell of the identity functor is the vertical identity cell. -/
@[simp]
lemma profunctorUnitMap_id (C : Type*) [Category.{v} C] :
    (𝟭 C).profunctorUnitMap = Profunctor.framedId (Profunctor.id (C := C)) := by
  ext X Y f
  dsimp only [profunctorUnitMap, Profunctor.framedId, Profunctor.whiskerLeft₂IdIso]

/-- Vertical composition of functor unit cells is the unit cell of the chosen composite functor. -/
@[simp]
lemma framedVComp_profunctorUnitMap {C : Type*} [Category.{v} C] {D : Type*} [Category.{v} D]
    {E : Type*} [Category.{v} E] (F : C ⥤ D) (G : D ⥤ E) (FG : C ⥤ E) (h : F ⋙ G = FG) :
    Profunctor.framedVComp F.profunctorUnitMap G.profunctorUnitMap h h =
      FG.profunctorUnitMap := by
  subst h
  ext X Y f
  exact Profunctor.framedVComp_app_app_apply F.profunctorUnitMap G.profunctorUnitMap rfl rfl X Y f

/-- The underlying natural transformation `F.profunctorUnitMap` to the restricted identity
profunctor is an isomorphism if and only if `F.map` is
bijective on every hom set. -/
theorem isIso_profunctorUnitMap_iff_map_bijective {C : Type u₁} [Category.{v} C]
    {D : Type u₂} [Category.{v} D] (F : C ⥤ D) :
    IsIso F.profunctorUnitMap ↔ ∀ X Y : C, Function.Bijective (F.map : (X ⟶ Y) → _) := by
  have heq : ∀ X Y : C, (⇑(ConcreteCategory.hom ((F.profunctorUnitMap.app X).app (op Y)))) =
      (F.map : (Y ⟶ X) → _) := fun X Y ↦ funext fun f ↦ F.profunctorUnitMap_app_app_apply X (op Y) f
  constructor
  · intro h Y X
    have hx := (NatTrans.isIso_iff_isIso_app F.profunctorUnitMap).mp h X
    have hy := (NatTrans.isIso_iff_isIso_app (F.profunctorUnitMap.app X)).mp hx (op Y)
    rw [← heq X Y]
    exact (isIso_iff_bijective ((F.profunctorUnitMap.app X).app (op Y))).mp hy
  · intro hbij
    rw [NatTrans.isIso_iff_isIso_app]
    intro X
    rw [NatTrans.isIso_iff_isIso_app]
    intro ⟨Y⟩
    rw [isIso_iff_bijective, heq X Y]
    exact hbij Y X

/-- The underlying natural transformation `F.profunctorUnitMap` to the restricted identity
profunctor is an isomorphism if and only if `F` admits a
`Functor.FullyFaithful` witness. -/
theorem isIso_profunctorUnitMap_iff_nonempty_fullyFaithful {C : Type u₁} [Category.{v} C]
    {D : Type u₂} [Category.{v} D] (F : C ⥤ D) :
    IsIso F.profunctorUnitMap ↔ Nonempty F.FullyFaithful :=
  (isIso_profunctorUnitMap_iff_map_bijective F).trans
    (Functor.FullyFaithful.nonempty_iff_map_bijective F).symm

/-- The underlying natural transformation `F.profunctorUnitMap` to the restricted identity
profunctor is an isomorphism if and only if `F` is full and
faithful. -/
theorem isIso_profunctorUnitMap_iff {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]
    (F : C ⥤ D) :
    IsIso F.profunctorUnitMap ↔ F.Full ∧ F.Faithful :=
  (isIso_profunctorUnitMap_iff_nonempty_fullyFaithful F).trans
    ⟨fun ⟨h⟩ ↦ ⟨h.full, h.faithful⟩,
      fun ⟨hfull, hfaith⟩ ↦ ⟨@Functor.FullyFaithful.ofFullyFaithful _ _ _ _ F hfull hfaith⟩⟩

end CategoryTheory.Functor

namespace CategoryTheory.Functor

open _root_.CategoryTheory _root_.CategoryTheory.Profunctor Opposite

/-- Framed cells between identity profunctors from `C` to `D` with frames `(F, G)` are in
bijection with natural transformations `G ⟶ F`. -/
def idHomWhiskerLeft₂Equiv {C : Type*} [Category.{v} C] {D : Type*} [Category.{v} D]
    (F G : C ⥤ D) :
    (_root_.CategoryTheory.Profunctor.id (C := C) ⟶
      (_root_.CategoryTheory.Profunctor.id (C := D)).whiskerLeft₂ F G) ≃ (G ⟶ F) where
  toFun α :=
    { app X := yonedaEquiv (α.app X)
      naturality X Y f := by
        have h := congrArg yonedaEquiv (α.naturality f)
        dsimp only [Profunctor.id] at h
        -- The identity and restricted-identity profunctors are Yoneda presheaves;
        -- `erw` unfolds these wrappers at default transparency to apply the Yoneda laws.
        erw [← yonedaEquiv_naturality, yonedaEquiv_comp] at h
        exact h }
  invFun τ :=
    { app X := yonedaEquiv.symm (τ.app X)
      naturality X X' f := by
        apply yonedaEquiv.injective
        dsimp only [Profunctor.id]
        -- The identity and restricted-identity profunctors are Yoneda presheaves;
        -- `erw` unfolds these wrappers at default transparency to apply the Yoneda laws.
        erw [← yonedaEquiv_naturality, Equiv.apply_symm_apply,
          yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact τ.naturality f }
  left_inv α := by
    apply NatTrans.ext
    funext X
    exact yonedaEquiv.symm_apply_apply (α.app X)
  right_inv τ := by
    ext X
    exact (yonedaEquiv (F := (Profunctor.id.whiskerLeft₂ F G).obj X)).apply_symm_apply (τ.app X)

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

/-- The framed Yoneda equivalence sends vertical composition to horizontal composition of
transformations. -/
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
  -- Evaluation crosses the identity-profunctor/Yoneda wrapper and reflexive frame casts.
  erw [idHomWhiskerLeft₂Equiv_apply_app, framedVComp_app_app_apply, cast_eq,
    NatTrans.hcomp_app]
  exact (map_yonedaEquiv (β.app (F₁.obj X)) ((α.app X).app (op X) (𝟙 X))).symm.trans
    ((idHomWhiskerLeft₂Equiv F₂ G₂ β).naturality ((α.app X).app (op X) (𝟙 X)))

end CategoryTheory.Functor
