/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Span.Adjunction
public import Mathlib.CategoryTheory.Bicategory.Functor.Oplax
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Oplax and pseudo functoriality of spans

This file defines the action of a functor `F : C ⥤ D` satisfying `Wₗ ≤ Wₗ'.inverseImage F` and
`Wᵣ ≤ Wᵣ'.inverseImage F` on spans, span morphisms, and framed span morphisms. It packages this
into:

* `CategoryTheory.Span.SpanBicat.mapOplax`: a normal oplax functor
  `SpanBicat C Wₗ Wᵣ ⥤ᵒᵖᴸ SpanBicat D Wₗ' Wᵣ'`.
* `CategoryTheory.Span.SpanBicat.isIso_mapComp_iff_isPullback` and
  `CategoryTheory.Span.SpanBicat.isIso_mapComp_iff_preservesLimit`: the oplax composability
  constraint at `(S₁, S₂)` is an isomorphism iff `F` preserves the pullback defining `S₁ ≫ S₂`.
* `CategoryTheory.Span.SpanBicat.forall_isIso_mapComp_iff_preservesLimitsOfShape` and
  `CategoryTheory.Span.SpanBicat.mapPseudofunctor`: preservation of pullbacks of right legs
  against left legs gives a pseudofunctor for arbitrary leg properties. Invertibility of all
  composition cells is equivalent to this restricted preservation; for `Wₗ = Wᵣ = ⊤` it is
  equivalent to preservation of all pullbacks.
* `CategoryTheory.Span.FramedHom.ofNatTrans`: natural transformations as framed span cells
  respecting the oplax unit and composition constraints.

## Main declarations

* `CategoryTheory.Span.map`, `CategoryTheory.Span.mapHom`, `CategoryTheory.Span.mapFunctor`:
  action of `F` on spans and hom-categories.
* `CategoryTheory.Span.FramedHom.map`: action of `F` on framed span morphisms.
* `CategoryTheory.Span.SpanBicat.mapOplax`: the induced normal oplax functor.
* `CategoryTheory.Span.SpanBicat.isIso_mapComp_iff_preservesLimit`,
  `CategoryTheory.Span.SpanBicat.forall_isIso_mapComp_iff_preservesLimitsOfShape`,
  `CategoryTheory.Span.SpanBicat.mapPseudofunctor`: pullback-preservation characterization and
  pseudofunctor construction.
* `CategoryTheory.Span.FramedHom.ofNatTrans`: framed span cells induced by natural transformations.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories 20 (2008), no. 18, 650–738, [arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2).
-/

public section

namespace CategoryTheory.Span

open Limits Bicategory

variable {C D : Type*} [Category* C] [Category* D]
variable {Wₗ Wᵣ : MorphismProperty C} {Wₗ' Wᵣ' : MorphismProperty D}

section FunctorAction

/-- Push a span along a functor `F : C ⥤ D` respecting the left and right leg properties. -/
@[expose, implicit_reducible, simps (attr := grind =)]
def map (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F) (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F)
    {a b : C} (S : Span Wₗ Wᵣ a b) : Span Wₗ' Wᵣ' (F.obj a) (F.obj b) where
  apex := F.obj S.apex
  l := F.map S.l
  r := F.map S.r
  wl := (Wₗ'.inverseImage_iff F S.l).mp (hₗ _ S.wl)
  wr := (Wᵣ'.inverseImage_iff F S.r).mp (hᵣ _ S.wr)

/-- Push a globular morphism of spans along a functor `F : C ⥤ D`. -/
@[expose, simps]
def mapHom (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F) (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F)
    {a b : C} {S₁ S₂ : Span Wₗ Wᵣ a b} (φ : S₁ ⟶ S₂) :
    S₁.map F hₗ hᵣ ⟶ S₂.map F hₗ hᵣ where
  hom := F.map φ.hom
  hom_l := by simp only [map_l, ← F.map_comp, φ.hom_l]
  hom_r := by simp only [map_r, ← F.map_comp, φ.hom_r]

@[simp]
lemma mapHom_id (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F) (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F)
    {a b : C} (S : Span Wₗ Wᵣ a b) :
    mapHom F hₗ hᵣ (𝟙 S) = 𝟙 (S.map F hₗ hᵣ) := by
  ext; simp

@[simp]
lemma mapHom_comp (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F) (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F)
    {a b : C} {S₁ S₂ S₃ : Span Wₗ Wᵣ a b} (φ : S₁ ⟶ S₂) (ψ : S₂ ⟶ S₃) :
    mapHom F hₗ hᵣ (φ ≫ ψ) = mapHom F hₗ hᵣ φ ≫ mapHom F hₗ hᵣ ψ := by
  ext; simp

/-- The functor on hom-categories of spans induced by `F : C ⥤ D`. -/
@[expose, simps]
def mapFunctor (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F) (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F)
    (a b : C) : Span Wₗ Wᵣ a b ⥤ Span Wₗ' Wᵣ' (F.obj a) (F.obj b) where
  obj S := S.map F hₗ hᵣ
  map φ := mapHom F hₗ hᵣ φ
  map_id S := mapHom_id F hₗ hᵣ S
  map_comp φ ψ := mapHom_comp F hₗ hᵣ φ ψ

end FunctorAction

namespace FramedHom

/-- Push a framed span morphism along a functor `F : C ⥤ D`. -/
@[expose, simps]
def map (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F) (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F)
    {a b c d : C} {S₁ : Span Wₗ Wᵣ a b} {S₂ : Span Wₗ Wᵣ c d} {f : a ⟶ c} {g : b ⟶ d}
    (φ : FramedHom S₁ S₂ f g) :
    FramedHom (S₁.map F hₗ hᵣ) (S₂.map F hₗ hᵣ) (F.map f) (F.map g) where
  hom := F.map φ.hom
  hom_l := by simp only [Span.map_l, ← F.map_comp, φ.hom_l]
  hom_r := by simp only [Span.map_r, ← F.map_comp, φ.hom_r]

/-- On identity frames, mapping a framed cell agrees with mapping its globular morphism. -/
@[simp]
lemma globularEquiv_map (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F)
    (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F) {a b : C} {S₁ S₂ : Span Wₗ Wᵣ a b}
    (φ : FramedHom S₁ S₂ (𝟙 a) (𝟙 b)) :
    globularEquiv _ _ ((φ.map F hₗ hᵣ).congr (F.map_id a) (F.map_id b)) =
      mapHom F hₗ hᵣ (globularEquiv S₁ S₂ φ) := by
  ext
  simp

@[simp]
lemma map_vcomp (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F) (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F)
    {a₁ b₁ a₂ b₂ a₃ b₃ : C}
    {S₁ : Span Wₗ Wᵣ a₁ b₁} {S₂ : Span Wₗ Wᵣ a₂ b₂} {S₃ : Span Wₗ Wᵣ a₃ b₃}
    {f₁ : a₁ ⟶ a₂} {g₁ : b₁ ⟶ b₂} {f₂ : a₂ ⟶ a₃} {g₂ : b₂ ⟶ b₃}
    {f : a₁ ⟶ a₃} {g : b₁ ⟶ b₃}
    (φ : FramedHom S₁ S₂ f₁ g₁) (ψ : FramedHom S₂ S₃ f₂ g₂)
    (hw₁ : f₁ ≫ f₂ = f) (hw₂ : g₁ ≫ g₂ = g) :
    (FramedHom.vcomp φ ψ hw₁ hw₂).map F hₗ hᵣ =
      FramedHom.vcomp (φ.map F hₗ hᵣ) (ψ.map F hₗ hᵣ)
        (by rw [← F.map_comp, hw₁]) (by rw [← F.map_comp, hw₂]) := by
  ext; simp

end FramedHom

namespace SpanBicat

section

variable [Wₗ.ContainsIdentities] [Wᵣ.ContainsIdentities] [Wₗ.HasPullbacksAgainst Wᵣ]
  [Wₗ.IsStableUnderBaseChangeAgainst Wᵣ] [Wᵣ.IsStableUnderBaseChangeAgainst Wₗ]
  [Wₗ.IsStableUnderComposition] [Wᵣ.IsStableUnderComposition]
variable [Wₗ'.ContainsIdentities] [Wᵣ'.ContainsIdentities] [Wₗ'.HasPullbacksAgainst Wᵣ']
  [Wₗ'.IsStableUnderBaseChangeAgainst Wᵣ'] [Wᵣ'.IsStableUnderBaseChangeAgainst Wₗ']
  [Wₗ'.IsStableUnderComposition] [Wᵣ'.IsStableUnderComposition]

/-- A 1-morphism `S : X ⟶ Y` in `SpanBicat` pushed along `F : C ⥤ D` as a 1-morphism in
`SpanBicat D Wₗ' Wᵣ'`. -/
abbrev mapSpan (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F) (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F)
    {X Y : SpanBicat C Wₗ Wᵣ} (S : X ⟶ Y) :
    (⟨F.obj X.of⟩ : SpanBicat D Wₗ' Wᵣ') ⟶ ⟨F.obj Y.of⟩ :=
  Span.map F hₗ hᵣ S

/-- The normality isomorphism `mapSpan F hₗ hᵣ (𝟙 X) ≅ 𝟙 ⟨F.obj X.of⟩`. -/
noncomputable def mapIdIso (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F)
    (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F) (X : SpanBicat C Wₗ Wᵣ) :
    mapSpan F hₗ hᵣ (𝟙 X) ≅ 𝟙 (⟨F.obj X.of⟩ : SpanBicat D Wₗ' Wᵣ') :=
  mkIso₂ (S := mapSpan F hₗ hᵣ (𝟙 X)) (S' := 𝟙 (⟨F.obj X.of⟩ : SpanBicat D Wₗ' Wᵣ'))
    (Iso.refl _) (by simp) (by simp)

@[simp]
lemma mapIdIso_hom_hom (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F)
    (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F) (X : SpanBicat C Wₗ Wᵣ) :
    (mapIdIso F hₗ hᵣ X).hom.hom = 𝟙 (F.obj X.of) :=
  (rfl)

@[simp]
lemma mapIdIso_inv_hom (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F)
    (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F) (X : SpanBicat C Wₗ Wᵣ) :
    (mapIdIso F hₗ hᵣ X).inv.hom = 𝟙 (F.obj X.of) :=
  (rfl)

/-- The oplax composability 2-cell `mapSpan F hₗ hᵣ (S₁ ≫ S₂) ⟶ mapSpan F hₗ hᵣ S₁ ≫
mapSpan F hₗ hᵣ S₂`. -/
noncomputable def mapComp (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F)
    (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F) {X Y Z : SpanBicat C Wₗ Wᵣ} (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z) :
    mapSpan F hₗ hᵣ (S₁ ≫ S₂) ⟶ mapSpan F hₗ hᵣ S₁ ≫ mapSpan F hₗ hᵣ S₂ :=
  compLift (F.map (πₗ S₁ S₂)) (F.map (πᵣ S₁ S₂))
    (by simp)
    (by simp only [Span.map_r, Span.map_l, ← F.map_comp, comp_comm])
    (by simp)

lemma mapComp_hom (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F)
    (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F) {X Y Z : SpanBicat C Wₗ Wᵣ} (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z) :
    (mapComp F hₗ hᵣ S₁ S₂).hom =
      compLiftApex (S₁ := mapSpan F hₗ hᵣ S₁) (S₂ := mapSpan F hₗ hᵣ S₂)
        (F.map (πₗ S₁ S₂)) (F.map (πᵣ S₁ S₂))
        (by simp only [Span.map_r, Span.map_l, ← F.map_comp, comp_comm]) :=
  (rfl)

@[reassoc (attr := simp)]
lemma mapComp_hom_πₗ (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F) (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F)
    {X Y Z : SpanBicat C Wₗ Wᵣ} (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z) :
    (mapComp F hₗ hᵣ S₁ S₂).hom ≫ πₗ (mapSpan F hₗ hᵣ S₁) (mapSpan F hₗ hᵣ S₂) =
      F.map (πₗ S₁ S₂) :=
  compLiftApex_πₗ _ _ _

@[reassoc (attr := simp)]
lemma mapComp_hom_πᵣ (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F) (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F)
    {X Y Z : SpanBicat C Wₗ Wᵣ} (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z) :
    (mapComp F hₗ hᵣ S₁ S₂).hom ≫ πᵣ (mapSpan F hₗ hᵣ S₁) (mapSpan F hₗ hᵣ S₂) =
      F.map (πᵣ S₁ S₂) :=
  compLiftApex_πᵣ _ _ _

section Composition

variable {E : Type*} [Category* E] {Wₗ'' Wᵣ'' : MorphismProperty E}
variable [Wₗ''.ContainsIdentities] [Wᵣ''.ContainsIdentities] [Wₗ''.HasPullbacksAgainst Wᵣ'']
  [Wₗ''.IsStableUnderBaseChangeAgainst Wᵣ''] [Wᵣ''.IsStableUnderBaseChangeAgainst Wₗ'']
  [Wₗ''.IsStableUnderComposition] [Wᵣ''.IsStableUnderComposition]

/-- The apex map of the composition comparison for a composite functor is the composite
of the mapped first comparison and the second comparison. -/
lemma mapComp_comp_hom (F : C ⥤ D) (G : D ⥤ E)
    (hFₗ : Wₗ ≤ Wₗ'.inverseImage F) (hFᵣ : Wᵣ ≤ Wᵣ'.inverseImage F)
    (hGₗ : Wₗ' ≤ Wₗ''.inverseImage G) (hGᵣ : Wᵣ' ≤ Wᵣ''.inverseImage G)
    {X Y Z : SpanBicat C Wₗ Wᵣ} (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z) :
    (mapComp (F ⋙ G) (fun _ _ f hf ↦ hGₗ _ (hFₗ f hf))
      (fun _ _ f hf ↦ hGᵣ _ (hFᵣ f hf)) S₁ S₂).hom =
      G.map (mapComp F hFₗ hFᵣ S₁ S₂).hom ≫
        (mapComp G hGₗ hGᵣ (mapSpan F hFₗ hFᵣ S₁) (mapSpan F hFₗ hFᵣ S₂)).hom := by
  apply comp_hom_ext_apex
    (X := ⟨G.obj (F.obj X.of)⟩) (Y := ⟨G.obj (F.obj Y.of)⟩)
    (Z := ⟨G.obj (F.obj Z.of)⟩)
  -- Default transparency is needed for the morphism-property predicates and span wrappers.
  · erw [mapComp_hom_πₗ (X := X) (Y := Y) (Z := Z) (F ⋙ G), Category.assoc,
      mapComp_hom_πₗ (X := ⟨F.obj X.of⟩) (Y := ⟨F.obj Y.of⟩) (Z := ⟨F.obj Z.of⟩)
        G hGₗ hGᵣ (mapSpan F hFₗ hFᵣ S₁) (mapSpan F hFₗ hFᵣ S₂),
      ← G.map_comp, mapComp_hom_πₗ (X := X) (Y := Y) (Z := Z) F]
    simp only [Functor.comp_map]
  · erw [mapComp_hom_πᵣ (X := X) (Y := Y) (Z := Z) (F ⋙ G), Category.assoc,
      mapComp_hom_πᵣ (X := ⟨F.obj X.of⟩) (Y := ⟨F.obj Y.of⟩) (Z := ⟨F.obj Z.of⟩)
        G hGₗ hGᵣ (mapSpan F hFₗ hFᵣ S₁) (mapSpan F hFₗ hFᵣ S₂),
      ← G.map_comp, mapComp_hom_πᵣ (X := X) (Y := Y) (Z := Z) F]
    simp only [Functor.comp_map]

end Composition

-- These coherence proofs fix the endpoints explicitly: simp cannot infer the SpanBicat wrappers
-- from the underlying spans in the hom-functor construction.
private lemma mapOplax_naturality_left (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F)
    (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F)
    {X Y Z : SpanBicat C Wₗ Wᵣ} {S₁ S₁' : X ⟶ Y} (η : S₁ ⟶ S₁') (S₂ : Y ⟶ Z) :
    mapHom F hₗ hᵣ (η ▷ S₂) ≫ mapComp F hₗ hᵣ S₁' S₂ =
      mapComp F hₗ hᵣ S₁ S₂ ≫ mapHom F hₗ hᵣ η ▷ mapSpan F hₗ hᵣ S₂ := by
  apply hom₂_ext
  apply comp_hom_ext_apex
  · simp only [hom₂_comp_hom (X := ⟨F.obj X.of⟩) (Y := ⟨F.obj Z.of⟩),
      mapHom_hom, mapComp_hom_πₗ, Category.assoc, whiskerRight_hom_πₗ,
      mapComp_hom_πₗ_assoc]
    simp only [← F.map_comp, whiskerRight_hom_πₗ]
  · simp only [hom₂_comp_hom (X := ⟨F.obj X.of⟩) (Y := ⟨F.obj Z.of⟩),
      mapHom_hom, mapComp_hom_πᵣ, Category.assoc, whiskerRight_hom_πᵣ]
    simp only [← F.map_comp, whiskerRight_hom_πᵣ]

private lemma mapOplax_naturality_right (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F)
    (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F)
    {X Y Z : SpanBicat C Wₗ Wᵣ} (S₁ : X ⟶ Y) {S₂ S₂' : Y ⟶ Z} (η : S₂ ⟶ S₂') :
    mapHom F hₗ hᵣ (S₁ ◁ η) ≫ mapComp F hₗ hᵣ S₁ S₂' =
      mapComp F hₗ hᵣ S₁ S₂ ≫ mapSpan F hₗ hᵣ S₁ ◁ mapHom F hₗ hᵣ η := by
  apply hom₂_ext
  apply comp_hom_ext_apex
  · simp only [hom₂_comp_hom (X := ⟨F.obj X.of⟩) (Y := ⟨F.obj Z.of⟩),
      mapHom_hom, mapComp_hom_πₗ, Category.assoc, whiskerLeft_hom_πₗ]
    simp only [← F.map_comp, whiskerLeft_hom_πₗ]
  · simp only [hom₂_comp_hom (X := ⟨F.obj X.of⟩) (Y := ⟨F.obj Z.of⟩),
      mapHom_hom, mapComp_hom_πᵣ, Category.assoc, whiskerLeft_hom_πᵣ,
      mapComp_hom_πᵣ_assoc]
    simp only [← F.map_comp, whiskerLeft_hom_πᵣ]

private lemma mapOplax_associator (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F)
    (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F)
    {X Y Z T : SpanBicat C Wₗ Wᵣ} (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z) (S₃ : Z ⟶ T) :
    mapHom F hₗ hᵣ (α_ S₁ S₂ S₃).hom ≫ mapComp F hₗ hᵣ S₁ (S₂ ≫ S₃) ≫
        mapSpan F hₗ hᵣ S₁ ◁ mapComp F hₗ hᵣ S₂ S₃ =
      mapComp F hₗ hᵣ (S₁ ≫ S₂) S₃ ≫ mapComp F hₗ hᵣ S₁ S₂ ▷ mapSpan F hₗ hᵣ S₃ ≫
        (α_ (mapSpan F hₗ hᵣ S₁) (mapSpan F hₗ hᵣ S₂) (mapSpan F hₗ hᵣ S₃)).hom := by
  apply hom₂_ext
  apply comp_hom_ext_apex
  · simp only [hom₂_comp_hom (X := ⟨F.obj X.of⟩) (Y := ⟨F.obj T.of⟩),
      mapHom_hom, Category.assoc, whiskerLeft_hom_πₗ,
      mapComp_hom_πₗ, mapComp_hom_πₗ_assoc, associator_hom_hom_πₗ, whiskerRight_hom_πₗ_assoc]
    simp only [← F.map_comp, associator_hom_hom_πₗ]
  · apply comp_hom_ext_apex
    · simp only [hom₂_comp_hom (X := ⟨F.obj X.of⟩) (Y := ⟨F.obj T.of⟩),
        mapHom_hom, Category.assoc, whiskerLeft_hom_πᵣ_assoc,
        mapComp_hom_πₗ, mapComp_hom_πᵣ_assoc, associator_hom_hom_πᵣ_πₗ,
        whiskerRight_hom_πₗ_assoc, mapComp_hom_πᵣ, mapComp_hom_πₗ_assoc]
      simp only [← F.map_comp, associator_hom_hom_πᵣ_πₗ]
    · simp only [hom₂_comp_hom (X := ⟨F.obj X.of⟩) (Y := ⟨F.obj T.of⟩),
        mapHom_hom, Category.assoc, whiskerLeft_hom_πᵣ_assoc,
        mapComp_hom_πᵣ, mapComp_hom_πᵣ_assoc, associator_hom_hom_πᵣ_πᵣ,
        whiskerRight_hom_πᵣ]
      simp only [← F.map_comp, associator_hom_hom_πᵣ_πᵣ]

/-- The normal oplax functor `SpanBicat C Wₗ Wᵣ ⥤ᵒᵖᴸ SpanBicat D Wₗ' Wᵣ'` induced by a functor
`F : C ⥤ D` with `Wₗ ≤ Wₗ'.inverseImage F` and `Wᵣ ≤ Wᵣ'.inverseImage F`. -/
@[expose, simps]
noncomputable def mapOplax (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F)
    (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F) :
    SpanBicat C Wₗ Wᵣ ⥤ᵒᵖᴸ SpanBicat D Wₗ' Wᵣ' where
  toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (fun X ↦ ⟨F.obj X.of⟩)
    (fun X Y ↦ Span.mapFunctor F hₗ hᵣ X.of Y.of)
  mapId X := (mapIdIso F hₗ hᵣ X).hom
  mapComp S₁ S₂ := mapComp F hₗ hᵣ S₁ S₂
  mapComp_naturality_left η S := by
    exact mapOplax_naturality_left F hₗ hᵣ η S
  mapComp_naturality_right {a b c} S {g g'} η := by
    exact mapOplax_naturality_right F hₗ hᵣ S η
  map₂_associator S₁ S₂ S₃ := by
    exact mapOplax_associator F hₗ hᵣ S₁ S₂ S₃
  map₂_leftUnitor {a b} S := by
    -- Expose the wrapper types for the unitor's projection equation.
    change mapHom F hₗ hᵣ (λ_ S).hom = mapComp F hₗ hᵣ (𝟙 a) S ≫
      (mapIdIso F hₗ hᵣ a).hom ▷ mapSpan F hₗ hᵣ S ≫ (λ_ (mapSpan F hₗ hᵣ S)).hom
    apply hom₂_ext
    simp
  map₂_rightUnitor {a b} S := by
    -- Expose the wrapper types for the unitor's projection equation.
    change mapHom F hₗ hᵣ (ρ_ S).hom = mapComp F hₗ hᵣ S (𝟙 b) ≫
      mapSpan F hₗ hᵣ S ◁ (mapIdIso F hₗ hᵣ b).hom ≫ (ρ_ (mapSpan F hₗ hᵣ S)).hom
    apply hom₂_ext
    simp

instance isIso_mapOplax_mapId (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F)
    (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F) (X : SpanBicat C Wₗ Wᵣ) :
    IsIso ((mapOplax F hₗ hᵣ).mapId X) :=
  inferInstanceAs (IsIso (mapIdIso F hₗ hᵣ X).hom)

/-- The oplax composability cell `mapComp F hₗ hᵣ S₁ S₂` is an isomorphism iff `F` maps the
defining pullback square of `S₁ ≫ S₂` to a pullback square in `D`. -/
theorem isIso_mapComp_iff_isPullback (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F)
    (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F) {X Y Z : SpanBicat C Wₗ Wᵣ} (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z) :
    IsIso (mapComp F hₗ hᵣ S₁ S₂) ↔
      IsPullback (F.map (πₗ S₁ S₂)) (F.map (πᵣ S₁ S₂)) (F.map S₁.r) (F.map S₂.l) := by
  rw [isIso_iff_isIso_hom, mapComp_hom]
  exact isIso_compLiftApex_iff_isPullback
    (S₁ := mapSpan F hₗ hᵣ S₁) (S₂ := mapSpan F hₗ hᵣ S₂)
    (F.map (πₗ S₁ S₂)) (F.map (πᵣ S₁ S₂)) _

/-- The oplax composability cell `mapComp F hₗ hᵣ S₁ S₂` is an isomorphism iff `F` preserves the
pullback limit of `cospan S₁.r S₂.l`. -/
theorem isIso_mapComp_iff_preservesLimit (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F)
    (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F) {X Y Z : SpanBicat C Wₗ Wᵣ} (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z) :
    IsIso (mapComp F hₗ hᵣ S₁ S₂) ↔ PreservesLimit (cospan S₁.r S₂.l) F := by
  rw [isIso_mapComp_iff_isPullback,
    ((isPullback_compPullbackCone S₁ S₂).preservesLimit_cospan_iff (F := F)).symm]

instance isIso_mapComp_of_preservesLimit (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F)
    (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F) {X Y Z : SpanBicat C Wₗ Wᵣ} (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z)
    [PreservesLimit (cospan S₁.r S₂.l) F] :
    IsIso ((mapOplax F hₗ hᵣ).mapComp S₁ S₂) :=
  (isIso_mapComp_iff_preservesLimit F hₗ hᵣ S₁ S₂).mpr inferInstance

/-- All composition cells are invertible exactly when `F` preserves pullbacks of a right leg
against a left leg. -/
theorem forall_isIso_mapComp_iff_preservesLimit (F : C ⥤ D)
    (hₗ : Wₗ ≤ Wₗ'.inverseImage F) (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F) :
    (∀ {X Y Z : SpanBicat C Wₗ Wᵣ} (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z),
      IsIso (mapComp F hₗ hᵣ S₁ S₂)) ↔
      ∀ ⦃x y z : C⦄ (f : x ⟶ z) (g : y ⟶ z),
        Wᵣ f → Wₗ g → PreservesLimit (cospan f g) F := by
  constructor
  · intro h x y z f g hf hg
    exact (isIso_mapComp_iff_preservesLimit F hₗ hᵣ
      (ofHom (Wₗ := Wₗ) f hf) (ofHomRev (Wᵣ := Wᵣ) g hg)).mp (h _ _)
  · intro h X Y Z S₁ S₂
    exact (isIso_mapComp_iff_preservesLimit F hₗ hᵣ S₁ S₂).mpr
      (h S₁.r S₂.l S₁.wr S₂.wl)

/-- For arbitrary spans in `C` (`Wₗ = ⊤`, `Wᵣ = ⊤`), the oplax functor `mapOplax F` has
invertible composability cells everywhere iff `F` preserves pullbacks. -/
theorem forall_isIso_mapComp_iff_preservesLimitsOfShape
    [HasPullbacks C] [HasPullbacks D] (F : C ⥤ D) :
    (∀ {X Y Z : SpanBicat C ⊤ ⊤} (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z),
        IsIso ((mapOplax (Wₗ := ⊤) (Wᵣ := ⊤) (Wₗ' := ⊤) (Wᵣ' := ⊤) F
          le_top le_top).mapComp S₁ S₂)) ↔
      PreservesLimitsOfShape WalkingCospan F := by
  constructor
  · intro h
    have hF := (forall_isIso_mapComp_iff_preservesLimit (Wₗ := ⊤) (Wᵣ := ⊤)
      (Wₗ' := ⊤) (Wᵣ' := ⊤) F le_top le_top).mp h
    refine Limits.preservesLimitsOfShape_walkingCospan_of_forall_isPullback fun X Y Z f g _ ↦ ?_
    have := hF f g trivial trivial
    exact ⟨_, _, _, IsPullback.of_hasPullback f g, (IsPullback.of_hasPullback f g).map F⟩
  · intro h X Y Z S₁ S₂
    exact isIso_mapComp_of_preservesLimit F le_top le_top S₁ S₂

/-- When `F : C ⥤ D` preserves pullbacks of right legs against left legs, `mapOplax F`
upgrades to a pseudofunctor
`SpanBicat C Wₗ Wᵣ ⥤ᵖ SpanBicat D Wₗ' Wᵣ'`. -/
@[expose, simps!]
noncomputable def mapPseudofunctor (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F)
    (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F)
    (hF : ∀ ⦃x y z : C⦄ (f : x ⟶ z) (g : y ⟶ z),
      Wᵣ f → Wₗ g → PreservesLimit (cospan f g) F) :
    SpanBicat C Wₗ Wᵣ ⥤ᵖ SpanBicat D Wₗ' Wᵣ' :=
  have {X Y Z : SpanBicat C Wₗ Wᵣ} (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z) :
      IsIso ((mapOplax F hₗ hᵣ).mapComp S₁ S₂) :=
    (isIso_mapComp_iff_preservesLimit F hₗ hᵣ S₁ S₂).mpr (hF S₁.r S₂.l S₁.wr S₂.wl)
  Pseudofunctor.mkOfOplax' (mapOplax F hₗ hᵣ)

end

end SpanBicat

namespace FramedHom

section OplaxCells

variable [Wₗ.ContainsIdentities] [Wᵣ.ContainsIdentities] [Wₗ.HasPullbacksAgainst Wᵣ]
  [Wₗ.IsStableUnderBaseChangeAgainst Wᵣ] [Wᵣ.IsStableUnderBaseChangeAgainst Wₗ]
  [Wₗ.IsStableUnderComposition] [Wᵣ.IsStableUnderComposition]
variable [Wₗ'.ContainsIdentities] [Wᵣ'.ContainsIdentities] [Wₗ'.HasPullbacksAgainst Wᵣ']
  [Wₗ'.IsStableUnderBaseChangeAgainst Wᵣ'] [Wᵣ'.IsStableUnderBaseChangeAgainst Wₗ']
  [Wₗ'.IsStableUnderComposition] [Wᵣ'.IsStableUnderComposition]

/-- Framed compatibility of `FramedHom.map` with the unit cell and `mapIdIso`. -/
lemma map_unitCell (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F) (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F)
    {X Y : SpanBicat C Wₗ Wᵣ} (f : X.of ⟶ Y.of) :
    FramedHom.vcomp
        ((FramedHom.unitCell (Wₗ := Wₗ) (Wᵣ := Wᵣ) f).map F hₗ hᵣ)
        ((FramedHom.globularEquiv _ _).symm (SpanBicat.mapIdIso F hₗ hᵣ Y).hom)
        (Category.comp_id _) (Category.comp_id _) =
      FramedHom.vcomp
        ((FramedHom.globularEquiv _ _).symm (SpanBicat.mapIdIso F hₗ hᵣ X).hom)
        (FramedHom.unitCell (Wₗ := Wₗ') (Wᵣ := Wᵣ') (F.map f))
        (Category.id_comp _) (Category.id_comp _) := by
  ext; simp

/-- Framed compatibility of `FramedHom.map` with horizontal composition and `mapComp`. -/
lemma map_hcomp_vcomp_mapComp (F : C ⥤ D) (hₗ : Wₗ ≤ Wₗ'.inverseImage F)
    (hᵣ : Wᵣ ≤ Wᵣ'.inverseImage F)
    {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : SpanBicat C Wₗ Wᵣ}
    {S₁ : X₁ ⟶ Y₁} {S₁' : X₂ ⟶ Y₂} {S₂ : Y₁ ⟶ Z₁} {S₂' : Y₂ ⟶ Z₂}
    {f : X₁.of ⟶ X₂.of} {g : Y₁.of ⟶ Y₂.of} {h : Z₁.of ⟶ Z₂.of}
    (φ₁ : FramedHom S₁ S₁' f g) (φ₂ : FramedHom S₂ S₂' g h) :
    FramedHom.vcomp
        ((FramedHom.hcomp φ₁ φ₂).map F hₗ hᵣ)
        ((FramedHom.globularEquiv _ _).symm (SpanBicat.mapComp F hₗ hᵣ S₁' S₂'))
        (Category.comp_id _) (Category.comp_id _) =
      FramedHom.vcomp
        ((FramedHom.globularEquiv _ _).symm (SpanBicat.mapComp F hₗ hᵣ S₁ S₂))
        (FramedHom.hcomp (φ₁.map F hₗ hᵣ) (φ₂.map F hₗ hᵣ))
        (Category.id_comp _) (Category.id_comp _) := by
  apply FramedHom.ext
  apply SpanBicat.comp_hom_ext_apex
  · simp only [vcomp_hom, map_hom, FramedHom.globularEquiv_symm_apply_hom, Category.assoc,
      SpanBicat.mapComp_hom_πₗ, SpanBicat.mapComp_hom_πₗ_assoc, FramedHom.hcomp_hom_πₗ]
    simp only [← F.map_comp, hcomp_hom_πₗ]
  · simp only [vcomp_hom, map_hom, FramedHom.globularEquiv_symm_apply_hom, Category.assoc,
      SpanBicat.mapComp_hom_πᵣ, SpanBicat.mapComp_hom_πᵣ_assoc, FramedHom.hcomp_hom_πᵣ]
    simp only [← F.map_comp, hcomp_hom_πᵣ]

end OplaxCells

section NatTrans

/-- The framed span morphism between `S.map F` and `S.map G` induced by a natural
transformation `α : F ⟶ G`. -/
@[expose, simps]
def ofNatTrans {F G : C ⥤ D} (α : F ⟶ G)
    (hFₗ : Wₗ ≤ Wₗ'.inverseImage F) (hFᵣ : Wᵣ ≤ Wᵣ'.inverseImage F)
    (hGₗ : Wₗ ≤ Wₗ'.inverseImage G) (hGᵣ : Wᵣ ≤ Wᵣ'.inverseImage G)
    {a b : C} (S : Span Wₗ Wᵣ a b) :
    FramedHom (S.map F hFₗ hFᵣ) (S.map G hGₗ hGᵣ) (α.app a) (α.app b) where
  hom := α.app S.apex
  hom_l := by simp [α.naturality]
  hom_r := by simp [α.naturality]

/-- Naturality of `ofNatTrans` with respect to arbitrary framed span morphisms. -/
lemma ofNatTrans_naturality {F G : C ⥤ D} (α : F ⟶ G)
    (hFₗ : Wₗ ≤ Wₗ'.inverseImage F) (hFᵣ : Wᵣ ≤ Wᵣ'.inverseImage F)
    (hGₗ : Wₗ ≤ Wₗ'.inverseImage G) (hGᵣ : Wᵣ ≤ Wᵣ'.inverseImage G)
    {a b c d : C} {S₁ : Span Wₗ Wᵣ a b} {S₂ : Span Wₗ Wᵣ c d} {f : a ⟶ c} {g : b ⟶ d}
    (φ : FramedHom S₁ S₂ f g) :
    FramedHom.vcomp
        (φ.map F hFₗ hFᵣ)
        (ofNatTrans α hFₗ hFᵣ hGₗ hGᵣ S₂)
        (α.naturality f) (α.naturality g) =
      FramedHom.vcomp
        (ofNatTrans α hFₗ hFᵣ hGₗ hGᵣ S₁)
        (φ.map G hGₗ hGᵣ)
        rfl rfl := by
  ext; simp [α.naturality]

section Coherence

variable [Wₗ.ContainsIdentities] [Wᵣ.ContainsIdentities] [Wₗ.HasPullbacksAgainst Wᵣ]
  [Wₗ.IsStableUnderBaseChangeAgainst Wᵣ] [Wᵣ.IsStableUnderBaseChangeAgainst Wₗ]
  [Wₗ.IsStableUnderComposition] [Wᵣ.IsStableUnderComposition]
variable [Wₗ'.ContainsIdentities] [Wᵣ'.ContainsIdentities] [Wₗ'.HasPullbacksAgainst Wᵣ']
  [Wₗ'.IsStableUnderBaseChangeAgainst Wᵣ'] [Wᵣ'.IsStableUnderBaseChangeAgainst Wₗ']
  [Wₗ'.IsStableUnderComposition] [Wᵣ'.IsStableUnderComposition]

/-- Compatibility of `ofNatTrans` with the identity span and `mapIdIso`. -/
lemma ofNatTrans_mapIdIso {F G : C ⥤ D} (α : F ⟶ G)
    (hFₗ : Wₗ ≤ Wₗ'.inverseImage F) (hFᵣ : Wᵣ ≤ Wᵣ'.inverseImage F)
    (hGₗ : Wₗ ≤ Wₗ'.inverseImage G) (hGᵣ : Wᵣ ≤ Wᵣ'.inverseImage G)
    (X : SpanBicat C Wₗ Wᵣ) :
    FramedHom.vcomp
        (ofNatTrans α hFₗ hFᵣ hGₗ hGᵣ (𝟙 X))
        ((FramedHom.globularEquiv _ _).symm (SpanBicat.mapIdIso G hGₗ hGᵣ X).hom)
        (Category.comp_id _) (Category.comp_id _) =
      FramedHom.vcomp
        ((FramedHom.globularEquiv _ _).symm (SpanBicat.mapIdIso F hFₗ hFᵣ X).hom)
        (FramedHom.unitCell (Wₗ := Wₗ') (Wᵣ := Wᵣ') (α.app X.of))
        (Category.id_comp _) (Category.id_comp _) := by
  ext; simp

/-- Compatibility of `ofNatTrans` with horizontal composition and `mapComp`. -/
lemma ofNatTrans_mapComp {F G : C ⥤ D} (α : F ⟶ G)
    (hFₗ : Wₗ ≤ Wₗ'.inverseImage F) (hFᵣ : Wᵣ ≤ Wᵣ'.inverseImage F)
    (hGₗ : Wₗ ≤ Wₗ'.inverseImage G) (hGᵣ : Wᵣ ≤ Wᵣ'.inverseImage G)
    {X Y Z : SpanBicat C Wₗ Wᵣ} (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z) :
    FramedHom.vcomp
        (ofNatTrans α hFₗ hFᵣ hGₗ hGᵣ (S₁ ≫ S₂))
        ((FramedHom.globularEquiv _ _).symm (SpanBicat.mapComp G hGₗ hGᵣ S₁ S₂))
        (Category.comp_id _) (Category.comp_id _) =
      FramedHom.vcomp
        ((FramedHom.globularEquiv _ _).symm (SpanBicat.mapComp F hFₗ hFᵣ S₁ S₂))
        (FramedHom.hcomp (ofNatTrans α hFₗ hFᵣ hGₗ hGᵣ S₁)
          (ofNatTrans α hFₗ hFᵣ hGₗ hGᵣ S₂))
        (Category.id_comp _) (Category.id_comp _) := by
  apply FramedHom.ext
  apply SpanBicat.comp_hom_ext_apex <;> simp [α.naturality]

end Coherence

end NatTrans

end FramedHom

end CategoryTheory.Span
