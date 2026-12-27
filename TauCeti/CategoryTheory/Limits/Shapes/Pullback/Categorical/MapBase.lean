/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Changing the base of a categorical pullback

For functors `F : A ⥤ B`, `G : C ⥤ B` and `H : B ⥤ D`, applying `H` to the structural isomorphism
defines a functor `CategoricalPullback.mapBase F G H : F ⊡ G ⥤ (F ⋙ H) ⊡ (G ⋙ H)` which keeps both
components. It is always faithful, and it is full when `H` is faithful. Its essential image
consists of the triples `(a, c, H (F a) ≅ H (G c))` whose isomorphism is the image under `H` of an
isomorphism `F a ≅ G c`.

If `F = G` restricts bundles to the complement of a divisor and `H` restricts further, to the
complement of a larger divisor, then `mapBase F F H` regards a modification along the smaller
divisor as one along the larger divisor. Its essential image is the locus of the modifications
which extend over the additional part of the divisor.

## Main declarations

* `CategoryTheory.Limits.CategoricalPullback.mapBase`: the functor
  `F ⊡ G ⥤ (F ⋙ H) ⊡ (G ⋙ H)`.
* `CategoryTheory.Limits.CategoricalPullback.full_mapBase`: it is full for `H` faithful.
* `CategoryTheory.Limits.CategoricalPullback.essImage_mapBase_iff`: its essential image.
* `CategoryTheory.Limits.CategoricalPullback.isEquivalence_mapBase`: it is an equivalence for `H`
  fully faithful.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*
-/

public section

namespace CategoryTheory.Limits.CategoricalPullback

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄} {E : Type u₅}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D] [Category.{v₅} E]
  (F : A ⥤ B) (G : C ⥤ B) (H : B ⥤ D)

/-- The functor `F ⊡ G ⥤ (F ⋙ H) ⊡ (G ⋙ H)` which keeps both components of an object and applies
`H` to its structural isomorphism. It is the functor `patchingFunctor` of the canonical square of
`F ⊡ G`, whiskered with `H`. -/
-- The projections must reduce in the types of the comparison and the morphism components.
@[expose]
def mapBase : F ⊡ G ⥤ (F ⋙ H) ⊡ (G ⋙ H) :=
  patchingFunctor (P := π₁ F G) (Q := π₂ F G) (Functor.isoWhiskerRight (catCommSq F G).iso H)

@[simp]
theorem mapBase_obj_fst (x : F ⊡ G) : ((mapBase F G H).obj x).fst = x.fst :=
  (rfl)

@[simp]
theorem mapBase_obj_snd (x : F ⊡ G) : ((mapBase F G H).obj x).snd = x.snd :=
  (rfl)

/-- The structural isomorphism after the change of base is the image under `H`. -/
@[simp]
theorem mapBase_obj_iso (x : F ⊡ G) : ((mapBase F G H).obj x).iso = H.mapIso x.iso :=
  (rfl)

@[simp]
theorem mapBase_map_fst {x y : F ⊡ G} (f : x ⟶ y) : ((mapBase F G H).map f).fst = f.fst :=
  (rfl)

@[simp]
theorem mapBase_map_snd {x y : F ⊡ G} (f : x ⟶ y) : ((mapBase F G H).map f).snd = f.snd :=
  (rfl)

/-- Changing the base does not change the first component. -/
@[simp]
theorem mapBase_comp_π₁ : mapBase F G H ⋙ π₁ (F ⋙ H) (G ⋙ H) = π₁ F G :=
  (rfl)

/-- Changing the base does not change the second component. -/
@[simp]
theorem mapBase_comp_π₂ : mapBase F G H ⋙ π₂ (F ⋙ H) (G ⋙ H) = π₂ F G :=
  (rfl)

/-- Changing the base along the identity functor is the identity. -/
@[simp]
theorem mapBase_id : mapBase F G (𝟭 B) = 𝟭 (F ⊡ G) :=
  (rfl)

/-- Changing the base along a composite functor is the composite of the changes of base. -/
theorem mapBase_comp (K : D ⥤ E) :
    mapBase F G (H ⋙ K) = mapBase F G H ⋙ mapBase (F ⋙ H) (G ⋙ H) K :=
  (rfl)

/-- In the comma categories, changing the base along `H` is postcomposition with `H`. -/
theorem mapBase_comp_toComma :
    mapBase F G H ⋙ toComma (F ⋙ H) (G ⋙ H) = toComma F G ⋙ Comma.post F G H :=
  (rfl)

/-- Changing the base is faithful, because it keeps both components of a morphism. -/
instance faithful_mapBase : (mapBase F G H).Faithful :=
  .of_comp_eq (mapBase_comp_toComma F G H)

/-- Changing the base along a faithful functor is full. -/
instance full_mapBase [H.Faithful] : (mapBase F G H).Full :=
  .of_comp_faithful_iso (eqToIso (mapBase_comp_toComma F G H))

variable {F G H}

/-- The essential image of the change of base along `H` consists of the objects whose structural
isomorphism is the image under `H` of an isomorphism in `B`. -/
theorem essImage_mapBase_iff {y : (F ⋙ H) ⊡ (G ⋙ H)} :
    (mapBase F G H).essImage y ↔ ∃ i : F.obj y.fst ≅ G.obj y.snd, H.mapIso i = y.iso := by
  constructor
  · rintro ⟨x, ⟨e⟩⟩
    -- The components of `(mapBase F G H).obj x` are those of `x` by definition. Here the
    -- components of `e.symm` and their square are stated for `x`.
    obtain ⟨a, c, h⟩ : ∃ (a : y.fst ≅ x.fst) (c : y.snd ≅ x.snd),
        H.map (F.map a.hom) ≫ H.map x.iso.hom = y.iso.hom ≫ H.map (G.map c.hom) :=
      ⟨(π₁ _ _).mapIso e.symm, (π₂ _ _).mapIso e.symm, e.inv.w⟩
    refine ⟨F.mapIso a ≪≫ x.iso ≪≫ G.mapIso c.symm, ?_⟩
    ext
    simp [reassoc_of% h, ← H.map_comp (G.map _), ← G.map_comp]
  · rintro ⟨i, hi⟩
    -- The square for `mkIso`, stated for the components of `y` for the same reason.
    have w : (F ⋙ H).map (𝟙 y.fst) ≫ y.iso.hom = H.map i.hom ≫ (G ⋙ H).map (𝟙 y.snd) := by
      simp [← hi]
    exact ⟨⟨y.fst, y.snd, i⟩, ⟨mkIso (Iso.refl y.fst) (Iso.refl y.snd) w⟩⟩

variable (F G H)

/-- Changing the base along a full functor which reflects isomorphisms is essentially surjective. -/
instance essSurj_mapBase [H.Full] [H.ReflectsIsomorphisms] : (mapBase F G H).EssSurj where
  mem_essImage y := by
    obtain ⟨f, hf⟩ := H.map_surjective y.iso.hom
    have : IsIso (H.map f) := hf ▸ inferInstance
    have : IsIso f := isIso_of_reflects_iso f H
    exact essImage_mapBase_iff.2 ⟨asIso f, Iso.ext hf⟩

/-- Changing the base along a fully faithful functor is an equivalence. -/
instance isEquivalence_mapBase [H.Full] [H.Faithful] : (mapBase F G H).IsEquivalence where

end CategoryTheory.Limits.CategoricalPullback
