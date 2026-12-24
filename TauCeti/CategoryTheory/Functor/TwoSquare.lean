/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.GuitartExact.VerticalComposition

/-!
# Invertibility and conjugation of two-squares

Whiskering a two-square `w` at the top or at the bottom by an isomorphism changes it by
composition with an isomorphism, so the whiskered square is invertible exactly when `w` is. This
lets invertibility of a two-square be read back through conjugation by an isomorphism.

The vertical functors of two-squares can also be replaced by isomorphic ones. Squares which paste
horizontally or vertically still do so, and a square compatible with comparisons of its horizontal
or vertical functors with identities remains compatible with them. In the statements about vertical
pasting and about comparisons of the vertical functors, the isomorphisms are assumed to be
compatible with the comparisons of the vertical functors. These lemmas are stated on components, for
Mathlib's `CategoryTheory.TwoSquare.whiskerVertical` at the two components of the isomorphisms.

## Main declarations

* `CategoryTheory.TwoSquare.isIso_whiskerTop_iff`: a two-square whiskered at the top by an
  isomorphism is invertible if and only if the square is.
* `CategoryTheory.TwoSquare.isIso_whiskerBottom_iff`: the same at the bottom.
* `CategoryTheory.TwoSquare.whiskerVertical_app_comp_app_eq_map_app_comp`,
  `CategoryTheory.TwoSquare.whiskerVertical_app_comp_map_app_eq_app_comp`: replacing the vertical
  functors by isomorphic ones preserves horizontal and vertical pasting.
* `CategoryTheory.TwoSquare.whiskerVertical_app_comp_app_eq_map_app`,
  `CategoryTheory.TwoSquare.whiskerVertical_app_comp_map_app_eq_app`: it preserves compatibility
  with comparisons of the horizontal, respectively the vertical, functors with identities.
-/

public section

namespace CategoryTheory

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃} {C₄ : Type u₄}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃] [Category.{v₄} C₄]
  {T T' : C₁ ⥤ C₂} {L : C₁ ⥤ C₃} {R : C₂ ⥤ C₄} {B B' : C₃ ⥤ C₄}

/-- A two-square whiskered at the top by an isomorphism is invertible if and only if the square
is. -/
theorem TwoSquare.isIso_whiskerTop_iff (w : TwoSquare T' L R B) (α : T ⟶ T') [IsIso α] :
    IsIso (w.whiskerTop α) ↔ IsIso w :=
  isIso_comp_left_iff (Functor.whiskerRight α R) (g := w)

/-- A two-square whiskered at the bottom by an isomorphism is invertible if and only if the
square is. -/
theorem TwoSquare.isIso_whiskerBottom_iff (w : TwoSquare T L R B) (α : B ⟶ B') [IsIso α] :
    IsIso (w.whiskerBottom α) ↔ IsIso w :=
  isIso_comp_right_iff (Functor.whiskerLeft L α) (g := w)

namespace TwoSquare

/-- Conjugating a square of functors whose horizontal functors are comparable with identities. If
the square `σ` over the vertical functor `t` is compatible with the comparisons `c` and `d`, then so
is the square obtained by replacing `t` by an isomorphic functor. -/
lemma whiskerVertical_app_comp_app_eq_map_app {X Y : Type*} [Category* X] [Category* Y]
    {T : X ⥤ X} {S : Y ⥤ Y} {t B : X ⥤ Y} (σ : TwoSquare T t t S) (I : t ≅ B) (c : T ⟶ 𝟭 X)
    (d : S ⟶ 𝟭 Y) (M : X) (h : σ.app M ≫ d.app (t.obj M) = t.map (c.app M)) :
    (σ.whiskerVertical I.hom I.inv).app M ≫ d.app (B.obj M) = B.map (c.app M) := by
  have hd := d.naturality (I.hom.app M)
  have hI := I.inv.naturality (c.app M)
  simp only [Functor.id_map] at hd hI
  simp only [whiskerVertical_app, Category.assoc, hd, reassoc_of% h, ← reassoc_of% hI]
  simp

/-- Conjugating a horizontal pasting of squares of functors. If `σ`, `σ'` are squares over the
vertical functors `t`, `t'`, `t''` which paste to `σ''` along the comparisons `c` and `d`, then so
do the squares obtained by replacing the vertical functors by isomorphic ones. -/
lemma whiskerVertical_app_comp_app_eq_map_app_comp {X X' X'' Y Y' Y'' : Type*} [Category* X]
    [Category* X'] [Category* X''] [Category* Y] [Category* Y'] [Category* Y'']
    {T : X ⥤ X'} {T' : X' ⥤ X''} {T'' : X ⥤ X''}
    {S : Y ⥤ Y'} {S' : Y' ⥤ Y''} {S'' : Y ⥤ Y''} {t B : X ⥤ Y} {t' B' : X' ⥤ Y'}
    {t'' B'' : X'' ⥤ Y''} (σ : TwoSquare T t t' S) (σ' : TwoSquare T' t' t'' S')
    (σ'' : TwoSquare T'' t t'' S'') (I : t ≅ B) (I' : t' ≅ B') (I'' : t'' ≅ B'') (c : T'' ⟶ T ⋙ T')
    (d : S'' ⟶ S ⋙ S') (M : X)
    (h : σ''.app M ≫ d.app (t.obj M) =
      t''.map (c.app M) ≫ σ'.app (T.obj M) ≫ S'.map (σ.app M)) :
    (σ''.whiskerVertical I.hom I''.inv).app M ≫ d.app (B.obj M) =
      B''.map (c.app M) ≫ (σ'.whiskerVertical I'.hom I''.inv).app (T.obj M) ≫
        S'.map ((σ.whiskerVertical I.hom I'.inv).app M) := by
  have hd := d.naturality (I.hom.app M)
  have hI := I''.inv.naturality (c.app M)
  simp only [Functor.comp_map] at hd hI
  simp only [whiskerVertical_app, Functor.map_comp, Category.assoc, hd, reassoc_of% h,
    reassoc_of% hI]
  rw [← S'.map_comp_assoc (I'.hom.app _), Iso.hom_inv_id_app, S'.map_id, Category.id_comp]

/-- Conjugating a square of functors whose vertical functors are comparable with identities. If the
square `σ` is compatible with the comparisons `c` and `c'` of its vertical functors, and these
correspond to comparisons `d` and `d'` of isomorphic functors, then the square obtained by replacing
the vertical functors is compatible with `d` and `d'`. -/
lemma whiskerVertical_app_comp_map_app_eq_app {X Y : Type*} [Category* X] [Category* Y]
    {T : X ⥤ Y} {t B : X ⥤ X} {t' B' : Y ⥤ Y} (σ : TwoSquare T t t' T) (I : t ≅ B) (I' : t' ≅ B')
    (c : t ⟶ 𝟭 X) (d : B ⟶ 𝟭 X) (c' : t' ⟶ 𝟭 Y) (d' : B' ⟶ 𝟭 Y) (M : X)
    (hI : I.hom.app M ≫ d.app M = c.app M)
    (hI' : I'.hom.app (T.obj M) ≫ d'.app (T.obj M) = c'.app (T.obj M))
    (h : σ.app M ≫ T.map (c.app M) = c'.app (T.obj M)) :
    (σ.whiskerVertical I.hom I'.inv).app M ≫ T.map (d.app M) = d'.app (T.obj M) := by
  simp only [whiskerVertical_app, Category.assoc, ← T.map_comp, hI, h, ← hI']
  simp

/-- Conjugating a vertical pasting of squares of functors. Let `σ₁` and `σ₂` be squares with
horizontal functors `T`, `S`, `U`, which paste to `σ` along the comparisons `c` and `c'` of the
vertical functors. If the vertical functors are replaced by isomorphic ones, compatibly with
comparisons `d` and `d'`, then the resulting squares paste along `d` and `d'`. -/
lemma whiskerVertical_app_comp_map_app_eq_app_comp {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type*} [Category* X₁]
    [Category* X₂] [Category* X₃] [Category* Y₁] [Category* Y₂] [Category* Y₃]
    {T : X₁ ⥤ Y₁} {S : X₂ ⥤ Y₂} {U : X₃ ⥤ Y₃}
    {t₁ B₁ : X₁ ⥤ X₂} {t₂ B₂ : X₂ ⥤ X₃} {t B : X₁ ⥤ X₃}
    {t₁' B₁' : Y₁ ⥤ Y₂} {t₂' B₂' : Y₂ ⥤ Y₃} {t' B' : Y₁ ⥤ Y₃}
    (σ₁ : TwoSquare T t₁ t₁' S) (σ₂ : TwoSquare S t₂ t₂' U) (σ : TwoSquare T t t' U)
    (I₁ : t₁ ≅ B₁) (I₂ : t₂ ≅ B₂) (I : t ≅ B) (I₁' : t₁' ≅ B₁') (I₂' : t₂' ≅ B₂') (I' : t' ≅ B')
    (c : t ⟶ t₁ ⋙ t₂) (d : B ⟶ B₁ ⋙ B₂) (c' : t' ⟶ t₁' ⋙ t₂') (d' : B' ⟶ B₁' ⋙ B₂') (M : X₁)
    (hI : I.hom.app M ≫ d.app M =
      c.app M ≫ I₂.hom.app (t₁.obj M) ≫ B₂.map (I₁.hom.app M))
    (hI' : I'.hom.app (T.obj M) ≫ d'.app (T.obj M) =
      c'.app (T.obj M) ≫ I₂'.hom.app (t₁'.obj (T.obj M)) ≫ B₂'.map (I₁'.hom.app (T.obj M)))
    (h : σ.app M ≫ U.map (c.app M) =
      c'.app (T.obj M) ≫ t₂'.map (σ₁.app M) ≫ σ₂.app (t₁.obj M)) :
    (σ.whiskerVertical I.hom I'.inv).app M ≫ U.map (d.app M) =
      d'.app (T.obj M) ≫ B₂'.map ((σ₁.whiskerVertical I₁.hom I₁'.inv).app M) ≫
        (σ₂.whiskerVertical I₂.hom I₂'.inv).app (B₁.obj M) := by
  -- The comparison `d'` is the conjugate of `c'`, by `hI'`.
  have hd' : d'.app (T.obj M) ≫ B₂'.map (I₁'.inv.app (T.obj M)) =
      I'.inv.app (T.obj M) ≫ c'.app (T.obj M) ≫ I₂'.hom.app (t₁'.obj (T.obj M)) := by
    rw [← cancel_epi (I'.hom.app (T.obj M)), reassoc_of% hI', ← B₂'.map_comp]
    simp
  have hσ₂ := σ₂.naturality (I₁.hom.app M)
  have hI₂ := I₂.hom.naturality (I₁.hom.app M)
  have hI₂' := I₂'.hom.naturality (σ₁.app M ≫ S.map (I₁.hom.app M))
  simp only [Functor.comp_map, Functor.comp_obj] at hσ₂ hI₂'
  have hU := congrArg U.map hI
  simp only [U.map_comp] at hU
  simp only [whiskerVertical_app, B₂'.map_comp (I₁'.inv.app _), Category.assoc]
  rw [hU, reassoc_of% h, reassoc_of% hd', ← reassoc_of% hI₂', Iso.hom_inv_id_app_assoc,
    t₂'.map_comp, Category.assoc, reassoc_of% hσ₂, ← U.map_comp, ← U.map_comp, hI₂]

end TwoSquare

end CategoryTheory
