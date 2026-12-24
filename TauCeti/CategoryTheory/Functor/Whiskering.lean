/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Whiskering

/-!
# Whiskering and opposite categories

We transfer equivalences given by precomposition to opposite functor categories using
`Functor.leftOpRightOpEquiv`.

We also record that whiskering on the right commutes with whiskering on the left on the nose
(`CategoryTheory.Functor.whiskerRight_left'`): Mathlib's `CategoryTheory.Functor.whiskerRight_left`
states this up to the associators of functor composition, whose components are identities.

A bifunctor `F` which inverts the components of `η : 𝟭 ⟶ G` in its first variable and those of
`θ : 𝟭 ⟶ H` in its second variable is isomorphic to `(X, Y) ↦ F (G X) (H Y)`
(`CategoryTheory.Functor.whiskeringLeft₂IsoOfIsIso`), for instance when `G` and `H` are
localizations.

The vertical functors of squares of functors can be replaced by isomorphic ones: squares which paste
horizontally still do so (`CategoryTheory.Iso.conj_square_pasting_app`), and a square compatible
with comparisons of its horizontal functors with identities remains compatible with them
(`CategoryTheory.Iso.conj_square_app_comp_eq_map_app`). The same holds for vertical pasting
(`CategoryTheory.Iso.conj_square_vertical_pasting_app`) and for comparisons of the vertical functors
with identities (`CategoryTheory.Iso.conj_square_app_comp_map_app_eq`), if the isomorphisms are
compatible with the comparisons of the vertical functors.
-/

public section

namespace CategoryTheory.Functor

open Opposite

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- If precomposition with `J` is an equivalence for functors valued in `Eᵒᵖ`,
then precomposition with `J.op` is an equivalence for functors valued in `E`. -/
theorem isEquivalence_whiskeringLeft_op (J : C ⥤ D)
    [((whiskeringLeft C D Eᵒᵖ).obj J).IsEquivalence] :
    ((whiskeringLeft Cᵒᵖ Dᵒᵖ E).obj J.op).IsEquivalence := by
  let restrictOp := (whiskeringLeft Cᵒᵖ Dᵒᵖ E).obj J.op
  let restrictionIso : restrictOp.op ⋙ (leftOpRightOpEquiv C E).functor ≅
      (leftOpRightOpEquiv D E).functor ⋙ (whiskeringLeft C D Eᵒᵖ).obj J :=
    NatIso.ofComponents (fun F ↦ rightOpCompOp J F.unop) (by
      intro F G α
      apply NatTrans.ext
      funext X
      dsimp only [restrictOp]
      simp only [Functor.comp_map, NatTrans.comp_app, rightOpCompOp_hom_app,
        leftOpRightOpEquiv_functor_map_app, Functor.op_map, Quiver.Hom.unop_op,
        whiskeringLeft_obj_map, whiskerLeft_app, Functor.op_obj]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  have : (restrictOp.op ⋙ (leftOpRightOpEquiv C E).functor).IsEquivalence :=
    isEquivalence_of_iso restrictionIso.symm
  let := isEquivalence_of_comp_right restrictOp.op (leftOpRightOpEquiv C E).functor
  exact restrictOp.op.asEquivalence.unop.isEquivalence_functor

/-- Whiskering on the right commutes with whiskering on the left:
`whiskerRight (F.whiskerLeft α) K` is `F.whiskerLeft (whiskerRight α K)`. This is Mathlib's
`CategoryTheory.Functor.whiskerRight_left` with its associators `(F ⋙ G) ⋙ K ≅ F ⋙ G ⋙ K`
cancelled: their components are identities. -/
theorem whiskerRight_left' {B : Type*} [Category* B] (F : B ⥤ C) {G H : C ⥤ D} (α : G ⟶ H)
    (K : D ⥤ E) : whiskerRight (whiskerLeft F α) K = whiskerLeft F (whiskerRight α K) := by
  rw [whiskerRight_left]
  ext b : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, associator_hom_app, associator_inv_app,
    Category.id_comp, Category.comp_id]

section Bifunctor

variable (F : C ⥤ D ⥤ E) {G : C ⥤ C} {H : D ⥤ D} (η : 𝟭 C ⟶ G) (θ : 𝟭 D ⟶ H)
  [∀ X, IsIso (F.map (η.app X))] [∀ X Y, IsIso ((F.obj X).map (θ.app Y))]

/-- If a bifunctor `F` sends the components of `η : 𝟭 ⟶ G` in the first variable and those of
`θ : 𝟭 ⟶ H` in the second variable to isomorphisms, then `F` is isomorphic to its precomposition
with `G` and `H`. -/
noncomputable def whiskeringLeft₂IsoOfIsIso :
    F ≅ (((whiskeringLeft₂ E).obj G).obj H).obj F :=
  NatIso.ofComponents (fun X ↦ asIso (F.map (η.app X)) ≪≫
      NatIso.ofComponents (fun Y ↦ asIso ((F.obj (G.obj X)).map (θ.app Y))) fun f ↦ by
        simp [← Functor.map_comp, ← dsimp% θ.naturality])
    fun f ↦ by
      ext Y
      simp [← NatTrans.comp_app_assoc, ← Functor.map_comp, ← dsimp% η.naturality f]

/-- The components of `whiskeringLeft₂IsoOfIsIso` apply `η` in the first and then `θ` in the second
variable. -/
@[simp]
theorem whiskeringLeft₂IsoOfIsIso_hom_app_app (X : C) (Y : D) :
    ((F.whiskeringLeft₂IsoOfIsIso η θ).hom.app X).app Y =
      (F.map (η.app X)).app Y ≫ (F.obj (G.obj X)).map (θ.app Y) :=
  (rfl)

end Bifunctor

end CategoryTheory.Functor

namespace CategoryTheory.Iso

/-- Conjugating a square of functors whose horizontal functors are comparable with identities. If
the square `σ` over the vertical functor `t` is compatible with the comparisons `c` and `d`, then so
is the square obtained by replacing `t` by an isomorphic functor. -/
lemma conj_square_app_comp_eq_map_app {X Y : Type*} [Category* X] [Category* Y] {T : X ⥤ X}
    {S : Y ⥤ Y} {t B : X ⥤ Y} (I : t ≅ B) (σ : T ⋙ t ⟶ t ⋙ S) (c : T ⟶ 𝟭 X) (d : S ⟶ 𝟭 Y) (M : X)
    (h : σ.app M ≫ d.app (t.obj M) = t.map (c.app M)) :
    (I.inv.app (T.obj M) ≫ σ.app M ≫ S.map (I.hom.app M)) ≫ d.app (B.obj M) =
      B.map (c.app M) := by
  have hd := d.naturality (I.hom.app M)
  have hI := I.inv.naturality (c.app M)
  simp only [Functor.id_map] at hd hI
  simp only [Category.assoc, hd, reassoc_of% h, ← reassoc_of% hI]
  simp

/-- Conjugating a horizontal pasting of squares of functors. If `σ`, `σ'` are squares over the
vertical functors `t`, `t'`, `t''` which paste to `σ''` along the comparisons `c` and `d`, then so
do the squares obtained by replacing the vertical functors by isomorphic ones. -/
lemma conj_square_pasting_app {X X' X'' Y Y' Y'' : Type*} [Category* X] [Category* X']
    [Category* X''] [Category* Y] [Category* Y'] [Category* Y'']
    {T : X ⥤ X'} {T' : X' ⥤ X''} {T'' : X ⥤ X''}
    {S : Y ⥤ Y'} {S' : Y' ⥤ Y''} {S'' : Y ⥤ Y''} {t B : X ⥤ Y} {t' B' : X' ⥤ Y'}
    {t'' B'' : X'' ⥤ Y''} (I : t ≅ B) (I' : t' ≅ B') (I'' : t'' ≅ B'') (σ : T ⋙ t' ⟶ t ⋙ S)
    (σ' : T' ⋙ t'' ⟶ t' ⋙ S') (σ'' : T'' ⋙ t'' ⟶ t ⋙ S'') (c : T'' ⟶ T ⋙ T')
    (d : S'' ⟶ S ⋙ S') (M : X)
    (h : σ''.app M ≫ d.app (t.obj M) =
      t''.map (c.app M) ≫ σ'.app (T.obj M) ≫ S'.map (σ.app M)) :
    (I''.inv.app (T''.obj M) ≫ σ''.app M ≫ S''.map (I.hom.app M)) ≫ d.app (B.obj M) =
      B''.map (c.app M) ≫
        (I''.inv.app (T'.obj (T.obj M)) ≫ σ'.app (T.obj M) ≫ S'.map (I'.hom.app (T.obj M))) ≫
          S'.map (I'.inv.app (T.obj M) ≫ σ.app M ≫ S.map (I.hom.app M)) := by
  have hd := d.naturality (I.hom.app M)
  have hI := I''.inv.naturality (c.app M)
  simp only [Functor.comp_map] at hd hI
  simp only [Functor.map_comp, Category.assoc, hd, reassoc_of% h, reassoc_of% hI]
  rw [← S'.map_comp_assoc (I'.hom.app _), Iso.hom_inv_id_app, S'.map_id, Category.id_comp]

/-- Conjugating a square of functors whose vertical functors are comparable with identities. If the
square `σ` is compatible with the comparisons `c` and `c'` of its vertical functors, and these
correspond to comparisons `d` and `d'` of isomorphic functors, then the square obtained by replacing
the vertical functors is compatible with `d` and `d'`. -/
lemma conj_square_app_comp_map_app_eq {X Y : Type*} [Category* X] [Category* Y] {T : X ⥤ Y}
    {t B : X ⥤ X} {t' B' : Y ⥤ Y} (I : t ≅ B) (I' : t' ≅ B') (σ : T ⋙ t' ⟶ t ⋙ T) (c : t ⟶ 𝟭 X)
    (d : B ⟶ 𝟭 X) (c' : t' ⟶ 𝟭 Y) (d' : B' ⟶ 𝟭 Y) (M : X)
    (hI : I.hom.app M ≫ d.app M = c.app M)
    (hI' : I'.hom.app (T.obj M) ≫ d'.app (T.obj M) = c'.app (T.obj M))
    (h : σ.app M ≫ T.map (c.app M) = c'.app (T.obj M)) :
    (I'.inv.app (T.obj M) ≫ σ.app M ≫ T.map (I.hom.app M)) ≫ T.map (d.app M) =
      d'.app (T.obj M) := by
  simp only [Category.assoc, ← T.map_comp, hI, h, ← hI']
  simp

/-- Conjugating a vertical pasting of squares of functors. Let `σ₁` and `σ₂` be squares with
horizontal functors `T`, `S`, `U`, which paste to `σ` along the comparisons `c` and `c'` of the
vertical functors. If the vertical functors are replaced by isomorphic ones, compatibly with
comparisons `d` and `d'`, then the resulting squares paste along `d` and `d'`. -/
lemma conj_square_vertical_pasting_app {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type*} [Category* X₁] [Category* X₂]
    [Category* X₃] [Category* Y₁] [Category* Y₂] [Category* Y₃]
    {T : X₁ ⥤ Y₁} {S : X₂ ⥤ Y₂} {U : X₃ ⥤ Y₃}
    {t₁ B₁ : X₁ ⥤ X₂} {t₂ B₂ : X₂ ⥤ X₃} {t B : X₁ ⥤ X₃}
    {t₁' B₁' : Y₁ ⥤ Y₂} {t₂' B₂' : Y₂ ⥤ Y₃} {t' B' : Y₁ ⥤ Y₃}
    (I₁ : t₁ ≅ B₁) (I₂ : t₂ ≅ B₂) (I : t ≅ B) (I₁' : t₁' ≅ B₁') (I₂' : t₂' ≅ B₂') (I' : t' ≅ B')
    (σ₁ : T ⋙ t₁' ⟶ t₁ ⋙ S) (σ₂ : S ⋙ t₂' ⟶ t₂ ⋙ U) (σ : T ⋙ t' ⟶ t ⋙ U)
    (c : t ⟶ t₁ ⋙ t₂) (d : B ⟶ B₁ ⋙ B₂) (c' : t' ⟶ t₁' ⋙ t₂') (d' : B' ⟶ B₁' ⋙ B₂') (M : X₁)
    (hI : I.hom.app M ≫ d.app M =
      c.app M ≫ I₂.hom.app (t₁.obj M) ≫ B₂.map (I₁.hom.app M))
    (hI' : I'.hom.app (T.obj M) ≫ d'.app (T.obj M) =
      c'.app (T.obj M) ≫ I₂'.hom.app (t₁'.obj (T.obj M)) ≫ B₂'.map (I₁'.hom.app (T.obj M)))
    (h : σ.app M ≫ U.map (c.app M) =
      c'.app (T.obj M) ≫ t₂'.map (σ₁.app M) ≫ σ₂.app (t₁.obj M)) :
    (I'.inv.app (T.obj M) ≫ σ.app M ≫ U.map (I.hom.app M)) ≫ U.map (d.app M) =
      d'.app (T.obj M) ≫
        B₂'.map (I₁'.inv.app (T.obj M) ≫ σ₁.app M ≫ S.map (I₁.hom.app M)) ≫
          I₂'.inv.app (S.obj (B₁.obj M)) ≫ σ₂.app (B₁.obj M) ≫
            U.map (I₂.hom.app (B₁.obj M)) := by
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
  rw [B₂'.map_comp]
  simp only [Category.assoc]
  rw [hU, reassoc_of% h, reassoc_of% hd', ← reassoc_of% hI₂', Iso.hom_inv_id_app_assoc,
    t₂'.map_comp, Category.assoc, reassoc_of% hσ₂, ← U.map_comp, ← U.map_comp, hI₂]

end CategoryTheory.Iso
