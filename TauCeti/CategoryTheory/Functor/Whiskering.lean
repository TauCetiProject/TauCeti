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

A natural transformation from a bifunctor to a flipped bifunctor, such as a braiding, is natural in
both variables at once (`CategoryTheory.NatTrans.naturality₂_of_flip`).

Natural transformations `T₁ ⟶ T₁'` and `T₂ ⟶ T₂'` which are compatible with comparisons of the
composites `T₁ ⋙ T₂` and `T₁' ⋙ T₂'` with single functors can be pasted with transformations
`T₁' ⋙ Q ⟶ P` and `T₂' ⋙ R ⟶ Q` (`CategoryTheory.NatTrans.map_app_comp_map_app_comp_app`).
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

namespace CategoryTheory.NatTrans

/-- Naturality in both variables of a natural transformation `τ : F ⟶ H.flip`, such as a
braiding. -/
@[reassoc]
theorem naturality₂_of_flip {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ D ⥤ E} {H : D ⥤ C ⥤ E} (τ : F ⟶ H.flip) {X X' : C} {Y Y' : D}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (F.map f).app Y ≫ (F.obj X').map g ≫ (τ.app X').app Y' =
      (τ.app X).app Y ≫ (H.map g).app X ≫ (H.obj Y').map f := by
  have h₁ := (τ.app X').naturality g
  have h₂ := congr($(τ.naturality f).app Y)
  dsimp at h₁ h₂
  rw [h₁, reassoc_of% h₂, NatTrans.naturality]

/-- Pasting with a comparison of composites. Let `i : T₁ ⟶ T₁'`, `j : T₂ ⟶ T₂'` and `k : T₃ ⟶ T₃'`
be compatible at `M` with transformations `c : T₁ ⋙ T₂ ⟶ T₃` and `c' : T₁' ⋙ T₂' ⟶ T₃'`, and let
`ρ : T₁' ⋙ Q ⟶ P`, `σ : T₂' ⋙ R ⟶ Q` and `τ : T₃' ⋙ R ⟶ P` be compatible at `M` with `c'`. Then the
composites of `ρ`, `σ` and `τ` with `i`, `j` and `k` are compatible at `M` with `c`. -/
theorem map_app_comp_map_app_comp_app {C D E X : Type*} [Category* C] [Category* D] [Category* E]
    [Category* X] {T₁ T₁' : C ⥤ D} {T₂ T₂' : D ⥤ E} {T₃ T₃' : C ⥤ E} {P : C ⥤ X} {Q : D ⥤ X}
    {R : E ⥤ X} (i : T₁ ⟶ T₁') (j : T₂ ⟶ T₂') (k : T₃ ⟶ T₃') (c : T₁ ⋙ T₂ ⟶ T₃)
    (c' : T₁' ⋙ T₂' ⟶ T₃') (ρ : T₁' ⋙ Q ⟶ P) (σ : T₂' ⋙ R ⟶ Q) (τ : T₃' ⋙ R ⟶ P) (M : C)
    (hc : c.app M ≫ k.app M = T₂.map (i.app M) ≫ j.app (T₁'.obj M) ≫ c'.app M)
    (hτ : R.map (c'.app M) ≫ τ.app M = σ.app (T₁'.obj M) ≫ ρ.app M) :
    R.map (c.app M) ≫ R.map (k.app M) ≫ τ.app M =
      (R.map (j.app (T₁.obj M)) ≫ σ.app (T₁.obj M)) ≫ Q.map (i.app M) ≫ ρ.app M := by
  have h := σ.naturality_assoc (i.app M) (ρ.app M)
  dsimp only [Functor.comp_obj, Functor.comp_map] at h hτ
  rw [Category.assoc, ← h, ← Functor.map_comp_assoc, hc, ← Functor.map_comp_assoc,
    ← j.naturality, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc, hτ]

end CategoryTheory.NatTrans
