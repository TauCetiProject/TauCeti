/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import TauCeti.CategoryTheory.Sites.Over.Sigma.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Restriction of presheaves on an over category and total presheaves

A presheaf of types `P` on `Over S` has a total presheaf `Over.sigmaPresheaf P` on `C`, whose
sections over `T` are the pairs of a morphism `h : T ⟶ S` and an element of `P (T, h)`. It lies over
the representable presheaf of `S`, by the projection `Over.sigmaPresheafFst P`. For `q : S' ⟶ S`,
the total presheaf of the restriction of `P` to `Over S'` is the fibre product of the total presheaf
of `P` with `S'` over `S` (`Over.isPullback_sigmaPresheafRestrict`).

## Main declarations

* `CategoryTheory.Over.sigmaPresheafRestrict`: the morphism from the total presheaf of the
  restriction of `P` along `q : S' ⟶ S` to that of `P`.
* `CategoryTheory.Over.isPullback_sigmaPresheafRestrict`: the cartesian square.
* `CategoryTheory.Over.sigmaOverRestrictIso`: the same as an isomorphism with the base change along
  `q` in `Over (yoneda.obj S')`. It is natural in `P`
  (`CategoryTheory.Over.sigmaOverRestrictNatIso`).
-/

public section

open Opposite CategoryTheory.Limits

universe v u

namespace CategoryTheory.Over

variable {C : Type u} [Category.{v} C] {S S' : C}

/-- For `q : S' ⟶ S`, the morphism from the total presheaf of the restriction of `P` to `Over S'` to
that of `P`, sending `⟨h, s⟩` to `⟨h ≫ q, s⟩`. -/
def sigmaPresheafRestrict (q : S' ⟶ S) (P : (Over S)ᵒᵖ ⥤ Type v) :
    sigmaPresheaf ((Over.map q).op ⋙ P) ⟶ sigmaPresheaf P where
  app _ := ↾fun x ↦ ⟨x.1 ≫ q, x.2⟩
  naturality T T' g := by
    ext ⟨h, s⟩
    -- Restricting `⟨h ≫ q, s⟩` along the underlying morphism of the image under `Over.map q` of
    -- `g : (T', g ≫ h) ⟶ (T, h)`.
    exact (sigmaPresheaf_map_left_mk (P := P)
      ((Over.map q).map (homMk g.unop rfl : mk (g.unop ≫ h) ⟶ mk h)) s).symm

@[simp]
lemma sigmaPresheafRestrict_app_apply (q : S' ⟶ S) (P : (Over S)ᵒᵖ ⥤ Type v) (T : Cᵒᵖ)
    (x : (sigmaPresheaf ((Over.map q).op ⋙ P)).obj T) :
    (sigmaPresheafRestrict q P).app T x = ⟨x.1 ≫ q, x.2⟩ :=
  (rfl)

/-- The morphism `sigmaPresheafRestrict q P` lies over `q`. -/
@[reassoc (attr := simp)]
lemma sigmaPresheafRestrict_comp_sigmaPresheafFst (q : S' ⟶ S) (P : (Over S)ᵒᵖ ⥤ Type v) :
    sigmaPresheafRestrict q P ≫ sigmaPresheafFst P = sigmaPresheafFst _ ≫ yoneda.map q := by
  ext T x
  simp

/-- The morphism `sigmaPresheafRestrict q P` is natural in `P`. -/
@[reassoc]
lemma sigmaPresheafMap_whiskerLeft_comp_sigmaPresheafRestrict (q : S' ⟶ S)
    {P Q : (Over S)ᵒᵖ ⥤ Type v} (φ : P ⟶ Q) :
    sigmaPresheafMap (Functor.whiskerLeft (Over.map q).op φ) ≫ sigmaPresheafRestrict q Q =
      sigmaPresheafRestrict q P ≫ sigmaPresheafMap φ := by
  ext T x
  -- Both sides send `⟨h, s⟩` to `⟨h ≫ q, φ s⟩`.
  exact ((congrArg _ (sigmaPresheafMap_app_apply _ T x)).trans
    (sigmaPresheafRestrict_app_apply q Q T _)).trans
      ((congrArg _ (sigmaPresheafRestrict_app_apply q P T x)).trans
        (sigmaPresheafMap_app_apply φ T _)).symm

/-- **Base change of the total presheaf.** For `q : S' ⟶ S`, the total presheaf of the restriction
of `P` to `Over S'` is the fibre product over `S` of `S'` and the total presheaf of `P`. -/
theorem isPullback_sigmaPresheafRestrict (q : S' ⟶ S) (P : (Over S)ᵒᵖ ⥤ Type v) :
    IsPullback (sigmaPresheafRestrict q P) (sigmaPresheafFst _) (sigmaPresheafFst P)
      (yoneda.map q) := by
  refine .of_forall_isPullback_app fun T ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · rw [← NatTrans.comp_app, sigmaPresheafRestrict_comp_sigmaPresheafFst, NatTrans.comp_app]
  · intro x y ⟨h₁, h₂⟩
    simp only [sigmaPresheafRestrict_app_apply, yoneda_obj_obj, sigmaPresheafFst_app_apply] at h₁ h₂
    obtain ⟨h, s⟩ := x
    obtain ⟨h', s'⟩ := y
    obtain rfl : h = h' := h₂
    exact congrArg (Sigma.mk h)
      (sigma_mk_injective (β := fun k : T.unop ⟶ S ↦ P.obj (op (mk k))) h₁)
  · intro x h w
    simp only [yoneda_obj_obj, sigmaPresheafFst_app_apply, yoneda_map_app, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk] at w
    obtain ⟨k, s⟩ := x
    obtain rfl : k = h ≫ q := w
    exact ⟨⟨h, s⟩, sigmaPresheafRestrict_app_apply q P T ⟨h, s⟩,
      sigmaPresheafFst_app_apply ((Over.map q).op ⋙ P) T ⟨h, s⟩⟩

/-- The total presheaf of the restriction of `P` along `q : S' ⟶ S` is the base change of the total
presheaf of `P`, as objects over `h_{S'}`. -/
noncomputable def sigmaOverRestrictIso (P : (Over S)ᵒᵖ ⥤ Type v) (q : S' ⟶ S) :
    sigmaOver ((Over.map q).op ⋙ P) ≅ (Over.pullback (yoneda.map q)).obj (sigmaOver P) :=
  Over.isoMk (isPullback_sigmaPresheafRestrict q P).isoPullback (by simp)

/-- After projection to the total presheaf of `P`, the isomorphism `sigmaOverRestrictIso` is the
morphism `(h, s) ↦ (h ≫ q, s)`. -/
@[reassoc (attr := simp)]
lemma sigmaOverRestrictIso_hom_left_fst (P : (Over S)ᵒᵖ ⥤ Type v) (q : S' ⟶ S) :
    (sigmaOverRestrictIso P q).hom.left ≫ pullback.fst (sigmaPresheafFst P) (yoneda.map q) =
      sigmaPresheafRestrict q P :=
  (isPullback_sigmaPresheafRestrict q P).isoPullback_hom_fst

/-- The base change isomorphism `sigmaOverRestrictIso` is natural in the presheaf. -/
@[reassoc]
lemma sigmaOverRestrictIso_hom_naturality {P Q : (Over S)ᵒᵖ ⥤ Type v} (φ : P ⟶ Q) (q : S' ⟶ S) :
    sigmaOverMap (Functor.whiskerLeft (Over.map q).op φ) ≫ (sigmaOverRestrictIso Q q).hom =
      (sigmaOverRestrictIso P q).hom ≫ (Over.pullback (yoneda.map q)).map (sigmaOverMap φ) := by
  have h (P : (Over S)ᵒᵖ ⥤ Type v) : (sigmaOverRestrictIso P q).hom.left ≫
      pullback.snd (sigmaPresheafFst P) (yoneda.map q) = sigmaPresheafFst _ :=
    Over.w (sigmaOverRestrictIso P q).hom
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp [sigmaPresheafMap_whiskerLeft_comp_sigmaPresheafRestrict]
  · simp [h]

/-- Base change of total presheaves as a natural isomorphism: restricting a presheaf along
`q : S' ⟶ S` and then taking the total presheaf is the same as taking the total presheaf and then
its base change along `q`. Its components are the isomorphisms `sigmaOverRestrictIso`. -/
noncomputable def sigmaOverRestrictNatIso (q : S' ⟶ S) :
    (Functor.whiskeringLeft _ _ _).obj (Over.map q).op ⋙ sigmaOverFunctor S' ≅
      sigmaOverFunctor S ⋙ Over.pullback (yoneda.map q) :=
  NatIso.ofComponents (fun P ↦ sigmaOverRestrictIso P q)
    fun φ ↦ sigmaOverRestrictIso_hom_naturality φ q

@[simp]
lemma sigmaOverRestrictNatIso_hom_app (q : S' ⟶ S) (P : (Over S)ᵒᵖ ⥤ Type v) :
    (sigmaOverRestrictNatIso q).hom.app P = (sigmaOverRestrictIso P q).hom :=
  (rfl)

end CategoryTheory.Over
