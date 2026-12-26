/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Yoneda
public import TauCeti.CategoryTheory.Sites.Over.Basic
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

* `CategoryTheory.Over.sigmaPresheafFst`: the projection to the presheaf represented by `S`.
* `CategoryTheory.Over.sigmaPresheafRestrict`: the morphism from the total presheaf of the
  restriction of `P` along `q : S' ⟶ S` to that of `P`.
* `CategoryTheory.Over.isPullback_sigmaPresheafRestrict`: the cartesian square.
-/

public section

open Opposite CategoryTheory.Limits

universe v u

namespace CategoryTheory.Over

variable {C : Type u} [Category.{v} C] {S S' : C}

/-- The projection from the total presheaf of `P` to the presheaf represented by `S`, sending
`⟨h, s⟩` to `h`. -/
-- Exposed so that statements about sections over the image of `⟨h, s⟩` see that it is `h`.
@[expose]
def sigmaPresheafFst (P : (Over S)ᵒᵖ ⥤ Type v) : sigmaPresheaf P ⟶ yoneda.obj S where
  app _ := ↾Sigma.fst

@[simp]
lemma sigmaPresheafFst_app_apply (P : (Over S)ᵒᵖ ⥤ Type v) (T : Cᵒᵖ)
    (x : (sigmaPresheaf P).obj T) : dsimp% (sigmaPresheafFst P).app T x = x.1 :=
  (rfl)

/-- The form of `sigmaPresheafFst_app_apply` for an explicit pair, to which `simp` does not apply
that lemma because it does not unfold `(sigmaPresheaf P).obj T` to a type of pairs. -/
@[simp]
lemma sigmaPresheafFst_app_mk (P : (Over S)ᵒᵖ ⥤ Type v) (T : Cᵒᵖ) (h : T.unop ⟶ S)
    (s : P.obj (op (mk h))) : dsimp% (sigmaPresheafFst P).app T ⟨h, s⟩ = h :=
  (rfl)

/-- The projection is natural in the presheaf. -/
@[reassoc (attr := simp)]
lemma sigmaPresheafMap_comp_sigmaPresheafFst {P Q : (Over S)ᵒᵖ ⥤ Type v} (φ : P ⟶ Q) :
    sigmaPresheafMap φ ≫ sigmaPresheafFst Q = sigmaPresheafFst P := by
  ext T x
  simp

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

end CategoryTheory.Over
