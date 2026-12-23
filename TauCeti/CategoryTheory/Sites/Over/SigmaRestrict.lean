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
def sigmaPresheafFst (P : (Over S)ᵒᵖ ⥤ Type v) : sigmaPresheaf P ⟶ yoneda.obj S where
  app _ := ↾Sigma.fst

@[simp]
lemma sigmaPresheafFst_app_apply (P : (Over S)ᵒᵖ ⥤ Type v) (T : Cᵒᵖ)
    (x : (sigmaPresheaf P).obj T) : (sigmaPresheafFst P).app T x = x.1 :=
  (rfl)

/-- The projection is natural in the presheaf. -/
@[reassoc (attr := simp)]
lemma sigmaPresheafMap_comp_sigmaPresheafFst {P Q : (Over S)ᵒᵖ ⥤ Type v} (φ : P ⟶ Q) :
    sigmaPresheafMap φ ≫ sigmaPresheafFst Q = sigmaPresheafFst P := by
  ext T x
  exact ((congrArg (fun y ↦ (sigmaPresheafFst Q).app T y) (sigmaPresheafMap_app_apply φ T x)).trans
    (sigmaPresheafFst_app_apply Q T _)).trans (sigmaPresheafFst_app_apply P T x).symm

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

/-- **Base change of the total presheaf.** For `q : S' ⟶ S`, the total presheaf of the restriction
of `P` to `Over S'` is the fibre product over `S` of `S'` and the total presheaf of `P`. -/
theorem isPullback_sigmaPresheafRestrict (q : S' ⟶ S) (P : (Over S)ᵒᵖ ⥤ Type v) :
    IsPullback (sigmaPresheafRestrict q P) (sigmaPresheafFst _) (sigmaPresheafFst P)
      (yoneda.map q) := by
  refine .of_forall_isPullback_app fun T ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext x
    rfl
  · rintro ⟨h, s⟩ ⟨h', s'⟩ ⟨h₁, h₂⟩
    obtain rfl : h = h' := h₂
    exact congrArg (Sigma.mk h)
      (sigma_mk_injective (β := fun k : T.unop ⟶ S ↦ P.obj (op (mk k))) h₁)
  · rintro ⟨k, s⟩ h w
    obtain rfl : k = h ≫ q := w
    exact ⟨⟨h, s⟩, rfl, rfl⟩

end CategoryTheory.Over
