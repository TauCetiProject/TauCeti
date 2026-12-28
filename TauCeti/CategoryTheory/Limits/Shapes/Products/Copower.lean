/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Parametrized
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# The copower as the left adjoint of an adjunction of two variables

For a category `C` with coproducts and products indexed by types in `Type w`, the copower
`(S, X) ↦ ∐ (fun _ : S ↦ X)`, Mathlib's `CategoryTheory.Limits.sigmaConst` read as a bifunctor
`Type w ⥤ C ⥤ C`, is left adjoint to the power `(S, Y) ↦ ∏ᶜ (fun _ : S ↦ Y)`:

* `CategoryTheory.Limits.sigmaConstFlipObjAdj S`: for a type `S`, the copower by `S` is left adjoint
  to the power `X ↦ ∏ᶜ (fun _ : S ↦ X)`;
* `CategoryTheory.Limits.sigmaConstFlipAdjunction₂`: these adjunctions, as a parametrized
  adjunction `sigmaConst.flip ⊣₂ piConst.flip` with the type as the parameter.

These express the natural bijection `(∐ (fun _ : S ↦ X) ⟶ Y) ≃ (X ⟶ ∏ᶜ (fun _ : S ↦ Y))`.

When `w = v` is the hom universe of `C`, coproducts alone also give the parametrized adjunction
`CategoryTheory.Limits.sigmaConstAdjunction₂ : sigmaConst ⊣₂ coyoneda`, with the object as the
parameter. It packages Mathlib's adjunctions `CategoryTheory.Limits.sigmaConstAdj X`, between the
copowers of `X` and the hom functor out of `X`, and expresses the natural bijection
`(∐ (fun _ : S ↦ X) ⟶ Y) ≃ (S ⟶ (X ⟶ Y))` for `S : Type v`. Together with the power, the copower
is then the left adjoint of an adjunction of two variables.
-/

public section

universe w v u

namespace CategoryTheory.Limits

open Opposite

variable {C : Type u} [Category.{v} C]

section

variable [HasCoproducts.{w} C] [HasProducts.{w} C]

/-- For a type `S`, the copower by `S`, sending `X` to `∐ (fun _ : S ↦ X)`, is left adjoint to the
power by `S`, sending `Y` to `∏ᶜ (fun _ : S ↦ Y)`. -/
noncomputable def sigmaConstFlipObjAdj (S : Type w) :
    (sigmaConst.flip : Type w ⥤ C ⥤ C).obj S ⊣ (piConst.flip : (Type w)ᵒᵖ ⥤ C ⥤ C).obj (op S) :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := Pi.lift fun s ↦ Sigma.ι (fun _ : S ↦ X) s ≫ f
          invFun g := Sigma.desc fun s ↦ g ≫ Pi.π (fun _ : S ↦ Y) s
          left_inv f := by cat_disch
          right_inv g := by cat_disch }
      homEquiv_naturality_left_symm := by cat_disch
      homEquiv_naturality_right := by cat_disch }

/-- The bijection of `sigmaConstFlipObjAdj S` sends `f` to the map into the power whose components
are the components of `f`. -/
lemma sigmaConstFlipObjAdj_homEquiv_apply (S : Type w) {X Y : C} (f : ∐ (fun _ : S ↦ X) ⟶ Y) :
    (sigmaConstFlipObjAdj S).homEquiv X Y f = Pi.lift fun s ↦ Sigma.ι (fun _ : S ↦ X) s ≫ f := by
  simp [sigmaConstFlipObjAdj]

/-- The inverse bijection of `sigmaConstFlipObjAdj S` sends `g` to the map out of the copower whose
components are the components of `g`. -/
lemma sigmaConstFlipObjAdj_homEquiv_symm_apply (S : Type w) {X Y : C}
    (g : X ⟶ ∏ᶜ (fun _ : S ↦ Y)) :
    ((sigmaConstFlipObjAdj S).homEquiv X Y).symm g =
      Sigma.desc fun s ↦ g ≫ Pi.π (fun _ : S ↦ Y) s := by
  simp [sigmaConstFlipObjAdj]

/-- The copower and the power by types form a parametrized adjunction
`sigmaConst.flip ⊣₂ piConst.flip`, with the type as the parameter. -/
noncomputable def sigmaConstFlipAdjunction₂ :
    (sigmaConst.flip : Type w ⥤ C ⥤ C) ⊣₂ (piConst.flip : (Type w)ᵒᵖ ⥤ C ⥤ C) where
  adj := sigmaConstFlipObjAdj
  unit_whiskerRight_map f := by
    ext X
    dsimp [sigmaConstFlipObjAdj]
    cat_disch

/-- At each type `S`, `sigmaConstFlipAdjunction₂` is the adjunction `sigmaConstFlipObjAdj S`. -/
@[simp]
lemma sigmaConstFlipAdjunction₂_adj (S : Type w) :
    sigmaConstFlipAdjunction₂.adj S = sigmaConstFlipObjAdj (C := C) S :=
  (rfl)

end

/-- The adjunctions `sigmaConstAdj X`, between the copowers of `X` and the hom functor out of `X`,
form a parametrized adjunction `sigmaConst ⊣₂ coyoneda`, with the object as the parameter. -/
noncomputable def sigmaConstAdjunction₂ [HasCoproducts.{v} C] :
    (sigmaConst : C ⥤ Type v ⥤ C) ⊣₂ coyoneda where
  adj X := sigmaConstAdj X
  unit_whiskerRight_map f := by
    ext S
    dsimp [sigmaConstAdj]
    cat_disch

/-- At each object `X`, `sigmaConstAdjunction₂` is the adjunction `sigmaConstAdj X`. -/
@[simp]
lemma sigmaConstAdjunction₂_adj [HasCoproducts.{v} C] (X : C) :
    sigmaConstAdjunction₂.adj X = sigmaConstAdj X :=
  (rfl)

end CategoryTheory.Limits
