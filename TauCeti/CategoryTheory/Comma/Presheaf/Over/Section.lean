/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Yoneda

/-!
# The Yoneda lemma for presheaves over a presheaf

Let `A` be a presheaf of types on `C`. A section `a` of `A` over `U` makes the presheaf represented
by `U` an object `CategoryTheory.Over.yonedaMk a` over `A`. For a presheaf `Z` over `A`, the
morphisms over `A` from `yonedaMk a` to `Z` are the sections of `Z` over `U` which lie over `a`.

## Main definitions

* `CategoryTheory.Over.yonedaMk a`: the representable presheaf over `A` given by a section `a`.
* `CategoryTheory.Over.yonedaMkEquiv a Z`: the bijection between morphisms `yonedaMk a ⟶ Z` and
  sections of `Z` over `a`. It is natural in `Z` (`CategoryTheory.Over.yonedaMkEquiv_comp`) and in
  `U` (`CategoryTheory.Over.yonedaMkEquiv_map_comp`).
-/

public section

universe w v u

open Opposite

namespace CategoryTheory.Over

/-- A morphism of functors to types over `F` preserves the image of an element in `F`. -/
lemma hom_app_left_app {J : Type*} [Category* J] {F : J ⥤ Type w} {Z W : Over F} (k : Z ⟶ W) {j : J}
    (z : Z.left.obj j) : W.hom.app j (k.left.app j z) = Z.hom.app j z :=
  congr($(Over.w k).app j z)

variable {C : Type u} [Category.{v} C] {A : Cᵒᵖ ⥤ Type v} {U V : Cᵒᵖ} {Z W : Over A}

/-- The presheaf represented by `U`, as a presheaf over `A` by the section `a` of `A` over `U`. -/
abbrev yonedaMk (a : A.obj U) : Over A :=
  Over.mk (yonedaEquiv.symm a : yoneda.obj U.unop ⟶ A)

/-- The morphism of representable presheaves over `A` induced by a morphism of `C`. -/
def yonedaMkMap (φ : U ⟶ V) (a : A.obj U) : yonedaMk (A.map φ a) ⟶ yonedaMk a :=
  Over.homMk (yoneda.map φ.unop) (yonedaEquiv_symm_map φ a).symm

@[simp]
lemma yonedaMkMap_left (φ : U ⟶ V) (a : A.obj U) : (yonedaMkMap φ a).left = yoneda.map φ.unop :=
  (rfl)

/-- **The Yoneda lemma over a presheaf `A`**: the morphisms over `A` from the presheaf represented
by `U`, with structure morphism given by the section `a` of `A`, to `Z` are the sections of `Z` over
`U` whose image in `A` is `a`. -/
def yonedaMkEquiv (a : A.obj U) (Z : Over A) :
    (yonedaMk a ⟶ Z) ≃ {z : Z.left.obj U // Z.hom.app U z = a} where
  toFun f := ⟨yonedaEquiv f.left, (yonedaEquiv_comp f.left Z.hom).symm.trans
    ((congrArg yonedaEquiv (Over.w f)).trans (yonedaEquiv.apply_symm_apply a))⟩
  invFun z := Over.homMk (yonedaEquiv.symm z.val)
    ((yonedaEquiv_symm_naturality_right _ _ _).trans (congrArg yonedaEquiv.symm z.property))
  left_inv f := Over.OverMorphism.ext (yonedaEquiv.symm_apply_apply f.left)
  right_inv z := Subtype.ext (yonedaEquiv.apply_symm_apply z.val)

/-- The section given by a morphism over `A` is the one given by the Yoneda lemma. -/
lemma yonedaMkEquiv_apply_coe (a : A.obj U) (f : yonedaMk a ⟶ Z) :
    (yonedaMkEquiv a Z f).val = yonedaEquiv f.left :=
  (rfl)

/-- The morphism over `A` given by a section is the one given by the Yoneda lemma. -/
@[simp]
lemma yonedaMkEquiv_symm_apply_left (a : A.obj U) (z : {z : Z.left.obj U // Z.hom.app U z = a}) :
    ((yonedaMkEquiv a Z).symm z).left = yonedaEquiv.symm z.val :=
  (rfl)

/-- Naturality of `yonedaMkEquiv` in the presheaf over `A`. -/
lemma yonedaMkEquiv_comp {a : A.obj U} (f : yonedaMk a ⟶ Z) (k : Z ⟶ W) :
    (yonedaMkEquiv a W (f ≫ k)).val = k.left.app U (yonedaMkEquiv a Z f).val :=
  yonedaEquiv_comp _ _

/-- Naturality of the inverse of `yonedaMkEquiv` in the presheaf over `A`. -/
lemma yonedaMkEquiv_symm_comp {a : A.obj U} (z : {z : Z.left.obj U // Z.hom.app U z = a})
    (k : Z ⟶ W) : (yonedaMkEquiv a Z).symm z ≫ k =
      (yonedaMkEquiv a W).symm ⟨k.left.app U z.val, (hom_app_left_app k _).trans z.property⟩ :=
  (yonedaMkEquiv a W).injective <| Subtype.ext <| by
    rw [yonedaMkEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Naturality of `yonedaMkEquiv` in the object of `C`. -/
lemma yonedaMkEquiv_map_comp (φ : U ⟶ V) {a : A.obj U} (f : yonedaMk a ⟶ Z) :
    (yonedaMkEquiv (A.map φ a) Z (yonedaMkMap φ a ≫ f)).val =
      Z.left.map φ (yonedaMkEquiv a Z f).val :=
  (yonedaEquiv_naturality' _ _).symm

/-- Naturality of the inverse of `yonedaMkEquiv` in the object of `C`. -/
lemma yonedaMkMap_comp_symm (φ : U ⟶ V) {a : A.obj U}
    (z : {z : Z.left.obj U // Z.hom.app U z = a}) :
    yonedaMkMap φ a ≫ (yonedaMkEquiv a Z).symm z = (yonedaMkEquiv (A.map φ a) Z).symm
      ⟨Z.left.map φ z.val, by rw [NatTrans.naturality_apply, z.property]⟩ :=
  (yonedaMkEquiv _ Z).injective <| Subtype.ext <| by
    rw [yonedaMkEquiv_map_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end CategoryTheory.Over
