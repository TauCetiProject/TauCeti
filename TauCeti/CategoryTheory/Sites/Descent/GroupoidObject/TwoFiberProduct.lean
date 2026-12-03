/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Cocone

/-!
# The arrows of a groupoid object as a 2-fibre product

Let `G = (X, R, s, t, e, c, i)` be a groupoid object in presheaves of sets on a category `C` and
`ψ : (X, R) ⟶ H` a strong transformation from its pseudofunctor. The source, the target and the
tautological arrow define a comparison `R ⟶ X ×_H X`. It is fibrewise an equivalence if `ψ` has
fully faithful components: then an isomorphism between the images of `x` and `y` in `H` is an arrow
from `x` to `y`. For the projection to the quotient stack this is Stacks, Lemma 78.22.2 (04M9).

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.toTwoFiberProduct ψ`: the comparison `R ⟶ X ×_H X`.
* `TauCeti.CategoryTheory.GroupoidObject.isEquivalence_toTwoFiberProduct_app`: it is fibrewise an
  equivalence if the components of `ψ` are fully faithful.

## References

* [Stacks Project, Lemma 78.22.2](https://stacks.math.columbia.edu/tag/04M9)
-/

public noncomputable section

universe w' w v u

open CategoryTheory Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans
open TauCeti.Stack

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] {G : GroupoidObject.{w} C}
  {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w w'}} (ψ : toPseudofunctor.{w'} G ⟶ H)

/-- The comparison `R ⟶ X ×_H X` sending an arrow `r` to its source, its target and the image of `r`
under `ψ`. -/
def toTwoFiberProduct :
    ofPresheaf.{w'} G.R ⟶ twoFiberProduct (ofObjects G ≫ ψ) (ofObjects G ≫ ψ) :=
  twoFiberProduct.lift _ _ (ofPresheafMap G.s) (ofPresheafMap G.t) (Cocone.whiskerArrowIso ψ)

/-- The definition of `toTwoFiberProduct`, whose body is not exposed. -/
lemma toTwoFiberProduct_def :
    toTwoFiberProduct ψ = twoFiberProduct.lift _ _ (ofPresheafMap G.s) (ofPresheafMap G.t)
      (Cocone.whiskerArrowIso ψ) :=
  (rfl)

variable (a : LocallyDiscrete Cᵒᵖ)

instance faithful_toTwoFiberProduct_app : ((toTwoFiberProduct ψ).app a).toFunctor.Faithful :=
  ⟨fun _ ↦ Subsingleton.elim _ _⟩

/-- The comparison `R ⟶ X ×_H X` is full on fibres if `ψ` is faithful. -/
lemma full_toTwoFiberProduct_app [(ψ.app a).toFunctor.Faithful] :
    ((toTwoFiberProduct ψ).app a).toFunctor.Full where
  map_surjective {r r'} φ := by
    suffices h : ofPresheaf.objEquiv a.as r = ofPresheaf.objEquiv a.as r' from
      ⟨ofPresheaf.homMk (X := a.as) h, by
        apply Limits.CategoricalPullback.hom_ext
        · exact Subsingleton.elim (α := (((ofPresheafMap.{w'} G.s).app a).toFunctor.obj r ⟶ _)) _ _
        · exact Subsingleton.elim (α := (((ofPresheafMap.{w'} G.t).app a).toFunctor.obj r ⟶ _)) _ _⟩
    have key : (ψ.app a).toFunctor.map ((ofObjectsFunctor G a).map φ.fst ≫
          (arrowObjIso (ofPresheaf.objEquiv a.as r')).hom) =
        (ψ.app a).toFunctor.map ((arrowObjIso (ofPresheaf.objEquiv a.as r)).hom ≫
          (ofObjectsFunctor G a).map φ.snd) :=
      ((ψ.app a).toFunctor.map_comp _ _).trans <|
        (congrArg (_ ≫ ·) (Cocone.cellApp_whiskerArrowIso_hom ψ _).symm).trans <| φ.w.trans <|
          (congrArg (· ≫ _) (Cocone.cellApp_whiskerArrowIso_hom ψ _)).trans
            ((ψ.app a).toFunctor.map_comp _ _).symm
    have h := congrArg Fiber.Hom.arr ((ψ.app a).toFunctor.map_injective key)
    exact ((toPseudofunctor_comp_arr_of_left _ (ofObjectsFunctor_map_arr _)).symm.trans
      (h.trans (toPseudofunctor_comp_arr_of_right _ (ofObjectsFunctor_map_arr _)))).symm

/-- The comparison `R ⟶ X ×_H X` is essentially surjective on fibres if `ψ` is fully faithful. -/
lemma essSurj_toTwoFiberProduct_app [(ψ.app a).toFunctor.Full] [(ψ.app a).toFunctor.Faithful] :
    ((toTwoFiberProduct ψ).app a).toFunctor.EssSurj where
  mem_essImage z := by
    let φ := (ψ.app a).toFunctor.preimageIso (X := ⟨ofPresheaf.objEquiv a.as z.fst⟩)
      (Y := ⟨ofPresheaf.objEquiv a.as z.snd⟩) z.iso
    let f : (ofPresheaf.objEquiv.{w'} a.as).symm (G.s.app a.as φ.hom.arr) ≅ z.fst :=
      ofPresheaf.isoMk (X := a.as) φ.hom.s_arr
    let g : (ofPresheaf.objEquiv.{w'} a.as).symm (G.t.app a.as φ.hom.arr) ≅ z.snd :=
      ofPresheaf.isoMk (X := a.as) φ.hom.t_arr
    refine ⟨(ofPresheaf.objEquiv a.as).symm φ.hom.arr,
      ⟨Limits.CategoricalPullback.mkIso f g ?_⟩⟩
    have h : (ofObjectsFunctor G a).map f.hom ≫ φ.hom =
        (arrowObjIso φ.hom.arr).hom ≫ (ofObjectsFunctor G a).map g.hom :=
      Fiber.hom_ext ((toPseudofunctor_comp_arr_of_left _ (ofObjectsFunctor_map_arr _)).trans
        (toPseudofunctor_comp_arr_of_right (arrowObjIso φ.hom.arr).hom
          (ofObjectsFunctor_map_arr g.hom)).symm)
    have hφ : (ψ.app a).toFunctor.map φ.hom = z.iso.hom := (ψ.app a).toFunctor.map_preimage _
    exact (congrArg (_ ≫ ·) hφ.symm).trans <| ((ψ.app a).toFunctor.map_comp _ _).symm.trans <|
      (congrArg (ψ.app a).toFunctor.map h).trans <| ((ψ.app a).toFunctor.map_comp _ _).trans
        (congrArg (· ≫ _) (Cocone.cellApp_whiskerArrowIso_hom ψ _).symm)

/-- **The arrows are the 2-fibre product of the objects**: the comparison `R ⟶ X ×_H X` is an
equivalence on fibres if `ψ` is fully faithful. -/
theorem isEquivalence_toTwoFiberProduct_app [(ψ.app a).toFunctor.Full]
    [(ψ.app a).toFunctor.Faithful] : ((toTwoFiberProduct ψ).app a).toFunctor.IsEquivalence where
  faithful := inferInstance
  full := full_toTwoFiberProduct_app ψ a
  essSurj := essSurj_toTwoFiberProduct_app ψ a

end TauCeti.CategoryTheory.GroupoidObject
