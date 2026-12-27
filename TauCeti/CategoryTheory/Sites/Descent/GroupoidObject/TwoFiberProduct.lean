/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Cocone

import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct

/-!
# The arrows of a groupoid object as a 2-fibre product

Let `G = (X, R, s, t, e, c, i)` be a groupoid object in presheaves of sets on a category `C` and
`ψ : (X, R) ⟶ H` a strong transformation from its pseudofunctor. The source, the target and the
tautological arrow define a comparison `R ⟶ X ×_H X`. It is fibrewise an equivalence if `ψ` has
fully faithful components: then an isomorphism between the images of `x` and `y` in `H` is an arrow
from `x` to `y`. For the projection to the quotient stack this is Stacks, Lemma 78.22.2 (04M9).
For the identity of `(X, R)` it follows that `R` is a sheaf if `X` is one and `(X, R)` is a prestack.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.toTwoFiberProduct ψ`: the comparison `R ⟶ X ×_H X`.
* `TauCeti.CategoryTheory.GroupoidObject.isEquivalence_toTwoFiberProduct_app`: it is fibrewise an
  equivalence if the components of `ψ` are fully faithful.
* `TauCeti.CategoryTheory.GroupoidObject.isSheaf_R`: if the pseudofunctor of `G` is a prestack and
  `X` is a sheaf, then `R` is a sheaf.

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
under `ψ`.

The body is exposed so that the components of the image of an arrow can be stated
(`toTwoFiberProduct_obj_fst`, `toTwoFiberProduct_obj_snd`, `toTwoFiberProduct_obj_iso_hom`). -/
@[expose] def toTwoFiberProduct :
    ofPresheaf.{w'} G.R ⟶ twoFiberProduct (ofObjects G ≫ ψ) (ofObjects G ≫ ψ) :=
  twoFiberProduct.lift _ _ (ofPresheafMap G.s) (ofPresheafMap G.t) (Cocone.whiskerArrowIso ψ)

/-- The definition of `toTwoFiberProduct`. -/
lemma toTwoFiberProduct_def :
    toTwoFiberProduct ψ = twoFiberProduct.lift _ _ (ofPresheafMap G.s) (ofPresheafMap G.t)
      (Cocone.whiskerArrowIso ψ) :=
  (rfl)

variable (a : LocallyDiscrete Cᵒᵖ)

/-- The first component of the image of an arrow `r` is its source. -/
@[simp]
lemma toTwoFiberProduct_obj_fst (r : G.R.obj a.as) :
    (((toTwoFiberProduct ψ).app a).toFunctor.obj ((ofPresheaf.objEquiv a.as).symm r)).fst =
      ((ofPresheafMap.{w'} G.s).app a).toFunctor.obj ((ofPresheaf.objEquiv a.as).symm r) :=
  (rfl)

/-- The second component of the image of an arrow `r` is its target. -/
@[simp]
lemma toTwoFiberProduct_obj_snd (r : G.R.obj a.as) :
    (((toTwoFiberProduct ψ).app a).toFunctor.obj ((ofPresheaf.objEquiv a.as).symm r)).snd =
      ((ofPresheafMap.{w'} G.t).app a).toFunctor.obj ((ofPresheaf.objEquiv a.as).symm r) :=
  (rfl)

/-- The identification carried by the image of an arrow `r` is the image of `r` under `ψ`. -/
@[simp]
lemma toTwoFiberProduct_obj_iso_hom (r : G.R.obj a.as) :
    (((toTwoFiberProduct ψ).app a).toFunctor.obj ((ofPresheaf.objEquiv a.as).symm r)).iso.hom =
      (ψ.app a).toFunctor.map (arrowObjIso r).hom :=
  (StrongTrans.cellApp_def _ r).symm.trans (Cocone.cellApp_whiskerArrowIso_hom ψ r)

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
    -- The compatibility `φ.w` of `φ` with the identifications of its source and target, which
    -- are the images of the arrows `r` and `r'` under `ψ` (`toTwoFiberProduct_obj_iso_hom`). The
    -- goal is only type-correct up to unfolding the fibres of `X ×_H X`, so the steps are
    -- composed as terms rather than with `rw`.
    have key : (ψ.app a).toFunctor.map ((ofObjectsFunctor G a).map φ.fst ≫
          (arrowObjIso (ofPresheaf.objEquiv a.as r')).hom) =
        (ψ.app a).toFunctor.map ((arrowObjIso (ofPresheaf.objEquiv a.as r)).hom ≫
          (ofObjectsFunctor G a).map φ.snd) :=
      ((ψ.app a).toFunctor.map_comp _ _).trans <|
        (congrArg (_ ≫ ·) (toTwoFiberProduct_obj_iso_hom ψ a _).symm).trans <| φ.w.trans <|
          (congrArg (· ≫ _) (toTwoFiberProduct_obj_iso_hom ψ a _)).trans
            ((ψ.app a).toFunctor.map_comp _ _).symm
    have h := congrArg Fiber.Hom.arr ((ψ.app a).toFunctor.map_injective key)
    exact (arrowObjIso_hom_arr _).symm.trans <|
      ((toPseudofunctor_comp_arr_of_left _ (ofObjectsFunctor_map_arr _)).symm.trans
        (h.trans (toPseudofunctor_comp_arr_of_right _ (ofObjectsFunctor_map_arr _)))).symm.trans
          (arrowObjIso_hom_arr _)

/-- The comparison `R ⟶ X ×_H X` is essentially surjective on fibres if `ψ` is full. -/
lemma essSurj_toTwoFiberProduct_app [(ψ.app a).toFunctor.Full] :
    ((toTwoFiberProduct ψ).app a).toFunctor.EssSurj where
  mem_essImage z := by
    let φ : (⟨ofPresheaf.objEquiv a.as z.fst⟩ : (toPseudofunctor.{w'} G).obj a) ⟶
        ⟨ofPresheaf.objEquiv a.as z.snd⟩ :=
      (ψ.app a).toFunctor.preimage z.iso.hom
    let f : (ofPresheaf.objEquiv.{w'} a.as).symm (G.s.app a.as φ.arr) ≅ z.fst :=
      ofPresheaf.isoMk (X := a.as) φ.s_arr
    let g : (ofPresheaf.objEquiv.{w'} a.as).symm (G.t.app a.as φ.arr) ≅ z.snd :=
      ofPresheaf.isoMk (X := a.as) φ.t_arr
    refine ⟨(ofPresheaf.objEquiv a.as).symm φ.arr,
      ⟨Limits.CategoricalPullback.mkIso f g ?_⟩⟩
    have h : (ofObjectsFunctor G a).map f.hom ≫ φ =
        (arrowObjIso φ.arr).hom ≫ (ofObjectsFunctor G a).map g.hom :=
      Fiber.hom_ext ((toPseudofunctor_comp_arr_of_left _ (ofObjectsFunctor_map_arr _)).trans
        ((arrowObjIso_hom_arr φ.arr).symm.trans (toPseudofunctor_comp_arr_of_right
          (arrowObjIso φ.arr).hom (ofObjectsFunctor_map_arr g.hom)).symm))
    have hφ : (ψ.app a).toFunctor.map φ = z.iso.hom := (ψ.app a).toFunctor.map_preimage _
    -- Apply `ψ` to `h`; the image of the arrow `φ.arr` is the identification carried by its image
    -- in `X ×_H X` (`toTwoFiberProduct_obj_iso_hom`).
    exact (congrArg (_ ≫ ·) hφ.symm).trans <| ((ψ.app a).toFunctor.map_comp _ _).symm.trans <|
      (congrArg (ψ.app a).toFunctor.map h).trans <| ((ψ.app a).toFunctor.map_comp _ _).trans
        (congrArg (· ≫ _) (toTwoFiberProduct_obj_iso_hom ψ a _).symm)

/-- **The arrows are the 2-fibre product of the objects**: the comparison `R ⟶ X ×_H X` is an
equivalence on fibres if `ψ` is fully faithful. -/
theorem isEquivalence_toTwoFiberProduct_app [(ψ.app a).toFunctor.Full]
    [(ψ.app a).toFunctor.Faithful] : ((toTwoFiberProduct ψ).app a).toFunctor.IsEquivalence where
  faithful := inferInstance
  full := full_toTwoFiberProduct_app ψ a
  essSurj := essSurj_toTwoFiberProduct_app ψ a

/-- **The presheaf of arrows is a sheaf** if the presheaf of objects is a sheaf and the
pseudofunctor of `G` is a prestack. The converse for the prestack condition is
`TauCeti.CategoryTheory.GroupoidObject.isPrestack_toPseudofunctor`. -/
theorem isSheaf_R {J : GrothendieckTopology C} [(toPseudofunctor.{w'} G).IsPrestack J]
    (hX : Presieve.IsSheaf J G.X) : Presieve.IsSheaf J G.R := by
  -- The presheaf of arrows is the 2-fibre product of `X` with itself over `(X, R)`, which is a
  -- stack.
  have : (ofPresheaf.{w'} G.X).IsStack J := (isStack_ofPresheaf_iff _ J).2 hX
  exact (isStack_ofPresheaf_iff.{w'} _ J).1 ((isStack_iff_of_isEquivalence
    (toTwoFiberProduct (𝟙 (toPseudofunctor.{w'} G)))
    fun U ↦ isEquivalence_toTwoFiberProduct_app (𝟙 _) (.mk (op U))).2 inferInstance)

end TauCeti.CategoryTheory.GroupoidObject
