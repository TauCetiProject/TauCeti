/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Discrete.StrongTrans

import TauCeti.CategoryTheory.Bicategory.Adjunction.Precomp
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

/-!
# Evaluation at the universal section of a representable presheaf

Let `P` be a presheaf of sets on `C` represented by an object `U`, and let `x₀` be its universal
section over `U`. For a pseudofunctor `H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat`, evaluation at `x₀` is an
equivalence from the category of strong transformations from the discrete pseudofunctor of `P` to
`H`, with modifications as morphisms, to the fibre `H(U)`. For `P = yoneda.obj U` this is the
2-Yoneda lemma `CategoryTheory.Pseudofunctor.yonedaEquiv`. The form given here applies to presheaves
which are representable without being equal to a presheaf `yoneda.obj U`, such as the presheaves of
objects and of arrows of the groupoid of a group action.

## Main declarations

* `CategoryTheory.Pseudofunctor.StrongTrans.evaluation H x`: evaluation at a section `x`.
* `CategoryTheory.Pseudofunctor.StrongTrans.isEquivalence_evaluation`: evaluation at the universal
  section of a representable presheaf is an equivalence.
* `CategoryTheory.Pseudofunctor.StrongTrans.restrictIso`: the value of a strong transformation at
  the restriction of a section is the restriction of its value.

## References

* [Stacks Project, Lemma 004B](https://stacks.math.columbia.edu/tag/004B)
-/

public section

universe w' w v u

open CategoryTheory Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]

/-- Evaluation at a section `x` of a presheaf `P`, as a functor on the category of strong
transformations from the discrete pseudofunctor of `P` to `H`: it sends `h` to its value
`objApp h x`, and a modification to its component at `x`. -/
@[expose, simps]
def evaluation {P : Cᵒᵖ ⥤ Type w} (H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w w'})
    {a : LocallyDiscrete Cᵒᵖ} (x : P.obj a.as) : (ofPresheaf.{w'} P ⟶ H) ⥤ H.obj a where
  obj h := objApp h x
  map m := modApp m x

variable {P : Cᵒᵖ ⥤ Type v} {U : C} (H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w'})

/-- **The 2-Yoneda lemma for representable presheaves** (Stacks, Lemma 004B): if `U` represents
`P`, evaluation at the universal section of `P` over `U` is an equivalence from the category of
strong transformations from the discrete pseudofunctor of `P` to `H`, to the fibre `H(U)`. -/
theorem isEquivalence_evaluation (hP : P.RepresentableBy U) :
    (evaluation.{w'} H (a := .mk (op U)) (hP.homEquiv (𝟙 U))).IsEquivalence := by
  let i := ofPresheafMap.{w'} hP.toIso.hom
  have (T : LocallyDiscrete Cᵒᵖ) : (i.app T).toFunctor.IsEquivalence :=
    (isEquivalence_ofPresheafMap_app_iff _ T).2 ((hP.toIso.app T.as).toEquiv.bijective)
  have : (precomp H i).IsEquivalence := i.equivalenceOfIsEquivalence.isEquivalence_precomp H
  exact inferInstanceAs (precomp H i ⋙ (yonedaEquiv H U).functor).IsEquivalence

section RestrictIso

variable {H} (hP : P.RepresentableBy U) (h : ofPresheaf.{w'} P ⟶ H) {T T' : C}

omit H in
/-- If `U` represents `P`, the section of `P` given by `f : T ⟶ U` is the restriction along `f` of
the universal section, with `f` regarded as a `1`-morphism of `LocallyDiscrete Cᵒᵖ`. -/
lemma homEquiv_eq_map_toLoc (f : T ⟶ U) :
    hP.homEquiv f = P.map f.op.toLoc.as (hP.homEquiv (𝟙 U)) :=
  hP.homEquiv_eq f

/-- If `U` represents `P`, the value of a strong transformation `h` at the section of `P` given by
`f : T ⟶ U` is the restriction along `f` of its value at the universal section. -/
noncomputable def restrictIso (f : T ⟶ U) :
    objApp h (a := .mk (op T)) (hP.homEquiv f) ≅
      (H.map f.op.toLoc).toFunctor.obj (objApp h (a := .mk (op U)) (hP.homEquiv (𝟙 U))) :=
  objAppMapIso h (a := .mk (op T)) (homEquiv_eq_map_toLoc hP f) ≪≫
    objAppIso h f.op.toLoc (hP.homEquiv (𝟙 U))

/-- The isomorphism `restrictIso` identifies the section given by `f` with a restriction, and then
compares with restriction. -/
lemma restrictIso_hom (f : T ⟶ U) :
    (restrictIso hP h f).hom = objAppMap h (a := .mk (op T)) (homEquiv_eq_map_toLoc hP f) ≫
      (objAppIso h f.op.toLoc (hP.homEquiv (𝟙 U))).hom :=
  (rfl)

/-- The isomorphisms `restrictIso` are natural for modifications. -/
@[reassoc]
lemma modApp_comp_restrictIso_hom {h h' : ofPresheaf.{w'} P ⟶ H} (m : h ⟶ h') (f : T ⟶ U) :
    modApp m (a := .mk (op T)) (hP.homEquiv f) ≫ (restrictIso hP h' f).hom =
      (restrictIso hP h f).hom ≫
        (H.map f.op.toLoc).toFunctor.map (modApp m (a := .mk (op U)) (hP.homEquiv (𝟙 U))) := by
  rw [restrictIso_hom, restrictIso_hom, modApp_comp_objAppMap_assoc, Category.assoc,
    modApp_comp_objAppIso_hom]

/-- The isomorphisms `restrictIso` are compatible with composition: the comparison along
`gf = g ≫ f` is the comparison of `h` with restriction along `g`, followed by the restriction along
`g` of the comparison along `f`. -/
@[reassoc]
lemma restrictIso_hom_comp_mapComp' (f : T ⟶ U) (g : T' ⟶ T) (gf : T' ⟶ U)
    (hgf : f.op.toLoc ≫ g.op.toLoc = gf.op.toLoc)
    (p : hP.homEquiv gf = P.map g.op.toLoc.as (hP.homEquiv f)) :
    (restrictIso hP h gf).hom ≫ (H.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
        hgf).hom.toNatTrans.app (objApp h (a := .mk (op U)) (hP.homEquiv (𝟙 U))) =
      objAppMap h (a := .mk (op T')) p ≫ (objAppIso h g.op.toLoc (hP.homEquiv f)).hom ≫
        (H.map g.op.toLoc).toFunctor.map (restrictIso hP h f).hom := by
  obtain rfl : g ≫ f = gf := congrArg (fun k ↦ k.as.unop) hgf
  rw [restrictIso_hom, restrictIso_hom, Functor.map_comp, ← objAppMap_comp_objAppIso_hom_assoc,
    objAppMap_trans_assoc, Category.assoc]
  have q : P.map (f.op.toLoc ≫ g.op.toLoc).as (hP.homEquiv (𝟙 U)) =
      P.map g.op.toLoc.as (P.map f.op.toLoc.as (hP.homEquiv (𝟙 U))) :=
    (homEquiv_eq_map_toLoc hP (g ≫ f)).symm.trans
      (p.trans (congrArg (P.map g.op.toLoc.as) (homEquiv_eq_map_toLoc hP f)))
  have key := objAppIso_comp_hom_comp_mapComp h f.op.toLoc g.op.toLoc (hP.homEquiv (𝟙 U)) q
  rw [← mapComp'_eq_mapComp] at key
  refine (congrArg (_ ≫ ·) key).trans ?_
  exact objAppMap_trans_assoc h _ q _

end RestrictIso

end CategoryTheory.Pseudofunctor.StrongTrans
