/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Yoneda
public import TauCeti.CategoryTheory.Sites.Over.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import TauCeti.CategoryTheory.Sites.Over.Sigma.Basic

/-!
# Total presheaves of representable presheaves

Let `P` be a presheaf of types on the slice category `Over S`, and `sigmaPresheaf P` its total
presheaf `T ↦ Σ (h : T ⟶ S), P (T, h)` on the ambient category. If `P` is represented by an object
`Y` over `S`, then `sigmaPresheaf P` is represented by the underlying object of `Y`
(`CategoryTheory.Functor.RepresentableBy.sigmaPresheafIsoYoneda`), compatibly with morphisms of
presheaves. For every presheaf `P'` on `Over S`, the total presheaf of `P × P'` is the fibre product
over `S` of those of `P` and `P'`, so its projection to that of `P'` is a base change of `Y ⟶ S`.

## Main declarations

* `CategoryTheory.Functor.RepresentableBy.sigmaPresheafIsoYoneda`: the total presheaf
  of a presheaf represented by `Y` is represented by `Y.left`.
* `CategoryTheory.Functor.RepresentableBy.sigmaPresheafMap_comp_sigmaPresheafIsoYoneda_hom`:
  under these isomorphisms, the morphism of total presheaves induced by `φ : P ⟶ Q` is the morphism
  of representing objects corresponding to `φ`.
* `CategoryTheory.Functor.RepresentableBy.presheaf_sigmaPresheafMap_prod_snd`: the projection from
  the total presheaf of `P × P'` to that of `P'` has the properties of `Y ⟶ S`.
-/

public section

universe v u

open CategoryTheory Limits Opposite

namespace CategoryTheory

open Over

variable {C : Type u} [Category.{v} C] {S : C}

namespace Functor.RepresentableBy

variable {P Q : (Over S)ᵒᵖ ⥤ Type v}

/-- The section of a represented presheaf given by a morphism `f : T ⟶ Y.left`, together with the
structure morphism `h` of `T` for which `f` lies over `S`. -/
private lemma mk_homEquiv_homMk {Y : Over S} (e : P.RepresentableBy Y) {T : C} {h : T ⟶ S}
    {f : T ⟶ Y.left} (w : f ≫ Y.hom = h) :
    (⟨f ≫ Y.hom, e.homEquiv (homMk f : Over.mk (f ≫ Y.hom) ⟶ Y)⟩ :
        Σ k : T ⟶ S, P.obj (op (Over.mk k))) =
      ⟨h, e.homEquiv (homMk f w : Over.mk h ⟶ Y)⟩ := by
  subst w
  rfl

/-- If a presheaf `P` on `Over S` is represented by `Y`, its total presheaf
`T ↦ Σ (h : T ⟶ S), P (T, h)` is represented by `Y.left`: a morphism `f : T ⟶ Y.left` corresponds to
the pair of `f ≫ Y.hom` and the section of `P` given by `f`, viewed as a morphism over `S`. -/
def sigmaPresheafIsoYoneda {Y : Over S} (e : P.RepresentableBy Y) :
    sigmaPresheaf P ≅ yoneda.obj Y.left :=
  NatIso.ofComponents (fun T ↦ Equiv.toIso
    { toFun x := (e.homEquiv.symm x.2).left
      invFun f := ⟨f ≫ Y.hom, e.homEquiv (homMk f : Over.mk (f ≫ Y.hom) ⟶ Y)⟩
      left_inv x := by
        obtain ⟨h, x⟩ := x
        refine (mk_homEquiv_homMk e (Over.w (e.homEquiv.symm x))).trans ?_
        exact sigmaPresheaf_mk_inj.2 (e.homEquiv.apply_symm_apply x)
      right_inv f := congrArg CommaMorphism.left (Equiv.symm_apply_apply _ _) })
    (fun {T T'} g ↦ by
      ext x
      exact (congrArg CommaMorphism.left (e.comp_homEquiv_symm x.2
        (homMk g.unop rfl : Over.mk (g.unop ≫ x.1) ⟶ Over.mk x.1))).symm)

/-- The isomorphism `sigmaPresheafIsoYoneda e` sends a pair of `h : T ⟶ S` and a section of `P` over
`(T, h)` to the morphism to `Y` corresponding to the section. -/
@[simp]
lemma sigmaPresheafIsoYoneda_hom_app_apply {Y : Over S} (e : P.RepresentableBy Y) (T : Cᵒᵖ)
    (x : (sigmaPresheaf P).obj T) :
    e.sigmaPresheafIsoYoneda.hom.app T x = (e.homEquiv.symm x.2).left :=
  (rfl)

/-- The inverse of `sigmaPresheafIsoYoneda e` sends a morphism `f : T ⟶ Y.left` to the pair of
`f ≫ Y.hom` and the section of `P` over it corresponding to `f`. -/
@[simp]
lemma sigmaPresheafIsoYoneda_inv_app_apply {Y : Over S} (e : P.RepresentableBy Y) (T : Cᵒᵖ)
    (f : T.unop ⟶ Y.left) :
    e.sigmaPresheafIsoYoneda.inv.app T f =
      ⟨f ≫ Y.hom, e.homEquiv (homMk f : Over.mk (f ≫ Y.hom) ⟶ Y)⟩ :=
  (rfl)

/-- The isomorphisms `sigmaPresheafIsoYoneda` are natural: the morphism of total presheaves induced
by `φ : P ⟶ Q` corresponds to the morphism of representing objects given by `φ`. -/
@[reassoc]
lemma sigmaPresheafMap_comp_sigmaPresheafIsoYoneda_hom {Y Z : Over S} (e : P.RepresentableBy Y)
    (e' : Q.RepresentableBy Z) (φ : P ⟶ Q) :
    sigmaPresheafMap φ ≫ e'.sigmaPresheafIsoYoneda.hom =
      e.sigmaPresheafIsoYoneda.hom ≫
        yoneda.map (e'.homEquiv.symm (φ.app _ (e.homEquiv (𝟙 Y)))).left := by
  ext T ⟨h, x⟩
  have key : e'.homEquiv.symm (φ.app _ x) =
      e.homEquiv.symm x ≫ e'.homEquiv.symm (φ.app _ (e.homEquiv (𝟙 Y))) := by
    rw [e'.comp_homEquiv_symm, ← NatTrans.naturality_apply, ← e.homEquiv_comp, Category.comp_id,
      Equiv.apply_symm_apply]
  exact (congrArg (e'.sigmaPresheafIsoYoneda.hom.app T)
    (sigmaPresheafMap_app_apply φ T ⟨h, x⟩)).trans (congrArg CommaMorphism.left key)

/-- **Projections from products with a representable presheaf.** Let `P` and `P'` be presheaves on
`Over S`, with `P` represented by `Y`. If the structure morphism of `Y` has a property `R` which is
stable under base change, then the morphism from the total presheaf of `P × P'` to that of `P'` is
representable by morphisms with `R`. -/
theorem presheaf_sigmaPresheafMap_prod_snd [HasPullbacks C] {R : MorphismProperty C}
    [R.IsStableUnderBaseChange] {Y : Over S} (e : P.RepresentableBy Y) (hY : R Y.hom)
    (P' : (Over S)ᵒᵖ ⥤ Type v) :
    R.presheaf (sigmaPresheafMap (FunctorToTypes.prod.snd (F := P) (G := P'))) := by
  -- The presheaf `T ↦ (T ⟶ S)` is terminal on `Over S`.
  let t : IsTerminal (yoneda.obj (Over.mk (𝟙 S))) := mkIdTerminal.isTerminalObj yoneda _
  have hsq : IsPullback (FunctorToTypes.prod.fst (F := P) (G := P')) FunctorToTypes.prod.snd
      (t.from _) (t.from _) :=
    .of_is_product (FunctorToTypes.binaryProductLimit P P') t
  -- The structure morphism of `Y` is the only morphism over `S` from `Y` to `S`.
  have h (f : Y ⟶ Over.mk (𝟙 S)) : R f.left := by
    rwa [show f.left = Y.hom from (Category.comp_id _).symm.trans (Over.w f)]
  have hP : R.presheaf (sigmaPresheafMap (t.from P) ≫
      (Functor.representableByEquiv.symm (.refl _)).sigmaPresheafIsoYoneda.hom) := by
    rw [e.sigmaPresheafMap_comp_sigmaPresheafIsoYoneda_hom]
    exact (R.presheaf.cancel_left_of_respectsIso _ _).2 (MorphismProperty.relative_map (h _))
  -- Taking total presheaves is an equivalence with the presheaves over `S`, so it preserves the
  -- fibre product. By definition, `sigmaOverFunctor S` followed by `Over.forget` sends a morphism
  -- `p` to `sigmaPresheafMap p`.
  have hsq' : IsPullback (sigmaPresheafMap (FunctorToTypes.prod.fst (F := P) (G := P')))
      (sigmaPresheafMap FunctorToTypes.prod.snd) (sigmaPresheafMap (t.from P))
      (sigmaPresheafMap (t.from _)) :=
    (hsq.map (sigmaOverFunctor S)).map (Over.forget _)
  exact (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback hsq'
    ((R.presheaf.cancel_right_of_respectsIso _ _).1 hP)

end Functor.RepresentableBy

end CategoryTheory
