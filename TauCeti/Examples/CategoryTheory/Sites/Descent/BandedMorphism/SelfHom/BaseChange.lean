/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.SelfHom.BaseChange

/-!
# Checks for base change of the self-morphism sheaves and transport

* The base-change square for the inverse of `e` closes up with the square for `e`: base change
  intertwines the transport along `e.symm` with the transport along `F(f) e.symm`.
* For `h = k`, restriction along `Over.homMk (𝟙 T)` followed by the fibre transport back along
  `e⁻¹` recovers the original isomorphism, for any connecting isomorphism `e`.
* For groupoid fibres, the inverse of the corrected identity comparison is the inverse of the
  `overMapPullbackId` component, with the inverse transport first.
* Both paths of the composition law along `g ≫ f` have equal inverses.
* In the composition law along `f` and `𝟙 V`, the connecting isomorphism may be any isomorphism,
  for instance one through an automorphism of `F(f) x`.
-/

public section

namespace TauCeti.Examples.SelfHomBaseChange

open CategoryTheory CategoryTheory.Pseudofunctor Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open BandedMorphism

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {A : Sheaf J AddCommGrpCat}
  {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} {b : F.AbelianBanding J A} [F.IsPrestack J] {U V : C}

/-- Base change intertwines the transport along `e.symm` with the transport along
`F(f) e.symm`. -/
example (f : V ⟶ U) (X : HomCategory b b) {x x' : F.obj (.mk (op U))} (e : x ≅ x') :
    (J.overMapPullback _ f).map (selfHomSheafTransport X e.symm) ≫
        (fiberHomBaseChangeIso f x x X).hom =
      (fiberHomBaseChangeIso f x' x' X).hom ≫
        selfHomSheafTransport X ((F.map f.op.toLoc).toFunctor.mapIso e.symm) :=
  selfHomBaseChangeTransport_square f X e.symm

/-- Transport back along `e⁻¹` after restricting along an equality of arrows recovers the original
isomorphism. -/
example [∀ W : C, IsGroupoid (F.obj (.mk (op W)))] (X : HomCategory b b)
    (x : F.obj (.mk (op U))) {T : C} {h k : T ⟶ U} (hk : h = k)
    (p : ((fiberHomSheafFunctor b b J U x x).obj X).obj.obj (op (Over.mk h)))
    (e : (F.map h.op.toLoc).toFunctor.obj x ≅ (F.map k.op.toLoc).toFunctor.obj x) :
    (selfTransportActionIso X e).inv.hom (fiberHomTransportIsoEquiv x x X (Over.mk k)
        (((fiberHomSheafFunctor b b J U x x).obj X).obj.map
          (Over.homMk (𝟙 T) (by simp [hk]) : Over.mk k ⟶ Over.mk h).op p)) =
      fiberHomTransportIsoEquiv x x X (Over.mk h) p := by
  rw [selfHomTransport_over_eq X x hk p e, selfTransportActionIso_hom_hom,
    selfTransportActionIso_inv_hom]
  refine Iso.ext ?_
  simp

variable [∀ W : C, IsGroupoid (F.obj (.mk (op W)))]

/-- The inverse of the corrected identity comparison is the inverse of the `overMapPullbackId`
component, with the inverse transport first. -/
example (X : HomCategory b b) (x : F.obj (.mk (op U)))
    (e : (F.map (𝟙 U).op.toLoc).toFunctor.obj x ≅ x) :
    (selfHomSheafTransportIso X e).inv ≫ (fiberHomBaseChangeIso (𝟙 U) x x X).inv =
      ((J.overMapPullbackId _ U).app ((fiberHomSheafFunctor b b J U x x).obj X)).inv := by
  rw [← selfHomBaseChangeIso_id_of_iso X x e, Iso.trans_inv]

/-- Both paths of the composition law have equal inverses. -/
example {W : C} (f : V ⟶ U) (g : W ⟶ V) (X : HomCategory b b) (x : F.obj (.mk (op U))) :
    (selfHomSheafTransportIso X
          ((Cat.Hom.toNatIso (F.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc)).app x)).inv ≫
        (fiberHomBaseChangeIso (g ≫ f) x x X).inv ≫
        ((J.overMapPullbackComp _ g f).app ((fiberHomSheafFunctor b b J U x x).obj X)).inv =
      (fiberHomBaseChangeIso g ((F.map f.op.toLoc).toFunctor.obj x)
          ((F.map f.op.toLoc).toFunctor.obj x) X).inv ≫
        (J.overMapPullback _ g).map (fiberHomBaseChangeIso f x x X).inv := by
  have h := congrArg Iso.inv (selfHomBaseChangeIso_comp f g X x)
  simpa only [Iso.trans_inv, Functor.mapIso_inv, Category.assoc] using h

/-- In the composition law along `f` and `𝟙 V`, the connecting isomorphism may be any
isomorphism `F(𝟙 V ≫ f) x ≅ F(𝟙 V) (F(f) x)`, for instance one through an automorphism of
`F(f) x`. -/
example (f : V ⟶ U) (X : HomCategory b b) (x : F.obj (.mk (op U)))
    (e : (F.map (𝟙 V ≫ f).op.toLoc).toFunctor.obj x ≅
      (F.map (𝟙 V).op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x))
    (a : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj x) :
    (J.overMapPullbackComp _ (𝟙 V) f).app ((fiberHomSheafFunctor b b J U x x).obj X) ≪≫
        fiberHomBaseChangeIso (𝟙 V ≫ f) x x X ≪≫
        selfHomSheafTransportIso X (e ≪≫ (F.map (𝟙 V).op.toLoc).toFunctor.mapIso a) =
      (J.overMapPullback _ (𝟙 V)).mapIso (fiberHomBaseChangeIso f x x X) ≪≫
        fiberHomBaseChangeIso (𝟙 V) ((F.map f.op.toLoc).toFunctor.obj x)
          ((F.map f.op.toLoc).toFunctor.obj x) X :=
  selfHomBaseChangeIso_comp_of_iso f (𝟙 V) X x _

end TauCeti.Examples.SelfHomBaseChange
