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

end TauCeti.Examples.SelfHomBaseChange
