/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Fiber.Action
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Fiber.HomBaseChange
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.FiberHomTransport
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.SelfHom.Transport

/-!
# Base change of the self-morphism sheaves and transport along isomorphisms

Let `b` be an `A`-banding of a prestack `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat`, and let `X : F ⟶ F` be a
band-preserving self-transformation. For `x` over `U` write `H_x(X) = F.sheafHom J x (X_U x)`.
For `f : V ⟶ U` and an isomorphism `e : x ≅ x'`, restricting the transport
`T_e : H_x(X) ⟶ H_{x'}(X)` (`BandedMorphism.selfHomSheafTransport`) to `Over V` and comparing with
`H_{F(f) x'}(X)` (`BandedMorphism.fiberHomBaseChangeIso`) is comparing with `H_{F(f) x}(X)` and
then transporting along `F(f) e` (`BandedMorphism.selfHomBaseChangeTransport_square`).

When the fibres are groupoids, sections of `H_x(X)` over `t : T ⟶ U` are isomorphisms
`F(t) x ≅ X_T (F(t) x)` (`BandedMorphism.fiberHomTransportIsoEquiv`). For two equal arrows
`h = k : T ⟶ U`, restricting a section over `h` to `k` along `Over.homMk (𝟙 T)` is, on these
isomorphisms, the fibre transport `BandedMorphism.selfTransportActionIso` along any isomorphism
`F(h) x ≅ F(k) x` (`BandedMorphism.selfHomTransport_over_eq`) (Olsson, Remark 31.5).

## Main results

In the namespace `CategoryTheory.Pseudofunctor.BandedMorphism`:

* `selfHomBaseChangeTransport_square`: base change commutes with transport along isomorphisms.
* `selfHomTransport_over_eq`: restriction along an equality of arrows is transport along any
  connecting isomorphism.

## References

* [Martin Olsson, *Stacks* (lecture notes, notes by A. Geraschenko et al.)](https://stacky.net/files/written/Stacks/Stacks.pdf),
  Remark 31.5
-/

public section

universe w v u v' u'

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.BandedMorphism

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A : Sheaf J AddCommGrpCat.{w}} {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {b : F.AbelianBanding J A} [F.IsPrestack J] {U V : C}

/-- The morphism identity behind `selfHomBaseChangeTransport_square`, for a plain morphism `q`
over `t ≫ f`. -/
private theorem selfHomBaseChangeTransport_square_aux (f : V ⟶ U) {T : C} (t : T ⟶ V)
    (X : F ⟶ F) {x x' : F.obj (.mk (op U))} (e : x ≅ x')
    (q : (F.map (t ≫ f).op.toLoc).toFunctor.obj x ⟶
      (F.map (t ≫ f).op.toLoc).toFunctor.obj ((X.app (.mk (op U))).toFunctor.obj x)) :
    (F.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc).inv.toNatTrans.app x' ≫
        ((F.map (t ≫ f).op.toLoc).toFunctor.map e.inv ≫ q ≫
          (F.map (t ≫ f).op.toLoc).toFunctor.map ((X.app (.mk (op U))).toFunctor.map e.hom)) ≫
        (F.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc).hom.toNatTrans.app
          ((X.app (.mk (op U))).toFunctor.obj x') ≫
        (F.map t.op.toLoc).toFunctor.map (restrictionIso f X x').hom =
      (F.map t.op.toLoc).toFunctor.map ((F.map f.op.toLoc).toFunctor.map e.inv) ≫
        ((F.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc).inv.toNatTrans.app x ≫ q ≫
          (F.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc).hom.toNatTrans.app
            ((X.app (.mk (op U))).toFunctor.obj x) ≫
          (F.map t.op.toLoc).toFunctor.map (restrictionIso f X x).hom) ≫
        (F.map t.op.toLoc).toFunctor.map
          ((X.app (.mk (op V))).toFunctor.map ((F.map f.op.toLoc).toFunctor.map e.hom)) := by
  have hinv := (F.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc).inv.toNatTrans.naturality e.inv
  have hhom := (F.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc).hom.toNatTrans.naturality
    ((X.app (.mk (op U))).toFunctor.map e.hom)
  have hres := congrArg (F.map t.op.toLoc).toFunctor.map
    (restrictionIso_hom_naturality f X e.hom)
  simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, Functor.comp_map,
    Functor.map_comp] at hinv hhom hres
  simp only [Category.assoc]
  rw [reassoc_of% hhom, ← hres, reassoc_of% hinv]

/-- **Base change commutes with transport along isomorphisms**: for `f : V ⟶ U` and `e : x ≅ x'`,
restricting `T_e : H_x(X) ⟶ H_{x'}(X)` to `Over V` and comparing with `H_{F(f) x'}(X)` is comparing
with `H_{F(f) x}(X)` and then transporting along `F(f) e`. -/
@[reassoc]
theorem selfHomBaseChangeTransport_square (f : V ⟶ U) (X : HomCategory b b)
    {x x' : F.obj (.mk (op U))} (e : x ≅ x') :
    (J.overMapPullback (Type v') f).map (selfHomSheafTransport X e) ≫
        (fiberHomBaseChangeIso f x' x' X).hom =
      (fiberHomBaseChangeIso f x x X).hom ≫
        selfHomSheafTransport X ((F.map f.op.toLoc).toFunctor.mapIso e) := by
  apply Sheaf.hom_ext
  ext T p
  -- A composite of sheaf morphisms applied to a section is the nested application by definition.
  change (fiberHomBaseChangeIso f x' x' X).hom.hom.app T
      ((selfHomSheafTransport X e).hom.app _ p) =
    (selfHomSheafTransport X ((F.map f.op.toLoc).toFunctor.mapIso e)).hom.app T
      ((fiberHomBaseChangeIso f x x X).hom.hom.app T p)
  -- The section `p` lies over `t ≫ f` only up to unfolding `overMapPullback` and `Over.map`, so
  -- the section formulas are chained as terms rather than rewritten.
  refine (fiberHomBaseChangeIso_hom_app f x' x' X T _).trans (Eq.trans ?_
    (selfHomSheafTransport_hom_app X ((F.map f.op.toLoc).toFunctor.mapIso e) T _).symm)
  exact (congrArg (_ ≫ · ≫ _) (selfHomSheafTransport_hom_app X e _ p)).trans
    ((selfHomBaseChangeTransport_square_aux f T.unop.hom X.obj e p).trans
      (congrArg (_ ≫ · ≫ _) (fiberHomBaseChangeIso_hom_app f x x X T p).symm))

/-- **Restriction along an equality of arrows is transport**: for `h = k : T ⟶ U`, a section `p`
over `h`, and any isomorphism `e : F(h) x ≅ F(k) x`, the isomorphism of the restriction of `p`
along `Over.homMk (𝟙 T) : Over.mk k ⟶ Over.mk h` is the fibre transport along `e` of the
isomorphism of `p`. -/
theorem selfHomTransport_over_eq [∀ W : C, IsGroupoid (F.obj (.mk (op W)))]
    (X : HomCategory b b) (x : F.obj (.mk (op U))) {T : C} {h k : T ⟶ U} (hk : h = k)
    (p : ((fiberHomSheafFunctor b b J U x x).obj X).obj.obj (op (Over.mk h)))
    (e : (F.map h.op.toLoc).toFunctor.obj x ≅ (F.map k.op.toLoc).toFunctor.obj x) :
    fiberHomTransportIsoEquiv x x X (Over.mk k)
        (((fiberHomSheafFunctor b b J U x x).obj X).obj.map
          (Over.homMk (𝟙 T) (by simp [hk]) : Over.mk k ⟶ Over.mk h).op p) =
      (selfTransportActionIso X e).hom.hom (fiberHomTransportIsoEquiv x x X (Over.mk h) p) := by
  subst hk
  rw [selfTransportActionIso_independent X e (Iso.refl _), selfTransportActionIso_refl]
  have h1 : (Over.homMk (𝟙 T) (by simp) : Over.mk h ⟶ Over.mk h) = 𝟙 _ := by ext; simp
  rw [h1, op_id, Functor.map_id]
  simp only [Iso.refl_hom, Action.id_hom, CategoryTheory.id_apply]
  -- The carrier of `fiberAction` is the type of isomorphisms only after unfolding
  -- `Action.ofMulAction`, so `simp` cannot rewrite with `types_id_apply`; `exact` unifies up to it.
  exact (types_id_apply _ _).symm

end CategoryTheory.Pseudofunctor.BandedMorphism
