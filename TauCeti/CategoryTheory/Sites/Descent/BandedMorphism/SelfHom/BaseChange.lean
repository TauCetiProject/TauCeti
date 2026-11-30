/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Fiber.Action
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Fiber.Hom.EndpointBaseChange
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Fiber.Hom.Transport
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.SelfHom.Transport

/-!
# Base change of the self-morphism sheaves and transport along isomorphisms

Let `b` be an `A`-banding of a prestack `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat`, and let `X : F ⟶ F` be a
band-preserving self-transformation. For `x` over `U` write `H_x(X) = F.sheafHom J x (X_U x)`.
For `f : V ⟶ U` and an isomorphism `e : x ≅ x'`, restricting the transport
`T_e : H_x(X) ⟶ H_{x'}(X)` (`BandedMorphism.selfHomSheafTransport`) to `Over V` and comparing with
`H_{F(f) x'}(X)` (`BandedMorphism.fiberHomBaseChangeIso`) is comparing with `H_{F(f) x}(X)` and
then transporting along `F(f) e` (`BandedMorphism.selfHomBaseChangeTransport_square`), the
diagonal case of `BandedMorphism.fiberHomEndpointBaseChange_square`.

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
  have h := fiberHomEndpointBaseChange_square f X e e
  rwa [fiberHomEndpointTransport, fiberHomEndpointTransport, fiberHomEndpointTransportIso_self,
    fiberHomEndpointTransportIso_self] at h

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
