/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Coaction
import TauCeti.GroupTheory.CrossedCocycle.Restriction.CoordinateRing

/-!
# Restriction of crossed cocycles and the gauge coaction

Let a monoid `Q` act on a group functor `N` on commutative `k`-algebras, and let `f : Δ →* Δ'` be a
homomorphism over `Q`. Suppose that `A` and `A'` represent the crossed cocycles of `Δ` and of `Δ'`
with values in `N`. An affine group `Spec H` with a homomorphism `ν` to `N` coacts on `A` and `A'`
through gauge transformations. This file proves that the homomorphism
`TauCeti.crossedCocycleFunctor.comapHom` of coordinate rings intertwines these coactions. It
constructs the homomorphism of the algebras of coinvariants and proves that it is compatible with
identities and with composition. If `Δ → Δ'` is the quotient map between two finite quotients of a
group, the morphism of coarse quotients is inflation of parameters.

## Main definitions

* `TauCeti.crossedCocycleFunctor.coinvariantsRestrictHom`: the homomorphism of the algebras of
  coinvariants.

## Main results

* `TauCeti.crossedCocycleFunctor.coact_comapHom_apply`: `comapHom` intertwines the gauge
  coactions.
* `TauCeti.crossedCocycleFunctor.coinvariantsRestrictHom_id` and
  `TauCeti.crossedCocycleFunctor.coinvariantsRestrictHom_comp`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3.
-/

public section

open CategoryTheory

universe u v w a

namespace TauCeti.crossedCocycleFunctor

open ComoduleAlgebra

variable {k : Type u} [CommRing k] {H : Type a} [CommRing H] [_root_.HopfAlgebra k H]
  {Q : Type v} [Monoid Q] (N : CommAlgCat.{a} k ⥤ GrpCat.{a})
  (φ : ∀ R, Q →* MulAut (N.obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (f : R ⟶ T) (q : Q) (n : N.obj R),
    N.map f (φ R q n) = φ T q (N.map f n))
  (ν : HopfAlgebra.pointsFunctor (R := k) (H := H) ⟶ N)
  {Δ Δ' Δ'' : Type w} [Monoid Δ] [Monoid Δ'] [Monoid Δ''] {η : Δ →* Q} {η' : Δ' →* Q}
  {η'' : Δ'' →* Q} {A A' A'' : CommAlgCat.{a} k}
  (e : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η)
    fun _ _ f δ n ↦ hφ f (η δ) n).CorepresentableBy A)
  (e' : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η')
    fun _ _ f δ n ↦ hφ f (η' δ) n).CorepresentableBy A')
  (e'' : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η'')
    fun _ _ f δ n ↦ hφ f (η'' δ) n).CorepresentableBy A'')

noncomputable section

/-- The homomorphism `comapHom` of coordinate rings intertwines the gauge coactions. -/
theorem coact_comapHom_apply (f : Δ →* Δ') (h : η'.comp f = η) (a : A) :
    letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    letI := (gaugeAction N φ hφ ν η' e').toComoduleAlgebra
    Comodule.coact (R := k) (C := H)
        ((comapHom e e' f fun _ ↦ by rw [MonoidHom.comp_assoc, h]).hom a) =
      Algebra.TensorProduct.map (comapHom e e' f fun _ ↦ by rw [MonoidHom.comp_assoc, h]).hom
        (AlgHom.id k H)
        (Comodule.coact (R := k) (C := H) a) := by
  let := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
  let := (gaugeAction N φ hφ ν η' e').toComoduleAlgebra
  rw [NaturalAction.coact_toComoduleAlgebra, NaturalAction.coact_toComoduleAlgebra]
  exact AlgHom.congr_fun (gaugeAction_coactAlgHom_comp N φ hφ e e'
    (homEquiv_comapHom_apply e e' f _) ν (DFunLike.congr_fun h)) a

/-- The homomorphism of the algebras of coinvariants of the restriction of crossed cocycles along a
homomorphism `f : Δ →* Δ'` over `Q`. -/
def coinvariantsRestrictHom (f : Δ →* Δ') (h : η'.comp f = η) :
    letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    letI := (gaugeAction N φ hφ ν η' e').toComoduleAlgebra
    coinvariants k H A →ₐ[k] coinvariants k H A' :=
  letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
  letI := (gaugeAction N φ hφ ν η' e').toComoduleAlgebra
  coinvariantsMap (comapHom e e' f fun _ ↦ by rw [MonoidHom.comp_assoc, h]).hom
    (coact_comapHom_apply N φ hφ ν e e' f h)

/-- The homomorphism on coinvariants is the restriction of `comapHom`. -/
@[simp]
theorem coe_coinvariantsRestrictHom_apply (f : Δ →* Δ') (h : η'.comp f = η) :
    letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    letI := (gaugeAction N φ hφ ν η' e').toComoduleAlgebra
    ∀ a : coinvariants k H A, (coinvariantsRestrictHom N φ hφ ν e e' f h a : A') =
      (comapHom e e' f fun _ ↦ by rw [MonoidHom.comp_assoc, h]).hom a :=
  by
    let := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    let := (gaugeAction N φ hφ ν η' e').toComoduleAlgebra
    exact fun a ↦ coe_coinvariantsMap _ _ a

/-- The homomorphism on coinvariants of the restriction along the identity is the identity. -/
@[simp]
theorem coinvariantsRestrictHom_id :
    letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    coinvariantsRestrictHom N φ hφ ν e e (MonoidHom.id Δ) (MonoidHom.comp_id η) =
      AlgHom.id k (coinvariants k H A) := by
  let := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
  refine AlgHom.ext fun a ↦ Subtype.ext ?_
  rw [coe_coinvariantsRestrictHom_apply, comapHom_id, CommAlgCat.hom_id,
    AlgHom.id_apply, AlgHom.id_apply]

/-- The homomorphism on coinvariants of the restriction along a composite is the composite. -/
theorem coinvariantsRestrictHom_comp (f : Δ →* Δ') (h : η'.comp f = η) (g : Δ' →* Δ'')
    (h' : η''.comp g = η') :
    letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    letI := (gaugeAction N φ hφ ν η' e').toComoduleAlgebra
    letI := (gaugeAction N φ hφ ν η'' e'').toComoduleAlgebra
    coinvariantsRestrictHom N φ hφ ν e e'' (g.comp f) (by rw [← MonoidHom.comp_assoc, h', h]) =
      (coinvariantsRestrictHom N φ hφ ν e' e'' g h').comp
        (coinvariantsRestrictHom N φ hφ ν e e' f h) := by
  let := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
  let := (gaugeAction N φ hφ ν η' e').toComoduleAlgebra
  let := (gaugeAction N φ hφ ν η'' e'').toComoduleAlgebra
  refine AlgHom.ext fun a ↦ Subtype.ext ?_
  rw [AlgHom.comp_apply, coe_coinvariantsRestrictHom_apply, coe_coinvariantsRestrictHom_apply,
    coe_coinvariantsRestrictHom_apply, ← comapHom_comp_comapHom e e' f _ e'' g,
    CommAlgCat.hom_comp, AlgHom.comp_apply]

end

end TauCeti.crossedCocycleFunctor
