/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Coaction
public import TauCeti.GroupTheory.CrossedCocycle.Restriction.Corepresentable

/-!
# Inflation of coarse quotients of crossed cocycles

Let `G` be an affine group with an action of `Q`, and let `f : Δ →* Δ'` be a homomorphism over `Q`.
Suppose that `A` and `A'` represent the crossed cocycles of `Δ` and of `Δ'` with values in `G`. The
homomorphism `TauCeti.crossedCocycleFunctor.restrictHom` of coordinate rings sends coinvariants of
the gauge coaction to coinvariants. This file constructs the homomorphism of the algebras of
coinvariants and proves that it is compatible with identities and with composition. If `Δ → Δ'` is
the quotient map between two finite quotients of a group, the morphism of coarse quotients is
inflation of parameters.

## Main definitions

* `TauCeti.InvariantWordAlgebra.coinvariantsRestrictHom`: the homomorphism of the algebras of
  coinvariants.

## Main results

* `TauCeti.InvariantWordAlgebra.cocycleInvariantsEquiv_map`: the identification of the coinvariants
  with invariant functions is natural.
* `TauCeti.InvariantWordAlgebra.coinvariantsRestrictHom_id` and
  `TauCeti.InvariantWordAlgebra.coinvariantsRestrictHom_comp`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3.
-/

public section

open CategoryTheory

universe u v w a

namespace TauCeti.InvariantWordAlgebra

open ComoduleAlgebra crossedCocycleFunctor

variable {k : Type u} [CommRing k] {H : Type a} [CommRing H] [_root_.HopfAlgebra k H]
  {Q : Type v} [Monoid Q] (N : CommAlgCat.{a} k ⥤ GrpCat.{a})
  (φ : ∀ R, Q →* MulAut (N.obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (f : R ⟶ T) (q : Q) (n : N.obj R),
    N.map f (φ R q n) = φ T q (N.map f n))
  (ν : HopfAlgebra.pointsFunctor (R := k) (H := H) ⟶ N)
  (hν : ∀ S, Function.Surjective (ν.app S).hom)
  {Δ Δ' Δ'' : Type w} [Monoid Δ] [Monoid Δ'] [Monoid Δ''] {η : Δ →* Q} {η' : Δ' →* Q}
  {η'' : Δ'' →* Q} {A A' A'' : CommAlgCat.{a} k}
  (e : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η)
    fun _ _ f δ n ↦ hφ f (η δ) n).CorepresentableBy A)
  (e' : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η')
    fun _ _ f δ n ↦ hφ f (η' δ) n).CorepresentableBy A')
  (e'' : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η'')
    fun _ _ f δ n ↦ hφ f (η'' δ) n).CorepresentableBy A'')

noncomputable section

/-- The identification of the coinvariants with the gauge invariant functions carries the pullback
of functions to `restrictHom`. -/
theorem cocycleInvariantsEquiv_map (f : Δ →* Δ') (h : η'.comp f = η)
    (F : cocycleInvariants N φ hφ η) :
    letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    letI := (gaugeAction N φ hφ ν η' e').toComoduleAlgebra
    (cocycleInvariantsEquiv N φ hφ ν hν η' e' (cocycleInvariantsMap N φ hφ f h F) : A') =
      (restrictHom N φ hφ e e' f h).hom (cocycleInvariantsEquiv N φ hφ ν hν η e F : A) := by
  rw [coe_cocycleInvariantsEquiv_apply, coe_cocycleInvariantsEquiv_apply]
  have hF := (mem_cocycleInvariants.1 F.property).1
    (restrictHom N φ hφ e e' f h) (e.homEquiv (𝟙 A))
  refine Eq.trans ?_ hF.symm
  refine cocycleInvariantsMap_apply_eq N φ hφ f h F _ _ fun δ ↦ ?_
  exact (congrArg (fun d : CrossedCocycle ((φ A').comp η) ↦ d δ) (e.homEquiv_eq _)).symm.trans
    (homEquiv_restrictHom_comp_apply N φ hφ e e' f h (𝟙 A') δ)

/-- The homomorphism of the algebras of coinvariants of the restriction of crossed cocycles along a
homomorphism `f : Δ →* Δ'` over `Q`. -/
def coinvariantsRestrictHom (f : Δ →* Δ') (h : η'.comp f = η) :
    letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    letI := (gaugeAction N φ hφ ν η' e').toComoduleAlgebra
    coinvariants k H A →ₐ[k] coinvariants k H A' :=
  letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
  letI := (gaugeAction N φ hφ ν η' e').toComoduleAlgebra
  ((cocycleInvariantsEquiv N φ hφ ν hν η' e').toAlgHom.comp (cocycleInvariantsMap N φ hφ f h)).comp
    (cocycleInvariantsEquiv N φ hφ ν hν η e).symm.toAlgHom

/-- The homomorphism on coinvariants is the restriction of `restrictHom`. -/
@[simp]
theorem coe_coinvariantsRestrictHom_apply (f : Δ →* Δ') (h : η'.comp f = η) :
    letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    letI := (gaugeAction N φ hφ ν η' e').toComoduleAlgebra
    ∀ a : coinvariants k H A, (coinvariantsRestrictHom N φ hφ ν hν e e' f h a : A') =
      (restrictHom N φ hφ e e' f h).hom a := by
  let := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
  let := (gaugeAction N φ hφ ν η' e').toComoduleAlgebra
  intro a
  refine (cocycleInvariantsEquiv_map N φ hφ ν hν e e' f h _).trans ?_
  exact congrArg (fun b : coinvariants k H A ↦ (restrictHom N φ hφ e e' f h).hom b)
    ((cocycleInvariantsEquiv N φ hφ ν hν η e).apply_symm_apply a)

/-- The homomorphism on coinvariants of the restriction along the identity is the identity. -/
@[simp]
theorem coinvariantsRestrictHom_id :
    letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    coinvariantsRestrictHom N φ hφ ν hν e e (MonoidHom.id Δ) (MonoidHom.comp_id η) =
      AlgHom.id k (coinvariants k H A) := by
  let := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
  refine AlgHom.ext fun a ↦ Subtype.ext ?_
  rw [coe_coinvariantsRestrictHom_apply, restrictHom_id, CommAlgCat.hom_id,
    AlgHom.id_apply, AlgHom.id_apply]

/-- The homomorphism on coinvariants of the restriction along a composite is the composite. -/
theorem coinvariantsRestrictHom_comp (f : Δ →* Δ') (h : η'.comp f = η) (g : Δ' →* Δ'')
    (h' : η''.comp g = η') :
    letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    letI := (gaugeAction N φ hφ ν η' e').toComoduleAlgebra
    letI := (gaugeAction N φ hφ ν η'' e'').toComoduleAlgebra
    coinvariantsRestrictHom N φ hφ ν hν e e'' (g.comp f) (by rw [← MonoidHom.comp_assoc, h', h]) =
      (coinvariantsRestrictHom N φ hφ ν hν e' e'' g h').comp
        (coinvariantsRestrictHom N φ hφ ν hν e e' f h) := by
  let := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
  let := (gaugeAction N φ hφ ν η' e').toComoduleAlgebra
  let := (gaugeAction N φ hφ ν η'' e'').toComoduleAlgebra
  refine AlgHom.ext fun a ↦ Subtype.ext ?_
  rw [AlgHom.comp_apply, coe_coinvariantsRestrictHom_apply, coe_coinvariantsRestrictHom_apply,
    coe_coinvariantsRestrictHom_apply, restrictHom_comp N φ hφ e e' e'' f h g h',
    CommAlgCat.hom_comp, AlgHom.comp_apply]

end

end TauCeti.InvariantWordAlgebra
