/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Coaction
public import TauCeti.GroupTheory.CrossedCocycle.Functor

/-!
# Inflation of invariant functions on crossed cocycles

Let `G` be an affine group with an action of `Q`, and let `f : Δ →* Δ'` be a homomorphism over `Q`.
Suppose that `A` and `A'` represent the crossed cocycles of `Δ` and of `Δ'` with values in `G`. The
coinvariants of the gauge coaction on `A` are the gauge invariant functions of crossed cocycles.
This file proves that this identification carries the pullback of invariant functions along the
restriction of crossed cocycles to the homomorphism `TauCeti.crossedCocycleFunctor.comapHom` of
coordinate rings.

## Main results

* `TauCeti.InvariantWordAlgebra.cocycleInvariantsEquiv_map`: the identification of the coinvariants
  with invariant functions is natural.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3.
-/

public section

open CategoryTheory

universe u v w w' a

namespace TauCeti.InvariantWordAlgebra

open crossedCocycleFunctor

variable {k : Type u} [CommRing k] {H : Type a} [CommRing H] [_root_.HopfAlgebra k H]
  {Q : Type v} [Monoid Q] (N : CommAlgCat.{a} k ⥤ GrpCat.{a})
  (φ : ∀ R, Q →* MulAut (N.obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (f : R ⟶ T) (q : Q) (n : N.obj R),
    N.map f (φ R q n) = φ T q (N.map f n))
  (ν : HopfAlgebra.pointsFunctor (R := k) (H := H) ⟶ N)
  (hν : ∀ S, Function.Surjective (ν.app S).hom)
  {Δ : Type w} {Δ' : Type w'} [Monoid Δ] [Monoid Δ'] {η : Δ →* Q} {η' : Δ' →* Q}
  {A A' : CommAlgCat.{a} k}
  (e : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η)
    fun _ _ f δ n ↦ hφ f (η δ) n).CorepresentableBy A)
  (e' : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η')
    fun _ _ f δ n ↦ hφ f (η' δ) n).CorepresentableBy A')

/-- The identification of the coinvariants with the gauge invariant functions carries the pullback
of functions to `comapHom`. -/
theorem cocycleInvariantsEquiv_map (f : Δ →* Δ') (h : η'.comp f = η)
    (F : cocycleInvariants N φ hφ η) :
    letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    letI := (gaugeAction N φ hφ ν η' e').toComoduleAlgebra
    (cocycleInvariantsEquiv N φ hφ ν hν η' e' (cocycleInvariantsMap N φ hφ f h F) : A') =
      (comapHom e e' f fun _ ↦ by rw [MonoidHom.comp_assoc, h]).hom
        (cocycleInvariantsEquiv N φ hφ ν hν η e F : A) := by
  rw [coe_cocycleInvariantsEquiv_apply, coe_cocycleInvariantsEquiv_apply]
  rw [← val_homEquiv N φ hφ η e F (comapHom e e' f fun _ ↦ by rw [MonoidHom.comp_assoc, h])]
  exact cocycleInvariantsMap_apply_eq N φ hφ f h F _ _
    (homEquiv_comapHom_apply e e' f _)

end TauCeti.InvariantWordAlgebra
