/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Coaction

/-!
# Restriction of crossed cocycles on coordinate rings

Let a monoid `Q` act on a group functor `N` on commutative `k`-algebras, and let `f : Δ →* Δ'` be a
homomorphism of monoids over `Q`. Suppose that `Spec A` and `Spec A'` represent the crossed cocycles
of `Δ` and of `Δ'` with values in `N`. A homomorphism `t : A → A'` corresponds to a morphism
`Spec A' → Spec A`. This file treats the homomorphism `t` that corresponds to the restriction of
crossed cocycles along `f`. The hypothesis on `t` is that it classifies the restriction of the
universal crossed cocycle of `Δ'`.

If `f` is surjective and `N` preserves injective maps, then `t` is surjective. So the crossed
cocycles of `Δ'` form a closed subscheme of the crossed cocycles of `Δ`. The restriction also
commutes with the gauge action.

## Main results

* `TauCeti.crossedCocycleFunctor.homEquiv_comp_apply_of_homEquiv_apply_eq`: composition with `t` is
  the restriction of crossed cocycles along `f`.
* `TauCeti.crossedCocycleFunctor.surjective_of_homEquiv_apply_eq`: the restriction along a
  surjective homomorphism is surjective on coordinate rings.
* `TauCeti.crossedCocycleFunctor.gaugeAction_coactAlgHom_comp`: the restriction is a homomorphism
  of comodule algebras for the gauge coactions.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3.
-/

public section

open CategoryTheory WithConv

universe u v w w' a

namespace TauCeti.crossedCocycleFunctor

open ComoduleAlgebra

variable {k : Type u} [CommRing k] {Q : Type v} [Monoid Q] (N : CommAlgCat.{a} k ⥤ GrpCat.{a})
  (φ : ∀ R, Q →* MulAut (N.obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (f : R ⟶ T) (q : Q) (n : N.obj R),
    N.map f (φ R q n) = φ T q (N.map f n))
  {Δ : Type w} [Monoid Δ] {Δ' : Type w'} [Monoid Δ'] {η : Δ →* Q} {η' : Δ' →* Q}
  {A A' : CommAlgCat.{a} k}
  (e : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η)
    fun _ _ f δ n ↦ hφ f (η δ) n).CorepresentableBy A)
  (e' : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η')
    fun _ _ f δ n ↦ hφ f (η' δ) n).CorepresentableBy A')

/-- The crossed cocycle of a composite `p ≫ g` has the values of the crossed cocycle of `p`, mapped
along `g`. -/
private theorem homEquiv_comp_apply {S T : CommAlgCat.{a} k} (p : A ⟶ S) (g : S ⟶ T) (δ : Δ) :
    DFunLike.coe (F := CrossedCocycle ((φ T).comp η)) (e.homEquiv (p ≫ g)) δ =
      N.map g (DFunLike.coe (F := CrossedCocycle ((φ S).comp η)) (e.homEquiv p) δ) :=
  (congrArg (fun c : CrossedCocycle ((φ T).comp η) ↦ c δ)
    ((e.homEquiv_comp g p).trans (crossedCocycleFunctor_map_eq_map _ _ _ g _))).trans
      (CrossedCocycle.map_apply _ _ _ δ)

variable {f : Δ →* Δ'} {t : A ⟶ A'}
  (ht : ∀ δ, DFunLike.coe (F := CrossedCocycle ((φ A').comp η)) (e.homEquiv t) δ =
    DFunLike.coe (F := CrossedCocycle ((φ A').comp η')) (e'.homEquiv (𝟙 A')) (f δ))

include ht

/-- If `t` classifies the restriction of the universal crossed cocycle along `f`, then composition
with `t` is the restriction of crossed cocycles along `f`. -/
theorem homEquiv_comp_apply_of_homEquiv_apply_eq {S : CommAlgCat.{a} k} (p : A' ⟶ S) (δ : Δ) :
    DFunLike.coe (F := CrossedCocycle ((φ S).comp η)) (e.homEquiv (t ≫ p)) δ =
      DFunLike.coe (F := CrossedCocycle ((φ S).comp η')) (e'.homEquiv p) (f δ) := by
  refine (homEquiv_comp_apply N φ hφ e t p δ).trans ?_
  refine (congrArg (N.map p) (ht δ)).trans ?_
  refine (homEquiv_comp_apply N φ hφ e' (𝟙 A') p (f δ)).symm.trans ?_
  rw [Category.id_comp]

/-- **Restriction along a surjective homomorphism is a closed immersion.** Let `t : A ⟶ A'` classify
the restriction of the universal crossed cocycle along a surjective homomorphism `f`. If the group
functor `N` preserves injective maps, for example if `N` is the functor of points of an affine
group, then `t` is surjective. -/
theorem surjective_of_homEquiv_apply_eq
    (hN : ∀ ⦃S T : CommAlgCat.{a} k⦄ (g : S ⟶ T),
      Function.Injective g.hom → Function.Injective (N.map g))
    (hf : Function.Surjective f) : Function.Surjective t.hom := by
  -- The universal crossed cocycle `d` of `Δ'` has values in the points over the range `B` of `t`.
  -- So the identity of `A'` factors through `B`.
  let B : CommAlgCat.{a} k := .of k t.hom.range
  let i : B ⟶ A' := CommAlgCat.ofHom t.hom.range.val
  let r : A ⟶ B := CommAlgCat.ofHom t.hom.rangeRestrict
  have hri : r ≫ i = t := rfl
  have hi : Function.Injective (N.map i) := hN i Subtype.val_injective
  let d : CrossedCocycle ((φ A').comp η') := e'.homEquiv (𝟙 A')
  let b : CrossedCocycle ((φ B).comp η) := e.homEquiv r
  have hb (δ : Δ) : N.map i (b δ) = d (f δ) := by
    refine (homEquiv_comp_apply N φ hφ e r i δ).symm.trans ?_
    rw [hri]
    exact ht δ
  choose s hs using hf
  have hbs (γ : Δ') : N.map i (b (s γ)) = d γ := (hb _).trans (congrArg d (hs γ))
  let c : CrossedCocycle ((φ B).comp η') :=
    { toFun γ := b (s γ)
      map_mul' γ δ := hi <| by
        rw [hbs, d.apply_mul, map_mul, hbs, MonoidHom.comp_apply, MonoidHom.comp_apply, hφ, hbs] }
  let p : A' ⟶ B := (e'.homEquiv (Y := B)).symm c
  have hp : p ≫ i = 𝟙 A' := e'.homEquiv.injective <| CrossedCocycle.ext fun γ ↦ by
    refine (homEquiv_comp_apply N φ hφ e' p i γ).trans ?_
    refine (congrArg (fun c : CrossedCocycle ((φ B).comp η') ↦ N.map i (c γ))
      ((e'.homEquiv (Y := B)).apply_symm_apply c)).trans ?_
    exact hbs γ
  intro x
  obtain ⟨y, hy⟩ := (p.hom x).property
  exact ⟨y, hy.trans (congrArg (fun q : A' ⟶ A' ↦ q.hom x) hp)⟩

variable {H : Type a} [CommRing H] [_root_.HopfAlgebra k H]
  (ν : HopfAlgebra.pointsFunctor (R := k) (H := H) ⟶ N) (h : ∀ δ, η' (f δ) = η δ)

include h

/-- The restriction of crossed cocycles commutes with the gauge action on points. -/
theorem gaugeAction_act_comp {S : CommAlgCat.{a} k} (p : A' ⟶ S) (g : WithConv (H →ₐ[k] S)) :
    ((gaugeAction N φ hφ ν η' e').act p.hom g).comp t.hom =
      (gaugeAction N φ hφ ν η e).act (p.hom.comp t.hom) g := by
  have key (n : N.obj S) (c : CrossedCocycle ((φ S).comp η)) (c' : CrossedCocycle ((φ S).comp η'))
      (δ : Δ) (hc : c δ = c' (f δ)) : (n • c') (f δ) = (n • c) δ := by
    simp [hc, h]
  have hact : t ≫ CommAlgCat.ofHom ((gaugeAction N φ hφ ν η' e').act p.hom g) =
      CommAlgCat.ofHom ((gaugeAction N φ hφ ν η e).act (t ≫ p).hom g) :=
    e.homEquiv.injective <| CrossedCocycle.ext fun δ ↦ by
      refine (homEquiv_comp_apply_of_homEquiv_apply_eq N φ hφ e e' ht _ δ).trans ?_
      refine (congrArg (fun c : CrossedCocycle ((φ S).comp η') ↦ c (f δ))
        (homEquiv_gaugeAction_act N φ hφ ν η' e' p g)).trans ?_
      refine Eq.trans ?_ (congrArg (fun c : CrossedCocycle ((φ S).comp η) ↦ c δ)
        (homEquiv_gaugeAction_act N φ hφ ν η e (t ≫ p) g)).symm
      exact key _ _ _ δ (homEquiv_comp_apply_of_homEquiv_apply_eq N φ hφ e e' ht p δ)
  exact congrArg CommAlgCat.Hom.hom hact

/-- The restriction of crossed cocycles is compatible with the gauge coactions. -/
theorem gaugeAction_coactAlgHom_comp :
    (gaugeAction N φ hφ ν η' e').coactAlgHom.comp t.hom =
      (Algebra.TensorProduct.map t.hom (AlgHom.id k H)).comp
        (gaugeAction N φ hφ ν η e).coactAlgHom := by
  rw [NaturalAction.coactAlgHom_def (gaugeAction N φ hφ ν η' e')]
  refine (gaugeAction_act_comp N φ hφ e e' ht ν h
    (CommAlgCat.ofHom
      (Algebra.TensorProduct.includeLeft : A' →ₐ[k] TensorProduct k A' H)) _).trans ?_
  rw [NaturalAction.act_eq_lift_comp_coactAlgHom]
  congr 1
  ext <;> simp

end TauCeti.crossedCocycleFunctor
