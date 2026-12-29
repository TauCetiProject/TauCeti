/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Coaction

/-!
# Restriction of crossed cocycles on coordinate rings

Let `Δ` and `Δ'` be monoids that act on a group functor `N` on commutative `k`-algebras, and let
`f : Δ → Δ'` be a map. For the statements on the gauge action, both actions come from an action of
a monoid `Q` on `N`, and `f` commutes with the maps to `Q`. Suppose that `Spec A` and `Spec A'`
represent the crossed cocycles of `Δ` and of `Δ'` with values in `N`. A homomorphism `t : A → A'`
corresponds to a morphism `Spec A' → Spec A`. This file treats the homomorphism `t` that
corresponds to the restriction of crossed cocycles along `f`. The hypothesis on `t` is that it
classifies the restriction of the universal crossed cocycle of `Δ'`.

If `f` is surjective and `N` preserves injective maps, then `t` is surjective. So the crossed
cocycles of `Δ'` form a closed subscheme of the crossed cocycles of `Δ`. The restriction also
commutes with the gauge action.

## Main results

* `CategoryTheory.Functor.CorepresentableBy.homEquiv_symm_hom_homEquiv_id_apply`: the point of a
  crossed cocycle on the coordinates of the universal crossed cocycle.
* `TauCeti.crossedCocycleFunctor.comapHom_hom_homEquiv_id_apply`: the restriction along a
  homomorphism on the coordinates of the universal crossed cocycle.
* `TauCeti.crossedCocycleFunctor.surjective_of_homEquiv_apply_eq`: the restriction along a
  surjective map is surjective on coordinate rings.
* `TauCeti.crossedCocycleFunctor.surjective_algebraMap_of_subsingleton`: the coordinate ring of
  the crossed cocycles of a trivial monoid is a quotient of the base ring.
* `TauCeti.crossedCocycleFunctor.gaugeAction_coactAlgHom_comp`: the restriction is a homomorphism
  of comodule algebras for the gauge coactions.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3.
-/

public section

open CategoryTheory WithConv

universe u v w w' a b

namespace TauCeti.crossedCocycleFunctor

open ComoduleAlgebra

section Coordinates

variable {k : Type u} [CommRing k] {H : Type a} [Semiring H] [_root_.HopfAlgebra k H]
  {Γ : Type w} [Monoid Γ] {Δ : Type w'} [Monoid Δ]
  {φ : ∀ R, Γ →* MulAut ((HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{b} k⦄ (g : R ⟶ T) (γ : Γ)
    (n : (HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R),
    (HopfAlgebra.pointsFunctor (R := k) (H := H)).map g (φ R γ n) =
      φ T γ ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map g n)}
  {ψ : ∀ R, Δ →* MulAut ((HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R)}
  {hψ : ∀ ⦃R T : CommAlgCat.{b} k⦄ (g : R ⟶ T) (δ : Δ)
    (n : (HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R),
    (HopfAlgebra.pointsFunctor (R := k) (H := H)).map g (ψ R δ n) =
      ψ T δ ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map g n)}
  {D D' : CommAlgCat.{b} k}
  (E : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H)) ψ
    hψ).CorepresentableBy D)
  (E' : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ
    hφ).CorepresentableBy D')
  (f : Δ →* Γ) (h : ∀ R, (φ R).comp f = ψ R)

/-- The point of a crossed cocycle `c` with values in `R` sends the coordinate `x` of the universal
crossed cocycle at `δ` to the coordinate `x` of `c δ`. -/
@[simp]
theorem _root_.CategoryTheory.Functor.CorepresentableBy.homEquiv_symm_hom_homEquiv_id_apply
    {R : CommAlgCat.{b} k} (c : CrossedCocycle (ψ R)) (δ : Δ) (x : H) :
    ((E.homEquiv (Y := R)).symm c).hom (WithConv.ofConv (A := H →ₐ[k] D)
        (DFunLike.coe (F := CrossedCocycle (ψ D)) (E.homEquiv (𝟙 D)) δ) x) =
      WithConv.ofConv (A := H →ₐ[k] R) (c δ) x := by
  obtain ⟨p, rfl⟩ := (E.homEquiv (Y := R)).surjective c
  rw [Equiv.symm_apply_apply]
  refine (HopfAlgebra.pointsFunctor_map_apply_apply p _ x).symm.trans ?_
  refine congrArg (fun y : WithConv (H →ₐ[k] R) ↦ y.ofConv x) ?_
  -- The functor of crossed cocycles maps by change of coefficients along the map of points.
  exact ((congrArg (fun z : CrossedCocycle (ψ R) ↦ z δ) (E.homEquiv_eq p)).trans
    (CrossedCocycle.map_apply _ (hψ p) _ δ)).symm

/-- Restriction along `f` sends the coordinate `x` of the universal crossed cocycle of `Δ` at `δ` to
the coordinate `x` of the universal crossed cocycle of `Γ` at `f δ`. -/
@[simp]
theorem comapHom_hom_homEquiv_id_apply (δ : Δ) (x : H) :
    (comapHom E E' f h).hom (WithConv.ofConv (A := H →ₐ[k] D)
        (DFunLike.coe (F := CrossedCocycle (ψ D)) (E.homEquiv (𝟙 D)) δ) x) =
      WithConv.ofConv (A := H →ₐ[k] D')
        (DFunLike.coe (F := CrossedCocycle (φ D')) (E'.homEquiv (𝟙 D')) (f δ)) x :=
  (HopfAlgebra.pointsFunctor_map_apply_apply _ _ x).symm.trans
    (congrArg (fun p : WithConv (H →ₐ[k] D') ↦ p.ofConv x)
      (map_comapHom_homEquiv_id_apply E E' f h δ))

end Coordinates

variable {k : Type u} [CommRing k] (N : CommAlgCat.{a} k ⥤ GrpCat.{a})
  {Δ : Type w} [Monoid Δ] {Δ' : Type w'} [Monoid Δ']

section Surjective

variable (ψ : ∀ R, Δ →* MulAut (N.obj R))
  (hψ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (f : R ⟶ T) (δ : Δ) (n : N.obj R),
    N.map f (ψ R δ n) = ψ T δ (N.map f n))
  (ψ' : ∀ R, Δ' →* MulAut (N.obj R))
  (hψ' : ∀ ⦃R T : CommAlgCat.{a} k⦄ (f : R ⟶ T) (δ : Δ') (n : N.obj R),
    N.map f (ψ' R δ n) = ψ' T δ (N.map f n))
  {A A' : CommAlgCat.{a} k}
  (e : (crossedCocycleFunctor N ψ hψ).CorepresentableBy A)
  (e' : (crossedCocycleFunctor N ψ' hψ').CorepresentableBy A')
  {f : Δ → Δ'} {t : A ⟶ A'}
  (ht : ∀ δ, DFunLike.coe (F := CrossedCocycle (ψ A')) (e.homEquiv t) δ =
    DFunLike.coe (F := CrossedCocycle (ψ' A')) (e'.homEquiv (𝟙 A')) (f δ))

include ht

/-- **Restriction along a surjective map is a closed immersion.** Let `t : A ⟶ A'` classify
the restriction of the universal crossed cocycle along a surjective map `f`. If the group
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
  have hri : r ≫ i = t := CommAlgCat.hom_ext (AlgHom.val_comp_rangeRestrict t.hom)
  have hi : Function.Injective (N.map i) := hN i Subtype.val_injective
  let d : CrossedCocycle (ψ' A') := e'.homEquiv (𝟙 A')
  let b : CrossedCocycle (ψ B) := e.homEquiv r
  have hb (δ : Δ) : N.map i (b δ) = d (f δ) := by
    refine (homEquiv_comp_apply _ _ _ e r i δ).symm.trans ?_
    rw [hri]
    exact ht δ
  choose s hs using hf
  have hbs (γ : Δ') : N.map i (b (s γ)) = d γ := (hb _).trans (congrArg d (hs γ))
  let c : CrossedCocycle (ψ' B) :=
    { toFun γ := b (s γ)
      map_mul' γ δ := hi <| by
        rw [hbs, d.apply_mul, map_mul, hbs, hψ', hbs] }
  let p : A' ⟶ B := (e'.homEquiv (Y := B)).symm c
  have hp : p ≫ i = 𝟙 A' := e'.homEquiv.injective <| CrossedCocycle.ext fun γ ↦ by
    refine (homEquiv_comp_apply _ _ _ e' p i γ).trans ?_
    refine (congrArg (fun c : CrossedCocycle (ψ' B) ↦ N.map i (c γ))
      ((e'.homEquiv (Y := B)).apply_symm_apply c)).trans ?_
    exact hbs γ
  intro x
  obtain ⟨y, hy⟩ := (p.hom x).property
  exact ⟨y, hy.trans (congrArg (fun q : A' ⟶ A' ↦ q.hom x) hp)⟩

end Surjective

/-- A trivial monoid has only one crossed cocycle. So the structure map of an algebra `A` that
represents its crossed cocycles is surjective. -/
theorem surjective_algebraMap_of_subsingleton {k : Type u} [CommRing k]
    (N : CommAlgCat.{u} k ⥤ GrpCat.{u}) {Γ : Type w} [Monoid Γ] [Subsingleton Γ]
    (α : ∀ R, Γ →* MulAut (N.obj R))
    (hα : ∀ ⦃R S : CommAlgCat.{u} k⦄ (f : R ⟶ S) (γ : Γ) (n : N.obj R),
      N.map f (α R γ n) = α S γ (N.map f n))
    {A : CommAlgCat.{u} k} (e : (crossedCocycleFunctor N α hα).CorepresentableBy A) :
    Function.Surjective (algebraMap k A) := fun x ↦ by
  -- The unit cocycle gives a retraction `ε` of the structure map.
  let ε : A ⟶ .of k k := (e.homEquiv (Y := .of k k)).symm (1 : CrossedCocycle (α (.of k k)))
  have hε : ε ≫ CommAlgCat.ofHom (Algebra.ofId k A) = 𝟙 A :=
    e.homEquiv.injective <| CrossedCocycle.ext fun γ ↦ by
      rw [Subsingleton.elim γ 1]
      exact (CrossedCocycle.apply_one _).trans (CrossedCocycle.apply_one _).symm
  exact ⟨ε.hom x, congrArg (fun q : A ⟶ A ↦ q.hom x) hε⟩

variable {Q : Type v} [Monoid Q] (φ : ∀ R, Q →* MulAut (N.obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (f : R ⟶ T) (q : Q) (n : N.obj R),
    N.map f (φ R q n) = φ T q (N.map f n))
  {η : Δ →* Q} {η' : Δ' →* Q} {A A' : CommAlgCat.{a} k}
  (e : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η)
    fun _ _ f δ n ↦ hφ f (η δ) n).CorepresentableBy A)
  (e' : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η')
    fun _ _ f δ n ↦ hφ f (η' δ) n).CorepresentableBy A')

variable {f : Δ → Δ'} {t : A ⟶ A'}
  (ht : ∀ δ, DFunLike.coe (F := CrossedCocycle ((φ A').comp η)) (e.homEquiv t) δ =
    DFunLike.coe (F := CrossedCocycle ((φ A').comp η')) (e'.homEquiv (𝟙 A')) (f δ))

include ht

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
      refine (homEquiv_comp_apply_of_homEquiv_apply_eq N _ _ _ _ e e' ht _ δ).trans ?_
      refine (congrArg (fun c : CrossedCocycle ((φ S).comp η') ↦ c (f δ))
        (homEquiv_gaugeAction_act N φ hφ ν η' e' p g)).trans ?_
      refine Eq.trans ?_ (congrArg (fun c : CrossedCocycle ((φ S).comp η) ↦ c δ)
        (homEquiv_gaugeAction_act N φ hφ ν η e (t ≫ p) g)).symm
      exact key _ _ _ δ (homEquiv_comp_apply_of_homEquiv_apply_eq N _ _ _ _ e e' ht p δ)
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
