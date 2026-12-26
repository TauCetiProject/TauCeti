/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Coaction
public import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Functor

/-!
# The gauge coaction on tuples

The crossed cocycles of the free group on `I` with values in a group functor `N` are the `I`-tuples
of points of `N`. This file gives the gauge coaction of an affine group `Spec H` on these tuples in
coordinates.

## Main results

* `TauCeti.crossedCocycleFunctor.homEquiv_gaugeAction_act_apply`: the gauge action on tuples, in
  coordinates.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3.
-/

public section

open CategoryTheory

universe u v w a

namespace TauCeti.crossedCocycleFunctor

variable {k : Type u} [CommRing k] {H : Type a} [CommRing H] [_root_.HopfAlgebra k H]
  {Q : Type v} [Monoid Q] (N : CommAlgCat.{a} k ⥤ GrpCat.{a})
  (φ : ∀ R, Q →* MulAut (N.obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (f : R ⟶ T) (q : Q) (n : N.obj R),
    N.map f (φ R q n) = φ T q (N.map f n))
  (ν : HopfAlgebra.pointsFunctor (R := k) (H := H) ⟶ N)
  {I : Type w} (η : FreeGroup I →* Q) {T : CommAlgCat.{a} k}
  (E : (FunctorToTypes.pi fun _ : I ↦ N ⋙ forget _root_.GrpCat).CorepresentableBy T)

/-- **The gauge action on tuples.** Let `Spec T` represent the `I`-tuples of points of `N`, and
hence the crossed cocycles of the free group on `I`. The coaction of the gauge action sends the
tuple `x` of a point `p` and a point `g` of `Spec H` to the tuple with `i`-th entry
`(ν g)⁻¹ * x i * φ (η (of i)) (ν g)`. -/
@[simp]
theorem homEquiv_gaugeAction_act_apply {S : CommAlgCat.{a} k} (p : T ⟶ S)
    (g : WithConv (H →ₐ[k] S)) (i : I) :
    E.homEquiv (CommAlgCat.ofHom ((gaugeAction N φ hφ ν η (E.ofIso (freeGroupIso N
        (fun R ↦ (φ R).comp η)
          fun _ _ f δ n ↦ hφ f (η δ) n).symm)).act p.hom g)) i =
      letI x : N.obj S := E.homEquiv p i
      ((ν.app S).hom g)⁻¹ * x * φ S (η (FreeGroup.of i)) ((ν.app S).hom g) := by
  let e := E.ofIso (freeGroupIso N (fun R ↦ (φ R).comp η) fun _ _ f δ n ↦ hφ f (η δ) n).symm
  -- The entries of a tuple are the values of its crossed cocycle on the generators.
  have key (q : T ⟶ S) :
      DFunLike.coe (F := CrossedCocycle ((φ S).comp η)) (e.homEquiv q) (FreeGroup.of i) =
        E.homEquiv q i :=
    (CrossedCocycle.freeGroupEquiv_apply (α := (φ S).comp η) _ i).symm.trans
      (congrFun (freeGroupEquiv_ofIso_freeGroupIso_symm_homEquiv N
        (fun R ↦ (φ R).comp η) (fun _ _ f δ n ↦ hφ f (η δ) n) E q) i)
  refine (key _).symm.trans ?_
  refine (congrArg (fun c : CrossedCocycle ((φ S).comp η) ↦ c (FreeGroup.of i))
    (homEquiv_gaugeAction_act N φ hφ ν η e p g)).trans ?_
  refine (CrossedCocycle.smul_apply _ _ _).trans ?_
  rw [MonoidHom.comp_apply, map_inv, inv_inv]
  exact congrArg (fun x : N.obj S ↦
    ((ν.app S).hom g)⁻¹ * x * φ S (η (FreeGroup.of i)) ((ν.app S).hom g)) (key p)

end TauCeti.crossedCocycleFunctor
