/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Yoneda
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.NaturalAction

/-!
# Comodule algebras from actions on corepresentable functors

Let `H` be a commutative bialgebra over a commutative ring `k`, and let `F` be a functor from
commutative `k`-algebras to types that is corepresented by `A`. So `F` is the functor of points of
the affine scheme `Spec A`. A right action of the points of the affine monoid scheme `Spec H` on
`F`, natural in the algebra, is a natural action of `Spec H` on `Spec A` in the sense of
`TauCeti.ComoduleAlgebra.NaturalAction`. So it makes `A` a comodule algebra over `H`.

This is the way to get the coaction when the scheme is known only by its functor of points, and the
representing algebra comes from an existence theorem.

## Main definitions

* `TauCeti.ComoduleAlgebra.NaturalAction.ofCorepresentableBy`: the natural action of `Spec H` on
  `Spec A` that an action on a corepresentable functor gives.

## Main results

* `TauCeti.ComoduleAlgebra.NaturalAction.homEquiv_ofCorepresentableBy_act`: on points, this action
  is the given action on the functor.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§4.a and 4.e.
-/

public section

open CategoryTheory WithConv

universe u w a

namespace TauCeti.ComoduleAlgebra.NaturalAction

variable {k : Type u} [CommRing k] {H : Type a} [CommSemiring H] [Bialgebra k H]
  {F : CommAlgCat.{a} k ⥤ Type w} {A : CommAlgCat.{a} k} (e : F.CorepresentableBy A)
  (act : ∀ S : CommAlgCat.{a} k, F.obj S → WithConv (H →ₐ[k] S) → F.obj S)
  (act_one : ∀ S x, act S x 1 = x)
  (act_mul : ∀ S x g h, act S x (g * h) = act S (act S x g) h)
  (map_act : ∀ {S T : CommAlgCat.{a} k} (f : S ⟶ T) (x : F.obj S) (g : WithConv (H →ₐ[k] S)),
    F.map f (act S x g) = act T (F.map f x) (AlgHom.mapValue f.hom g))

include map_act in
/-- The action on homomorphisms out of `A` is compatible with the change of the algebra. -/
private theorem comp_symm_act {S T : CommAlgCat.{a} k} (f : S ⟶ T) (p : A ⟶ S)
    (g : WithConv (H →ₐ[k] S)) :
    e.homEquiv.symm (act S (e.homEquiv p) g) ≫ f =
      e.homEquiv.symm (act T (e.homEquiv (p ≫ f)) (AlgHom.mapValue f.hom g)) := by
  rw [e.homEquiv_symm_comp, map_act, e.homEquiv_comp]

include map_act in
/-- `comp_symm_act` on the side of the functor, with the composite point and the image of the group
point as variables. -/
private theorem homEquiv_comp_symm_act {S T : CommAlgCat.{a} k} (f : S ⟶ T) (p : A ⟶ S) (q : A ⟶ T)
    (hq : p ≫ f = q) (g : WithConv (H →ₐ[k] S)) (h : WithConv (H →ₐ[k] T))
    (hh : AlgHom.mapValue f.hom g = h) :
    e.homEquiv (e.homEquiv.symm (act S (e.homEquiv p) g) ≫ f) = act T (e.homEquiv q) h := by
  subst hq hh
  rw [comp_symm_act e act map_act, Equiv.apply_symm_apply]

/-- Let `F` be a functor on commutative `k`-algebras that is corepresented by `A`. A right action of
the points of `H` on `F`, natural in the algebra, is a natural action of `Spec H` on `Spec A`. -/
noncomputable def ofCorepresentableBy : NaturalAction k H A where
  act {S} _ _ p g :=
    -- A commutative semiring that is an algebra over a ring is a ring.
    letI := (algebraMap k S).commSemiringToCommRing
    (e.homEquiv.symm (act (.of k S) (e.homEquiv (CommAlgCat.ofHom p)) g)).hom
  act_one {S} _ _ p := by
    let := (algebraMap k S).commSemiringToCommRing
    simp [act_one]
  act_mul {S} _ _ p g h := by
    let := (algebraMap k S).commSemiringToCommRing
    simp [act_mul]
  comp_act {S T} _ _ _ _ f p g := by
    let := (algebraMap k S).commSemiringToCommRing
    let := (algebraMap k T).commSemiringToCommRing
    exact congrArg CommAlgCat.Hom.hom
      (comp_symm_act e act map_act (CommAlgCat.ofHom f) (CommAlgCat.ofHom p) g)

/-- The point of `F` that corresponds to `p · g` is the point of `p`, moved by `g`. -/
@[simp]
theorem homEquiv_ofCorepresentableBy_act {S : CommAlgCat.{a} k} (p : A ⟶ S)
    (g : WithConv (H →ₐ[k] S)) :
    e.homEquiv (CommAlgCat.ofHom
      ((ofCorepresentableBy e act act_one act_mul map_act).act p.hom g)) =
      act S (e.homEquiv p) g := by
  -- The definition uses the ring structure on `S` that comes from `k`. The identity map to the
  -- given ring structure is a homomorphism of algebras, because the two agree on the semiring.
  let R : CommRing S := (algebraMap k S).commSemiringToCommRing
  exact homEquiv_comp_symm_act e act map_act
    (@CommAlgCat.ofHom k _ S S R _ S.commRing _ (AlgHom.id k S))
    (@CommAlgCat.ofHom k _ A S A.commRing _ R _ p.hom) p
    (CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)) g g
    ((AlgHom.mapValue_apply _ _).trans (congrArg toConv (AlgHom.ext fun _ ↦ rfl)))

end TauCeti.ComoduleAlgebra.NaturalAction
