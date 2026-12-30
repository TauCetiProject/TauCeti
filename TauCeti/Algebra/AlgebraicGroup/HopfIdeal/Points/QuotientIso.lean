/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Identifying a Hopf quotient with another Hopf algebra from its points

Let `I` be a Hopf ideal of a commutative Hopf algebra `H`, and let `S` be a family of subgroups
of the points of `H` whose members are exactly the points killing `I`. A family of group
isomorphisms `e A : S A ≃* N(A)` with the points of another commutative Hopf algebra `N`, natural
in the value algebra `A`, identifies the functor of points of `H ⧸ I` with that of `N`. Since the
functor of points is fully faithful (`TauCeti.CommHopfAlgCat.pointsFunctor`), this comes from an
isomorphism of Hopf algebras `N ≅ H ⧸ I`.

This is the form-independent part of every identification of a closed subgroup scheme with a
known group scheme by its points: for instance the kernel of the multiplier of a similitude group
scheme, with `I` the kernel Hopf ideal of the multiplier
(`TauCeti.CommHopfAlgCat.quotientPointsSubgroup_kernelHopfIdeal_eq_ker_mapPointsFunctor`).

Over one value algebra `A`, if the points of `H` are identified with a group `G` and those killing
`I` are the ones in a subgroup `S` of `G`, then the points of `H ⧸ I` are identified with `S`.

## Main declarations

* `TauCeti.CommHopfAlgCat.quotientPointsMulEquivOfMemIff`: the points of `H ⧸ I` over `A` as a
  subgroup `S` of a group `G` identified with the points of `H`.
* `TauCeti.CommHopfAlgCat.quotientPointsHom_comp_quotientIsoOfComapEq_hom`: the effect on points of
  the isomorphism of quotients induced by an isomorphism of ambient Hopf algebras.
* `TauCeti.CommHopfAlgCat.quotientPointsIsoOfMulEquiv`: the natural isomorphism of functors of
  points `(H ⧸ I)(-) ≅ N(-)`.
* `TauCeti.CommHopfAlgCat.isoQuotientOfMulEquiv`: the Hopf algebra isomorphism `N ≅ H ⧸ I`,
  with its maps on points (`mapPointsFunctor_isoQuotientOfMulEquiv_hom` and
  `mapPointsFunctor_isoQuotientOfMulEquiv_inv`).
-/

public section

open CategoryTheory WithConv

namespace TauCeti.CommHopfAlgCat

universe u v w

section Subgroup

variable {R : Type u} [CommRing R] (H : _root_.CommHopfAlgCat.{v} R) (I : HopfIdeal R H)
  {A : CommAlgCat.{w} R} {G : Type*} [Group G]
  (e : HopfAlgebra.points (R := R) (H := H) A ≃* G) (S : Subgroup G)
  (hS : ∀ g, g ∈ quotientPointsSubgroup H I A ↔ e g ∈ S)

/-- **The points of a closed subgroup scheme as a subgroup of a known group.** If the `A`-points of
`H` are identified with a group `G` and a point kills the Hopf ideal `I` exactly when its image lies
in the subgroup `S`, then the group of `A`-points of `H ⧸ I` is `S`. -/
noncomputable def quotientPointsMulEquivOfMemIff :
    HopfAlgebra.points (R := R) (H := _root_.CommHopfAlgCat.quotient H I) A ≃* S :=
  (quotientPointsSubgroupIso H I A).groupIsoToMulEquiv.trans
    (Subgroup.congrOfMapEq e (Subgroup.map_equiv_eq_of_forall_mem_iff e fun g ↦ (hS g).symm))

/-- Under `quotientPointsMulEquivOfMemIff` the inclusion of the points of `H ⧸ I` into those of `H`
is the inclusion of `S` into `G`. -/
@[simp]
theorem coe_quotientPointsMulEquivOfMemIff
    (f : HopfAlgebra.points (R := R) (H := _root_.CommHopfAlgCat.quotient H I) A) :
    (quotientPointsMulEquivOfMemIff H I e S hS f : G) = e (quotientPointsHom H I A f) := by
  rw [quotientPointsMulEquivOfMemIff, MulEquiv.trans_apply, Subgroup.coe_congrOfMapEq_apply]
  exact congrArg e (congrArg Subtype.val (quotientPointsSubgroupIso_hom_apply H I A f))

end Subgroup

/-- **Points and isomorphisms of quotients.** Let `e : H ≅ K` be an isomorphism of ambient Hopf
algebras matching the Hopf ideals `J` and `I`. Restricting a point of `K ⧸ I` along the induced
isomorphism `H ⧸ J ≅ K ⧸ I` and including it in the points of `H` is the same as including it in the
points of `K` and restricting along `e`. -/
theorem quotientPointsHom_comp_quotientIsoOfComapEq_hom {R : Type u} [CommRing R]
    {H K : _root_.CommHopfAlgCat.{v} R} (e : H ≅ K) (I : HopfIdeal R K) {J : HopfIdeal R H}
    (hI : I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2 = J)
    (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points (R := R) (H := _root_.CommHopfAlgCat.quotient K I) A) :
    quotientPointsHom H J A (toConv (f.ofConv.comp ((quotientIsoOfComapEq e I hI).hom.hom :
        _root_.CommHopfAlgCat.quotient H J →ₐ[R] _root_.CommHopfAlgCat.quotient K I))) =
      toConv ((quotientPointsHom K I A f).ofConv.comp (e.hom.hom : H →ₐ[R] K)) := by
  rw [quotientPointsHom_apply, quotientPointsHom_apply]
  refine WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_)
  -- Both sides evaluate `f` on the image of `x` in `K ⧸ I`, along the two sides of the square.
  exact congrArg (fun φ : H ⟶ _root_.CommHopfAlgCat.quotient K I ↦ f.ofConv (φ.hom x))
    (mkQuotient_comp_quotientIsoOfComapEq_hom e I hI)

variable {R : Type u} [CommRing R] (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H)
  (S : (A : CommAlgCat.{u} R) → Subgroup (HopfAlgebra.points (R := R) (H := H) A))
  (hS : ∀ (A : CommAlgCat.{u} R) (g : HopfAlgebra.points (R := R) (H := H) A),
    g ∈ quotientPointsSubgroup H I A ↔ g ∈ S A)
  (N : _root_.CommHopfAlgCat.{u} R)
  (e : (A : CommAlgCat.{u} R) → S A ≃* HopfAlgebra.points (R := R) (H := N) A)
  (he : ∀ {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (f : S A),
    e B ⟨AlgHom.mapValue φ.hom (f : HopfAlgebra.points (R := R) (H := H) A),
        le_comap_mapValue_of_forall_mem_iff H I S hS φ f.property⟩ =
      HopfAlgebra.mapPoints φ (e A f))

/-- **The points of a Hopf quotient, identified with those of `N`**: if the points killing `I`
are the members of `S`, and `S` is naturally isomorphic to the functor of points of `N`, then so
is the functor of points of `H ⧸ I`. -/
noncomputable def quotientPointsIsoOfMulEquiv :
    HopfAlgebra.pointsFunctor (R := R) (H := _root_.CommHopfAlgCat.quotient H I) ≅
      HopfAlgebra.pointsFunctor (R := R) (H := N) :=
  (quotientPointsSubgroupRepresentingIso H I S hS).trans
    (NatIso.ofComponents (fun A ↦ (e A).toGrpIso) fun φ ↦ by
      ext f
      exact he φ f)

/-- The point of `N` attached to a point `f` of `H ⧸ I` is `e` of its image among the points of
`H`. -/
theorem quotientPointsIsoOfMulEquiv_hom_app_apply (A : CommAlgCat.{u} R)
    (f : HopfAlgebra.points (R := R) (H := _root_.CommHopfAlgCat.quotient H I) A) :
    (quotientPointsIsoOfMulEquiv H I S hS N e he).hom.app A f =
      e A ⟨quotientPointsHom H I A f,
        (hS A _).1 (quotientPointsHom_mem_quotientPointsSubgroup H I A f)⟩ :=
  -- The forward component is by definition that of the representing isomorphism followed by
  -- `e A`.
  congrArg (e A) (Subtype.ext
    (coe_quotientPointsSubgroupRepresentingIso_hom_app_apply H I S hS A f))

/-- The ambient point underlying the point of `H ⧸ I` attached to a point `g` of `N` is the
member `(e A).symm g` of `S A`. -/
@[simp]
theorem quotientPointsHom_quotientPointsIsoOfMulEquiv_inv_app_apply (A : CommAlgCat.{u} R)
    (g : HopfAlgebra.points (R := R) (H := N) A) :
    quotientPointsHom H I A ((quotientPointsIsoOfMulEquiv H I S hS N e he).inv.app A g) =
      ((e A).symm g : HopfAlgebra.points (R := R) (H := H) A) :=
  -- The inverse component is by definition `(e A).symm` followed by that of the representing
  -- isomorphism.
  quotientPointsHom_quotientPointsSubgroupRepresentingIso_inv_app_apply H I S hS A _

/-- **A Hopf quotient identified with `N` by its points**: the isomorphism of Hopf algebras
`N ≅ H ⧸ I` whose map on points is `quotientPointsIsoOfMulEquiv`. -/
noncomputable def isoQuotientOfMulEquiv : N ≅ _root_.CommHopfAlgCat.quotient H I :=
  (pointsFunctor.preimageIso (quotientPointsIsoOfMulEquiv H I S hS N e he)).unop

/-- On points, `isoQuotientOfMulEquiv` is `quotientPointsIsoOfMulEquiv`. -/
@[simp]
theorem mapPointsFunctor_isoQuotientOfMulEquiv_hom :
    _root_.CommHopfAlgCat.Hom.mapPointsFunctor.{u, u, u}
        (isoQuotientOfMulEquiv H I S hS N e he).hom =
      (quotientPointsIsoOfMulEquiv H I S hS N e he).hom :=
  -- `mapPointsFunctor` of a coordinate morphism is by definition the map of the functor of
  -- points on its opposite, so this is `map_preimage` for that fully faithful functor.
  pointsFunctor.map_preimage (quotientPointsIsoOfMulEquiv H I S hS N e he).hom

/-- On points, the inverse of `isoQuotientOfMulEquiv` is the inverse of
`quotientPointsIsoOfMulEquiv`. -/
@[simp]
theorem mapPointsFunctor_isoQuotientOfMulEquiv_inv :
    _root_.CommHopfAlgCat.Hom.mapPointsFunctor.{u, u, u}
        (isoQuotientOfMulEquiv H I S hS N e he).inv =
      (quotientPointsIsoOfMulEquiv H I S hS N e he).inv :=
  pointsFunctor.map_preimage (quotientPointsIsoOfMulEquiv H I S hS N e he).inv

end TauCeti.CommHopfAlgCat
