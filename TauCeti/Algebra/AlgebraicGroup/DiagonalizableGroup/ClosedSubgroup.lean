/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.EssentialImage
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.Bialgebra.GroupLike.Map
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Comap
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
import TauCeti.Algebra.Coalgebra.Comodule.Weight.Regular

/-!
# Closed subgroups of diagonalizable affine groups

A finite-type commutative Hopf algebra over a field is the coordinate algebra of a
diagonalizable group exactly when its group-like elements span it. This condition passes to a
Hopf quotient: the quotient morphism is surjective and sends every group-like element to a
group-like element, so the images of the original spanning family span the quotient.

Contravariantly, a Hopf ideal cuts out a closed subgroup of the represented affine group. Thus
the main result is the coordinate-algebra form of the fact that every closed subgroup of a
diagonalizable affine group is diagonalizable.

## Main declarations

* `TauCeti.DiagonalizableGroup.groupLikeSpannedProperty.of_surjective`: a surjective morphism of
  finite-type commutative Hopf algebras preserves the diagonalizable coordinate property.
* `TauCeti.DiagonalizableGroup.groupLikeSpannedProperty.quotient`: every Hopf quotient of a
  diagonalizable coordinate algebra is again diagonalizable.
* `TauCeti.DiagonalizableGroup.groupLikeSpannedProperty.quotient_comap`: the image of a
  diagonalizable closed subgroup under a homomorphism is diagonalizable.
* `TauCeti.DiagonalizableGroup.groupLikeSpannedProperty.quotient_map`: the inverse image of a
  diagonalizable closed subgroup under a closed immersion is diagonalizable.
* `TauCeti.DiagonalizableGroup.groupLikeSpannedProperty.exists_kerOfSurjective_eq`: a closed
  subgroup with diagonalizable coordinate algebra is cut out by the kernel of a surjective
  coordinate map onto a group algebra.
* `BialgHom.groupLikeSetSpan_quotient_kerOfSurjective_eq_top`: over any commutative ring, the
  functions on a closed subgroup `D(X)` are spanned by its characters.
* `BialgHom.baseChangeHopfIdeal_kerOfSurjective_monoidAlgebraBaseChange`: over any commutative
  ring, the closed subgroup `D(X)` commutes with base change.
* `BialgHom.exists_mapDomainBialgHom_comp_eq_of_ker_le`: a homomorphism `D(Y) → G` with image in the
  closed subgroup `D(X)` comes from a homomorphism `X → Y` of characters.
* `TauCeti.DiagonalizableGroup.moduleFinite_quotient_iff_finite`: a closed subgroup cut out by the
  kernel of a surjective coordinate map onto `k[X]` is finite exactly when `X` is.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.9.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace DiagonalizableGroup.groupLikeSpannedProperty

variable (k : Type u) [Field k]

/-- A surjective morphism of finite-type commutative Hopf algebras preserves spanning by
group-like elements. Contravariantly, this is closure of diagonalizable affine groups under
closed subgroups presented by a surjective coordinate morphism. -/
theorem of_surjective (H K : FiniteTypeCommHopfAlgCat.{u, u} k) (f : H ⟶ K)
    (hf : Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom f))
    (hH : DiagonalizableGroup.groupLikeSpannedProperty k H) :
    DiagonalizableGroup.groupLikeSpannedProperty k K := by
  rw [DiagonalizableGroup.groupLikeSpannedProperty_iff] at hH ⊢
  exact CoalgHom.groupLikeSetSpan_eq_top_of_surjective
    (FiniteTypeCommHopfAlgCat.toBialgHom f).toCoalgHom hf hH

/-- Every Hopf quotient of a finite-type diagonalizable coordinate algebra is again a
diagonalizable coordinate algebra. Contravariantly, every closed subgroup cut out by a Hopf ideal
in a diagonalizable affine group is diagonalizable. -/
theorem quotient (H : FiniteTypeCommHopfAlgCat.{u, u} k) (I : HopfIdeal k H)
    (hH : DiagonalizableGroup.groupLikeSpannedProperty k H) :
    DiagonalizableGroup.groupLikeSpannedProperty k
      (FiniteTypeCommHopfAlgCat.quotient H I) := by
  apply of_surjective k H (FiniteTypeCommHopfAlgCat.quotient H I)
    (FiniteTypeCommHopfAlgCat.mkQuotient H I) _ hH
  exact CommHopfAlgCat.mkQuotient_surjective H.obj I

/-- The image of a diagonalizable closed subgroup under a homomorphism is diagonalizable: its
coordinate algebra embeds into that of the subgroup. The homomorphism `Spec G → Spec Q` is given in
coordinates by `π`, the subgroup of `Spec G` is cut out by `J`, and its image in `Spec Q` is cut out
by `J.comap π.hom`. -/
theorem quotient_comap {Q G : FiniteTypeCommHopfAlgCat.{u, u} k} (π : Q.obj ⟶ G.obj)
    {J : HopfIdeal k G}
    (hJ : DiagonalizableGroup.groupLikeSpannedProperty k (FiniteTypeCommHopfAlgCat.quotient G J)) :
    DiagonalizableGroup.groupLikeSpannedProperty k
      (FiniteTypeCommHopfAlgCat.quotient Q (J.comap π.hom)) := by
  rw [DiagonalizableGroup.groupLikeSpannedProperty_iff] at hJ ⊢
  exact CoalgHom.groupLikeSetSpan_eq_top_of_injective (CommHopfAlgCat.quotientMap (J.comap π.hom) J
    π (HopfIdeal.map_le_iff.mpr fun _ ↦ HopfIdeal.mem_comap.mp)).hom.toCoalgHom
    (CommHopfAlgCat.quotientMap_injective_of_comap_le _ J π _
      (HopfIdeal.comap_toIdeal J π.hom).ge) hJ

/-- The inverse image of a diagonalizable closed subgroup under a closed immersion is
diagonalizable. The closed immersion `Spec G → Spec Q` is given by a surjective coordinate map `π`,
the subgroup of `Spec Q` is cut out by `J`, and its inverse image by `J.map π.hom`. -/
theorem quotient_map {Q G : FiniteTypeCommHopfAlgCat.{u, u} k} (π : Q.obj ⟶ G.obj)
    (hπ : Function.Surjective π.hom) {J : HopfIdeal k Q}
    (hJ : DiagonalizableGroup.groupLikeSpannedProperty k (FiniteTypeCommHopfAlgCat.quotient Q J)) :
    DiagonalizableGroup.groupLikeSpannedProperty k
      (FiniteTypeCommHopfAlgCat.quotient G (J.map π.hom)) := by
  let q : FiniteTypeCommHopfAlgCat.quotient Q J ⟶
      FiniteTypeCommHopfAlgCat.quotient G (J.map π.hom) :=
    ObjectProperty.homMk (CommHopfAlgCat.quotientMap J (J.map π.hom) π le_rfl)
  exact of_surjective k _ _ q
    (CommHopfAlgCat.quotientMap_surjective J (J.map π.hom) π le_rfl hπ) hJ

/-- **A diagonalizable closed subgroup is the diagonalizable group of a commutative group.** If
the Hopf ideal `J` cuts out a closed subgroup whose coordinate algebra is spanned by its
group-like elements, then `J` is the kernel of a surjective coordinate map onto the group algebra
`k[X]` of a commutative group `X`, namely the group of group-like elements of the quotient. -/
theorem exists_kerOfSurjective_eq {H : FiniteTypeCommHopfAlgCat.{u, u} k} {J : HopfIdeal k H}
    (hJ : DiagonalizableGroup.groupLikeSpannedProperty k (FiniteTypeCommHopfAlgCat.quotient H J)) :
    ∃ (X : Type u) (_ : CommGroup X) (π : H →ₐc[k] MonoidAlgebra k X)
      (hπ : Function.Surjective π), HopfIdeal.kerOfSurjective π hπ = J := by
  have hspan := (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top (R := k)
    (C := H ⧸ J.toIdeal)).mp ((DiagonalizableGroup.groupLikeSpannedProperty_iff k _).mp hJ)
  let e := GroupLike.evaluationBialgEquiv k (H ⧸ J.toIdeal) hspan
  let π : H →ₐc[k] MonoidAlgebra k (_root_.GroupLike k (H ⧸ J.toIdeal)) :=
    e.symm.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom J.toIdeal)
  have hπ : Function.Surjective π :=
    e.symm.surjective.comp Ideal.Quotient.mk_surjective
  refine ⟨_, inferInstance, π, hπ, HopfIdeal.ext fun x ↦ ?_⟩
  simp [π, Ideal.Quotient.eq_zero_iff_mem]

end DiagonalizableGroup.groupLikeSpannedProperty

namespace DiagonalizableGroup

universe v w x

section CommRing

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H] {J : HopfIdeal R H}
  {X : Type w} [CommGroup X] (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π)
  (hJ : HopfIdeal.kerOfSurjective π hπ = J)

include π hπ hJ in
/-- **A closed diagonalizable subgroup is finite exactly when its character group is.** -/
theorem moduleFinite_quotient_iff_finite [Nontrivial R] :
    Module.Finite R (H ⧸ J.toIdeal) ↔ Finite X := by
  let e := (HopfIdeal.kerLiftBialgEquivOfEq π hπ hJ).toAlgEquiv.toLinearEquiv.trans
    (MonoidAlgebra.coeffLinearEquiv R)
  refine (e.toLinearMap.finite_iff_of_bijective e.bijective).trans ?_
  simp [Module.finite_finsupp_self_iff, not_subsingleton R]

end CommRing

end DiagonalizableGroup

end TauCeti

namespace BialgHom

open TauCeti

/-- The functions on a closed diagonalizable subgroup `D(X)` of an affine group are spanned by its
characters. -/
theorem groupLikeSetSpan_quotient_kerOfSurjective_eq_top {R H X : Type*} [CommRing R]
    [Ring H] [HopfAlgebra R H] [Group X]
    (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π) :
    Subcoalgebra.groupLikeSetSpan (R := R) (C := H ⧸ (HopfIdeal.kerOfSurjective π hπ).toIdeal)
      Set.univ = ⊤ :=
  (Subcoalgebra.groupLikeSetSpan_eq_top_iff_of_coalgEquiv
    (HopfIdeal.kerLiftBialgEquiv π hπ).toCoalgEquiv).mpr (MonoidAlgebra.groupLikeSetSpan_eq_top R X)

/-- **A closed diagonalizable subgroup commutes with base change.** If `π : H → R[X]` presents a
closed diagonalizable subgroup `D(X)` of `G`, then the base change of this subgroup to `S` is the
subgroup `D(X)` of `G_S` presented by the base change `S ⊗ H → S[X]` of `π`. -/
theorem baseChangeHopfIdeal_kerOfSurjective_monoidAlgebraBaseChange {R H X : Type*}
    [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X] (π : H →ₐc[R] MonoidAlgebra R X)
    (hπ : Function.Surjective π) (S : Type*) [CommRing S] [Algebra R S] :
    CommHopfAlgCat.baseChangeHopfIdeal (K := S) (H := _root_.CommHopfAlgCat.of R H)
        (HopfIdeal.kerOfSurjective π hπ) =
      HopfIdeal.kerOfSurjective (π.monoidAlgebraBaseChange S)
        (monoidAlgebraBaseChange_surjective S hπ) := by
  rw [CommHopfAlgCat.baseChangeHopfIdeal_kerOfSurjective]
  ext y
  -- `rw` does not see through the carrier `baseChange H` of `S ⊗ H`, so the lemma is applied.
  refine (HopfIdeal.mem_kerOfSurjective (Bialgebra.TensorProduct.map (.id S S) π) _).trans ?_
  rw [HopfIdeal.mem_kerOfSurjective, monoidAlgebraBaseChange_def, comp_apply,
    BialgEquiv.coe_toBialgHom,
    EmbeddingLike.map_eq_zero_iff (f := MonoidAlgebra.scalarTensorBialgEquiv R S (G := X))]

/-- **Homomorphisms of diagonalizable groups from containment of images.** Let `R` have connected
spectrum, let `π : H → R[X]` be a surjective coordinate map, presenting a closed diagonalizable
subgroup `D(X)` of `G`, and let `f : H → R[Y]` present a homomorphism `D(Y) → G`. If every function vanishing on `D(X)` pulls back
to zero along `D(Y) → G`, then `D(Y) → G` factors through `D(X)`, by the homomorphism `D(Y) → D(X)`
of some homomorphism `X → Y` of characters. -/
theorem exists_mapDomainBialgHom_comp_eq_of_ker_le {R H X Y : Type*} [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] [Ring H] [HopfAlgebra R H] [Group X] [Monoid Y]
    {π : H →ₐc[R] MonoidAlgebra R X} (hπ : Function.Surjective π) {f : H →ₐc[R] MonoidAlgebra R Y}
    (h : ∀ x, π x = 0 → f x = 0) :
    ∃ q : X →* Y, (MonoidAlgebra.mapDomainBialgHom R q).comp π = f := by
  let g := (Bialgebra.Quotient.liftBialgHom (HopfIdeal.kerOfSurjective π hπ).toIdeal f fun x hx ↦
    BialgHom.mem_ker_toAlgHom_toRingHom.mpr (h x ((HopfIdeal.mem_kerOfSurjective π hπ).mp hx))).comp
      (HopfIdeal.kerLiftBialgEquiv π hπ).symm.toBialgHom
  obtain ⟨q, hq⟩ := TauCeti.MonoidAlgebra.mapDomainBialgHom_surjective R g
  refine ⟨q, ?_⟩
  ext x
  rw [hq]
  simp [g]

end BialgHom
