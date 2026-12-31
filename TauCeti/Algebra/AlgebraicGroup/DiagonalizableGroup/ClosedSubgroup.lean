/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.EssentialImage
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.Bialgebra.GroupLike.Map
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Comap
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation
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
* `TauCeti.DiagonalizableGroup.quotientBialgEquivOfKerOfSurjectiveEq`: conversely, the coordinate
  ring of a closed subgroup cut out by the kernel of a surjective map onto `k[X]` is `k[X]`.
* `TauCeti.DiagonalizableGroup.moduleFinite_quotient_iff_finite`: such a closed subgroup is finite
  exactly when `X` is.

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

/-- **The coordinate ring of a closed diagonalizable subgroup.** If the closed subgroup cut out by
`J` is the image of a closed immersion of the diagonalizable group with character group `X`, given
by a surjective coordinate map `π` onto `R[X]`, then `π` identifies its coordinate ring with `R[X]`.
In contrast to `CommHopfAlgCat.Hom.quotientIsoOfKerOfSurjectiveEq`, the group `X` may lie in any
universe. -/
noncomputable def quotientBialgEquivOfKerOfSurjectiveEq :
    (H ⧸ J.toIdeal) ≃ₐc[R] MonoidAlgebra R X :=
  have hker : RingHom.ker π.toAlgHom.toRingHom = J.toIdeal :=
    (HopfIdeal.kerOfSurjective_toIdeal π hπ).symm.trans (congrArg HopfIdeal.toIdeal hJ)
  .ofBijective (Bialgebra.Quotient.liftBialgHom _ π hker.ge)
    ⟨Bialgebra.Quotient.liftBialgHom_injective _ _ _ hker.le, fun y ↦ by
      obtain ⟨f, hf⟩ := hπ y
      exact ⟨Ideal.Quotient.mk _ f, (Bialgebra.Quotient.liftBialgHom_mk _ _ _ f).trans hf⟩⟩

/-- The identification of the coordinate ring of the closed subgroup with `R[X]` sends the
restriction of a function `f` to `π f`. -/
@[simp]
theorem quotientBialgEquivOfKerOfSurjectiveEq_mk (f : H) :
    quotientBialgEquivOfKerOfSurjectiveEq π hπ hJ (Ideal.Quotient.mk _ f) = π f :=
  -- By definition the equivalence is the map that `π` induces on the quotient.
  Bialgebra.Quotient.liftBialgHom_mk _ _ _ f

/-- The inverse identification sends `π f` to the restriction of `f`. -/
@[simp]
theorem quotientBialgEquivOfKerOfSurjectiveEq_symm_apply (f : H) :
    (quotientBialgEquivOfKerOfSurjectiveEq π hπ hJ).symm (π f) = Ideal.Quotient.mk _ f := by
  rw [← quotientBialgEquivOfKerOfSurjectiveEq_mk π hπ hJ, BialgEquiv.symm_apply_apply]

include π hπ hJ in
/-- **A closed diagonalizable subgroup is finite exactly when its character group is.** -/
theorem moduleFinite_quotient_iff_finite [Nontrivial R] :
    Module.Finite R (H ⧸ J.toIdeal) ↔ Finite X := by
  let e := (quotientBialgEquivOfKerOfSurjectiveEq π hπ hJ).toAlgEquiv.toLinearEquiv.trans
    (MonoidAlgebra.coeffLinearEquiv R)
  refine (e.toLinearMap.finite_iff_of_bijective e.bijective).trans ?_
  simp [Module.finite_finsupp_self_iff, not_subsingleton R]

end CommRing

end DiagonalizableGroup

end TauCeti
