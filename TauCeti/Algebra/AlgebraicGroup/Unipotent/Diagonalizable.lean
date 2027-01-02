/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Embedding
public import TauCeti.Algebra.Bialgebra.Equiv
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.GroupLike
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.EssentialImage
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.ClosedImmersion
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Augmentation
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.Algebra.AlgebraicGroup.Unipotent.MultiplicativeType

/-!
# Homomorphisms from diagonalizable groups to unipotent groups are trivial

Over a field, a bialgebra whose group-like elements span it has no nonzero primitive elements
(`TauCeti.Subcoalgebra.eq_zero_of_groupLikeSetSpan_eq_top_of_comul_eq_tmul_add_tmul`). Hence a
coalgebra morphism to such a bialgebra that sends the coefficient matrix of a representation to
an upper-triangular matrix with `1` on the diagonal sends it to the identity matrix
(`Module.Basis.map_coefficientMatrix_eq_one_of_isUpperTriangular_of_groupLikeSetSpan_eq_top`).
More generally over a domain, a group with a faithful upper-unitriangular representation admits
only trivial homomorphisms from diagonalizable groups.

A reduced finite-type affine group over an algebraically closed field whose rational points are
unipotent has a faithful upper-unitriangular representation, whose coefficients and their
antipodes generate its coordinate algebra. Hence every homomorphism into it from a
diagonalizable group is trivial; contravariantly, every bialgebra morphism from its coordinate
algebra to a group-like-spanned bialgebra is the counit followed by the unit. In particular a
diagonalizable closed subgroup of such a unipotent group is trivial, with no reducedness
assumption on the subgroup: this is the scheme-theoretic form, which also sees infinitesimal
subgroups such as `μₚ`.

Over any field, a diagonalizable closed subgroup of an affine group of finite type meets a smooth
unipotent closed subgroup trivially. This is a case of the corresponding statement for groups of
multiplicative type,
`TauCeti.FiniteTypeCommHopfAlgCat.sup_eq_augmentation_of_multiplicativeType_of_unipotent`, which
also covers tori that are not split.

The representation-theoretic input, that a group with a faithful upper-unitriangular
representation admits only trivial homomorphisms from diagonalizable groups, is proved in
`TauCeti.Algebra.AlgebraicGroup.Representation.UpperUnitriangular` (in the `Module.Basis`
namespace).

## Main declarations

In the `TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty` namespace:

* `bialgHom_eq_unit_comp_counit_of_groupLikeSetSpan_eq_top`: a bialgebra morphism from the
  coordinate algebra of a reduced unipotent group to a group-like-spanned bialgebra is the counit
  followed by the unit.
* `algebraMap_bijective_of_groupLikeSetSpan_eq_top_of_surjective` and
  `counitBialgEquivOfGroupLikeSetSpanEqTopOfSurjective`: a diagonalizable closed subgroup of a
  reduced unipotent group is trivial.

In the `TauCeti.FiniteTypeCommHopfAlgCat` namespace:

* `sup_eq_augmentation_of_groupLikeSpanned_of_smoothUnipotent`: a diagonalizable closed subgroup
  meets a smooth unipotent closed subgroup trivially, in the Hopf-ideal form
  `I ⊔ U = augmentation`.
* `comp_mkQuotient_surjective_of_groupLikeSpanned`: a diagonalizable closed subgroup maps by a
  closed immersion to the quotient by a smooth unipotent subgroup.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 14 (unipotent groups) and Theorem 16.33.
* W. C. Waterhouse, *Introduction to Affine Group Schemes* (1979), Chapter 8.
-/

public section

open scoped TensorProduct

universe u v w x

namespace TauCeti

namespace geometricallyUnipotentPointsCommHopfAlgProperty

open Comodule

variable {k : Type u} {H : Type v} {K : Type w} [Field k] [CommRing H] [HopfAlgebra k H]
variable [Ring K] [Bialgebra k K]

/-- **A homomorphism from a diagonalizable group to a reduced unipotent group is trivial.** Over
an algebraically closed field, a bialgebra morphism from the coordinate algebra of a reduced
finite-type affine group with unipotent points to a bialgebra spanned by its group-like elements
is the counit followed by the unit. When the target is a commutative Hopf algebra, it is the
coordinate algebra of a diagonalizable group. -/
theorem bialgHom_eq_unit_comp_counit_of_groupLikeSetSpan_eq_top [IsAlgClosed k]
    [Algebra.FiniteType k H] [IsReduced H]
    (hH : geometricallyUnipotentPointsCommHopfAlgProperty k (CommHopfAlgCat.of k H))
    (hK : Subcoalgebra.groupLikeSetSpan (R := k) (C := K) Set.univ = ⊤)
    (φ : H →ₐc[k] K) :
    φ = (Bialgebra.unitBialgHom k K).comp (Bialgebra.counitBialgHom k H) := by
  obtain ⟨M, n, b, hb, hsurj⟩ :=
    exists_coordinateBialgHom_surjective_of_forall_isUnipotentPoint (forall_isUnipotentPoint hH)
  exact
    b.bialgHom_eq_unit_comp_counit_of_isUpperUnitriangular_of_surjective_of_groupLikeSetSpan_eq_top
      hb hsurj hK φ

/-- **A diagonalizable closed subgroup of a reduced unipotent group is trivial**, over an
algebraically closed field. If a surjective bialgebra morphism `H → K` exhibits the group
represented by `K` as a closed subgroup, and `K` is spanned by its group-like elements, then `K`
is the base field. No reducedness of `K` is assumed. -/
theorem algebraMap_bijective_of_groupLikeSetSpan_eq_top_of_surjective [IsAlgClosed k]
    [Algebra.FiniteType k H] [IsReduced H]
    (hH : geometricallyUnipotentPointsCommHopfAlgProperty k (CommHopfAlgCat.of k H))
    (hK : Subcoalgebra.groupLikeSetSpan (R := k) (C := K) Set.univ = ⊤)
    (φ : H →ₐc[k] K) (hφ : Function.Surjective φ) :
    Function.Bijective (algebraMap k K) := by
  have h := bialgHom_eq_unit_comp_counit_of_groupLikeSetSpan_eq_top hH hK φ
  refine ⟨Bialgebra.algebraMap_injective K, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hφ y
  exact ⟨Bialgebra.counitBialgHom k H x, by simp [h]⟩

/-- The bialgebra form of
`algebraMap_bijective_of_groupLikeSetSpan_eq_top_of_surjective`: a diagonalizable closed subgroup
of a reduced unipotent group over an algebraically closed field is trivial, so the counit of its
coordinate bialgebra is a bialgebra equivalence onto the base field. -/
noncomputable def counitBialgEquivOfGroupLikeSetSpanEqTopOfSurjective [IsAlgClosed k]
    [Algebra.FiniteType k H] [IsReduced H]
    (hH : geometricallyUnipotentPointsCommHopfAlgProperty k (CommHopfAlgCat.of k H))
    (hK : Subcoalgebra.groupLikeSetSpan (R := k) (C := K) Set.univ = ⊤)
    (φ : H →ₐc[k] K) (hφ : Function.Surjective φ) :
    K ≃ₐc[k] k :=
  Bialgebra.counitBialgEquivOfSurjective
    (algebraMap_bijective_of_groupLikeSetSpan_eq_top_of_surjective hH hK φ hφ).2

/-- The triviality equivalence of a diagonalizable closed subgroup is the counit. -/
@[simp]
theorem counitBialgEquivOfGroupLikeSetSpanEqTopOfSurjective_apply [IsAlgClosed k]
    [Algebra.FiniteType k H] [IsReduced H]
    (hH : geometricallyUnipotentPointsCommHopfAlgProperty k (CommHopfAlgCat.of k H))
    (hK : Subcoalgebra.groupLikeSetSpan (R := k) (C := K) Set.univ = ⊤)
    (φ : H →ₐc[k] K) (hφ : Function.Surjective φ) (x : K) :
    counitBialgEquivOfGroupLikeSetSpanEqTopOfSurjective hH hK φ hφ x =
      Coalgebra.counit (R := k) x := by
  rw [counitBialgEquivOfGroupLikeSetSpanEqTopOfSurjective]
  exact Bialgebra.counitBialgEquivOfSurjective_apply _ x

/-- The inverse of the triviality equivalence of a diagonalizable closed subgroup is the
structure map. -/
@[simp]
theorem counitBialgEquivOfGroupLikeSetSpanEqTopOfSurjective_symm_apply [IsAlgClosed k]
    [Algebra.FiniteType k H] [IsReduced H]
    (hH : geometricallyUnipotentPointsCommHopfAlgProperty k (CommHopfAlgCat.of k H))
    (hK : Subcoalgebra.groupLikeSetSpan (R := k) (C := K) Set.univ = ⊤)
    (φ : H →ₐc[k] K) (hφ : Function.Surjective φ) (r : k) :
    (counitBialgEquivOfGroupLikeSetSpanEqTopOfSurjective hH hK φ hφ).symm r =
      algebraMap k K r := by
  rw [counitBialgEquivOfGroupLikeSetSpanEqTopOfSurjective]
  exact Bialgebra.counitBialgEquivOfSurjective_symm_apply _ r

end geometricallyUnipotentPointsCommHopfAlgProperty

end TauCeti

namespace TauCeti.FiniteTypeCommHopfAlgCat

open CategoryTheory

variable {k : Type u} [Field k] (G : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- **A diagonalizable closed subgroup meets a smooth unipotent closed subgroup trivially**,
over any field and scheme-theoretically. If the Hopf ideal `I` cuts out a closed
subgroup whose coordinate algebra is spanned by its group-like elements and `U` cuts out a smooth
unipotent closed subgroup, then `I` and `U` together generate the augmentation ideal. This is the
case of a diagonalizable subgroup and a smooth unipotent one in
`sup_eq_augmentation_of_multiplicativeType_of_unipotent`. -/
theorem sup_eq_augmentation_of_groupLikeSpanned_of_smoothUnipotent {I U : HopfIdeal k G}
    (hI : DiagonalizableGroup.groupLikeSpannedProperty k (quotient G I))
    (hU : smoothUnipotentCommHopfAlgProperty k (quotient G U)) :
    I ⊔ U = HopfIdeal.augmentation k G :=
  sup_eq_augmentation_of_multiplicativeType_of_unipotent hI.multiplicativeType
    ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp hU).2

variable {G} in
/-- **A diagonalizable closed subgroup maps by a closed immersion to the quotient by a smooth
unipotent subgroup**, over any field. Let `π : O(Q) ⟶ O(G)` represent a
homomorphism `G → Q` whose kernel is smooth and unipotent, and let `J` cut out a closed subgroup
`D` of `G` whose coordinate algebra is spanned by its group-like elements.
Then the coordinate map of the composite `D → G → Q` is surjective. This is the case of a
diagonalizable subgroup and a smooth unipotent kernel in
`comp_mkQuotient_surjective_of_multiplicativeType_of_unipotent`. -/
theorem comp_mkQuotient_surjective_of_groupLikeSpanned
    {Q : FiniteTypeCommHopfAlgCat.{u, u} k} (π : Q.obj ⟶ G.obj)
    (hπ : smoothUnipotentCommHopfAlgProperty k (quotient G (CommHopfAlgCat.kernelHopfIdeal π)))
    {J : HopfIdeal k G} (hJ : DiagonalizableGroup.groupLikeSpannedProperty k (quotient G J)) :
    Function.Surjective (π ≫ CommHopfAlgCat.mkQuotient G.obj J).hom :=
  comp_mkQuotient_surjective_of_multiplicativeType_of_unipotent π
    ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp hπ).2 hJ.multiplicativeType

end TauCeti.FiniteTypeCommHopfAlgCat
