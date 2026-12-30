/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.PointwiseQuotient
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Filtration.Representability

/-!
# The pointwise quotient of a split filtered tensor group

For a cocharacter of a flat affine group over a Noetherian ring, the pointwise quotient
of the parabolic by the kernel of the Levi limit is naturally isomorphic to the graded
tensor automorphism functor. The projection takes a filtered automorphism to its action
on graded pieces.

## References

* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*,
  arXiv:1111.1981v4, the split step of Lemma 4.22.
-/

public section

open CategoryTheory TauCeti TauCeti.Cocharacter TauCeti.Tannaka

namespace BialgHom

universe u

variable {k H : Type u} [CommRing k] [IsNoetherianRing k] [CommRing H] [HopfAlgebra k H]
  [Module.Flat k H] (l : H →ₐc[k] LaurentPolynomial k)

/-- For a cocharacter of a flat affine group over a Noetherian ring, the lifted pointwise
quotient of the parabolic by the kernel of its Levi projection is naturally isomorphic
to the graded tensor automorphism functor. -/
noncomputable def parabolicPointwiseQuotientIsoGradedTensorAut :
    CommHopfAlgCat.pointwiseQuotientFunctor
        (CommHopfAlgCat.quotient (.of k H) (parabolicDefiningHopfIdeal l))
        (CommHopfAlgCat.kernelHopfIdeal l.parabolicLimitToLeviCoordinateMap)
        (CommHopfAlgCat.isNormal_kernelHopfIdeal _) ⋙
      GrpCat.uliftFunctor.{u + 1, u} ≅ gradedTensorAutFunctor l := by
  exact Functor.isoWhiskerRight
      (asIso (CommHopfAlgCat.kernelPointwiseQuotientNatTrans l.parabolicLimitToLeviCoordinateMap))
      GrpCat.uliftFunctor.{u + 1, u} ≪≫ gradedTensorAutPointsIso l

/-- Under the pointwise quotient identification, the projection is the graded action. -/
@[simp↓, reassoc (attr := simp↓)]
theorem pointwiseQuotientProjection_comp_parabolicPointwiseQuotientIsoGradedTensorAut_hom :
    Functor.whiskerRight (CommHopfAlgCat.pointwiseQuotientProjection
        (CommHopfAlgCat.quotient (.of k H) (parabolicDefiningHopfIdeal l))
        (CommHopfAlgCat.kernelHopfIdeal l.parabolicLimitToLeviCoordinateMap)
        (CommHopfAlgCat.isNormal_kernelHopfIdeal _)) GrpCat.uliftFunctor.{u + 1, u} ≫
        (parabolicPointwiseQuotientIsoGradedTensorAut l).hom =
      (filteredTensorAutPointsIso l).hom ≫ filteredToGradedTensorAutNatTrans l := by
  rw [parabolicPointwiseQuotientIsoGradedTensorAut, Iso.trans_hom, Functor.isoWhiskerRight_hom,
    asIso_hom]
  rw [← Category.assoc, ← Functor.whiskerRight_comp,
    CommHopfAlgCat.pointwiseQuotientProjection_comp_kernelPointwiseQuotientNatTrans,
    filteredTensorAutPointsIso_hom_comp_filteredToGradedTensorAutNatTrans l]

/-- Composing the represented projection with the inverse recovers the pointwise quotient map. -/
@[simp↓, reassoc (attr := simp↓)]
theorem comp_parabolicPointwiseQuotientIsoGradedTensorAut_inv_eq_pointwiseQuotientProjection :
    Functor.whiskerRight (CommHopfAlgCat.Hom.mapPointsFunctor l.parabolicLimitToLeviCoordinateMap)
      GrpCat.uliftFunctor.{u + 1, u} ≫ (gradedTensorAutPointsIso l).hom ≫
        (parabolicPointwiseQuotientIsoGradedTensorAut l).inv =
      Functor.whiskerRight (CommHopfAlgCat.pointwiseQuotientProjection
        (CommHopfAlgCat.quotient (.of k H) (parabolicDefiningHopfIdeal l))
        (CommHopfAlgCat.kernelHopfIdeal l.parabolicLimitToLeviCoordinateMap)
        (CommHopfAlgCat.isNormal_kernelHopfIdeal _)) GrpCat.uliftFunctor.{u + 1, u} := by
  rw [← Category.assoc, Iso.comp_inv_eq]
  rw [pointwiseQuotientProjection_comp_parabolicPointwiseQuotientIsoGradedTensorAut_hom,
    filteredTensorAutPointsIso_hom_comp_filteredToGradedTensorAutNatTrans]

end BialgHom
