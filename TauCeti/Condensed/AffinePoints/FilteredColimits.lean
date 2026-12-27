/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.FinitePresentation
public import TauCeti.Condensed.AffinePoints
public import TauCeti.CategoryTheory.Sites.Coherent.Colimits

/-!
# Condensed points of finitely presented affine schemes and filtered colimits

Let `R` be a commutative ring and `B` a finitely presented commutative `R`-algebra. This file
shows that the condensed points of `Spec B` commute with filtered colimits of the coefficient
algebra: for a filtered diagram `j ↦ A j` of condensed commutative `R`-algebras, the condensed set
of points of `Spec B` with values in `colim A j` is the colimit of the condensed sets of points
with values in the `A j` (`TauCeti.preservesFilteredColimits_condensedPoints_obj`).

Over a compact Hausdorff space `S`, the sections of the points are `Hom_R(B, A(S))`, so this is an
instance of `TauCeti.preservesColimitsOfShape_condensedPoints_obj`. Filtered colimits of condensed
commutative algebras are computed sectionwise, because on the coherent site of compact Hausdorff
spaces the sheaf condition is a finite limit condition and filtered colimits of algebras commute
with finite limits (`CategoryTheory.Sheaf.createsColimitsOfShapeCoherent`). The functor
`Hom_R(B, -)` commutes with filtered colimits of algebras because `B` is finitely presented
(`CommAlgCat.isFinitelyPresentable_of_finitePresentation`).

## References

* V. Paškūnas and J. Quast, *On local Galois deformation rings: generalised reductive groups*,
  Appendix A.1.
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace TauCeti

variable {R : Type (u + 1)} [CommRing R]

/-- For a finitely presented commutative `R`-algebra `B`, the condensed points of `Spec B`
commute with filtered colimits of the condensed commutative `R`-algebra of coefficients. -/
instance preservesFilteredColimits_condensedPoints_obj (B : CommAlgCat.{u + 1} R)
    [Algebra.FinitePresentation R B] :
    PreservesFilteredColimits ((condensedPoints R).obj (op B)) where
  preserves_filtered_colimits J _ _ :=
    -- Filtered colimits of condensed algebras are computed sectionwise.
    have := Sheaf.createsColimitsOfShapeCoherent (C := CompHaus.{u})
      (A := CommAlgCat.{u + 1} R) (J := J)
    preservesColimitsOfShape_condensedPoints_obj B

end TauCeti
