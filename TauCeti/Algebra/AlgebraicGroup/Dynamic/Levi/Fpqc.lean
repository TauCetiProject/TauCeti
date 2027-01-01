/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Sheaf
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.PointwiseQuotient
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Subcanonical

/-!
# The pointwise quotient of the dynamic parabolic on the affine fpqc site

The Levi section lifts every value point over its original algebra. Consequently the quotient
of the parabolic by the kernel of the limit agrees with the Levi on all test algebras, and
already satisfies fpqc descent. The comparison carries the quotient projection to the limit by
`TauCeti.CommHopfAlgCat.pointwiseQuotientProjection_comp_kernelPointwiseQuotientNatTrans`.
The equality `BialgHom.kernelHopfIdeal_parabolicLimitToLeviCoordinateMap` identifies the kernel
ideal with the defining ideal of the dynamic unipotent subgroup inside the parabolic.
-/

public section

open CategoryTheory TauCeti TauCeti.Cocharacter

universe u

namespace BialgHom

variable {R G : Type u} [CommRing R] [CommRing G] [HopfAlgebra R G]
  (l : G →ₐc[R] LaurentPolynomial R)

/-- For a cocharacter of an affine group over a commutative ring, the pointwise quotient of the
parabolic by the kernel of its Levi limit satisfies fpqc descent. -/
theorem isSheaf_parabolicPointwiseQuotient_fpqcTopology :
    Presheaf.IsSheaf (CommAlgCat.fpqcTopology R)
      (unopUnop (CommAlgCat.{u} R) ⋙ CommHopfAlgCat.pointwiseQuotientFunctor
        (CommHopfAlgCat.quotient (.of R G) (parabolicDefiningHopfIdeal l))
        (CommHopfAlgCat.kernelHopfIdeal l.parabolicLimitToLeviCoordinateMap)
        (CommHopfAlgCat.isNormal_kernelHopfIdeal _) ⋙ GrpCat.uliftFunctor.{u + 1, u}) := by
  exact GrothendieckTopology.isSheaf_of_pointsFunctorIso _ (Functor.isoWhiskerRight
    (asIso (CommHopfAlgCat.kernelPointwiseQuotientNatTrans
      l.parabolicLimitToLeviCoordinateMap)).symm
    GrpCat.uliftFunctor.{u + 1, u})

end BialgHom
