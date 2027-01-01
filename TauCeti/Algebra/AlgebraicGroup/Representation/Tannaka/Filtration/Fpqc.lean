/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Fpqc
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Filtration.PointwiseQuotient

/-!
# The split graded quotient on the affine fpqc site

For a cocharacter of a flat affine group over a Noetherian commutative ring, the pointwise
quotient of the parabolic by the kernel of the Levi limit and the graded tensor automorphism
functor are fpqc sheaves of groups. The pointwise comparison identifies these two sheaves.
-/

public section

open CategoryTheory TauCeti TauCeti.Cocharacter TauCeti.Tannaka

namespace BialgHom

universe u

variable {k H : Type u} [CommRing k] [IsNoetherianRing k] [CommRing H] [HopfAlgebra k H]
  [Module.Flat k H] (l : H →ₐc[k] LaurentPolynomial k)

/-- For a cocharacter of a flat affine group over a Noetherian ring, the graded tensor
automorphisms satisfy affine fpqc descent. -/
theorem isSheaf_gradedTensorAutFunctor_fpqcTopology :
    Presheaf.IsSheaf (CommAlgCat.fpqcTopology k)
      (unopUnop (CommAlgCat.{u} k) ⋙ gradedTensorAutFunctor l) :=
  GrothendieckTopology.isSheaf_of_pointsFunctorIso _ (gradedTensorAutPointsIso l)

/-- For a flat affine group over a Noetherian ring, the fpqc sheaf of pointwise quotients
of the parabolic by the kernel of its Levi limit is isomorphic to the fpqc sheaf of graded
tensor automorphisms. -/
noncomputable def parabolicFpqcQuotientIsoGradedTensorAut :
    (⟨_, l.isSheaf_parabolicPointwiseQuotient_fpqcTopology⟩ :
      Sheaf (CommAlgCat.fpqcTopology k) GrpCat.{u + 1}) ≅
    ⟨_, isSheaf_gradedTensorAutFunctor_fpqcTopology l⟩ :=
  ObjectProperty.isoMk _ (Functor.isoWhiskerLeft (unopUnop (CommAlgCat.{u} k))
    (parabolicPointwiseQuotientIsoGradedTensorAut l))

/-- The fpqc comparison evaluates to the pointwise quotient identification. -/
@[simp]
theorem parabolicFpqcQuotientIsoGradedTensorAut_hom_hom :
    (parabolicFpqcQuotientIsoGradedTensorAut l).hom.hom =
      Functor.whiskerLeft (unopUnop (CommAlgCat.{u} k))
        (parabolicPointwiseQuotientIsoGradedTensorAut l).hom :=
  (rfl)

/-- The inverse fpqc comparison evaluates to the inverse pointwise identification. -/
@[simp]
theorem parabolicFpqcQuotientIsoGradedTensorAut_inv_hom :
    (parabolicFpqcQuotientIsoGradedTensorAut l).inv.hom =
      Functor.whiskerLeft (unopUnop (CommAlgCat.{u} k))
        (parabolicPointwiseQuotientIsoGradedTensorAut l).inv :=
  (rfl)

end BialgHom
