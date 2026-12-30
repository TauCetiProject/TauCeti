/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Limit
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Presheaf

/-!
# The dynamic Levi as a pointwise quotient

For a cocharacter of an affine group over a commutative ring, the pointwise quotient
of its parabolic by the kernel of the limit is naturally isomorphic to the Levi.
-/

public section

open CategoryTheory TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u w

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- The dynamic limit identifies the pointwise quotient by its kernel with the Levi.
The comparison is natural on all test algebras over the base ring. -/
instance isIso_kernelPointwiseQuotientNatTrans_parabolicLimitToLeviCoordinateMap
    (l : H →ₐc[R] LaurentPolynomial R) :
    IsIso (CommHopfAlgCat.kernelPointwiseQuotientNatTrans.{u, u, w}
      l.parabolicLimitToLeviCoordinateMap) := by
  apply CommHopfAlgCat.Hom.isIso_kernelPointwiseQuotientNatTrans
  intro A
  let s := CommHopfAlgCat.quotientMapOfLe (.of R H)
    (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)
  intro y
  refine ⟨(CommHopfAlgCat.Hom.mapPointsFunctor s).app A y, ?_⟩
  rw [← CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply
    l.parabolicLimitToLeviCoordinateMap s A y,
    l.parabolicLimitToLeviCoordinateMap_comp_quotientMapOfLe]
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_id, NatTrans.id_app, GrpCat.id_apply]

end BialgHom
