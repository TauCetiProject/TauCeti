/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Reduction
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Congruence.Basic

/-!
# Change of basis for the reduced quadratic orthogonal group

An isometry from `q` to `q'` identifies the reduced coordinate Hopf algebras of their
orthogonal groups. The isomorphism and its inverse commute with the nilradical quotient
maps and act on matrices of points by conjugation after extending scalars.
-/

public section

open CategoryTheory Matrix
open scoped TensorProduct

namespace TauCeti.QuadraticOrthogonal

universe u w

variable {k : Type u} [CommRing k] [IsReduced k] {n : ℕ} {q : QuadraticForm k (Fin n → k)}
variable [let H := coordinateHopfAlgebra k n q
          IsReduced ((H ⧸ nilradical H) ⊗[k] (H ⧸ nilradical H))]
variable (A : Type w) [CommRing A] [Algebra k A]
variable {q' : QuadraticForm k (Fin n → k)}
variable [let H := coordinateHopfAlgebra k n q'
          IsReduced ((H ⧸ nilradical H) ⊗[k] (H ⧸ nilradical H))]

/-- An isometry of forms identifies the reduced coordinate Hopf algebras by descending
`coordinateHopfAlgebraCongr` through the nilradical quotients. -/
noncomputable def reducedCoordinateHopfAlgebraCongr (P : GL (Fin n) k)
    (hP : ∀ x, q' ((P : Matrix (Fin n) (Fin n) k) *ᵥ x) = q x) :
    reducedCoordinateHopfAlgebra k n q ≅ reducedCoordinateHopfAlgebra k n q' :=
  CommHopfAlgCat.quotientIsoOfComapEq (coordinateHopfAlgebraCongr P hP) _ (by
    ext x
    rw [HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_reduction, HopfIdeal.mem_reduction]
    exact IsNilpotent.map_iff (ConcreteCategory.bijective_of_isIso
      (coordinateHopfAlgebraCongr P hP).hom).1)

/-- Change of basis on orthogonal coordinates commutes with quotienting by the nilradical. -/
theorem mkQuotient_comp_reducedCoordinateHopfAlgebraCongr_hom (P : GL (Fin n) k)
    (hP : ∀ x, q' ((P : Matrix (Fin n) (Fin n) k) *ᵥ x) = q x) :
    CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k n q) (HopfIdeal.reduction k _) ≫
        (reducedCoordinateHopfAlgebraCongr P hP).hom =
      (coordinateHopfAlgebraCongr P hP).hom ≫
        CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k n q') (HopfIdeal.reduction k _) := by
  rw [reducedCoordinateHopfAlgebraCongr, CommHopfAlgCat.mkQuotient_comp_quotientIsoOfComapEq_hom]

/-- Inverse change of basis on orthogonal coordinates commutes with the nilradical quotient. -/
theorem mkQuotient_comp_reducedCoordinateHopfAlgebraCongr_inv (P : GL (Fin n) k)
    (hP : ∀ x, q' ((P : Matrix (Fin n) (Fin n) k) *ᵥ x) = q x) :
    CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k n q') (HopfIdeal.reduction k _) ≫
        (reducedCoordinateHopfAlgebraCongr P hP).inv =
      (coordinateHopfAlgebraCongr P hP).inv ≫
        CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k n q) (HopfIdeal.reduction k _) := by
  rw [reducedCoordinateHopfAlgebraCongr, CommHopfAlgCat.mkQuotient_comp_quotientIsoOfComapEq_inv]

/-- Pulling a point of the reduction back along the coordinate isomorphism conjugates its
matrix by `P⁻¹` after extending scalars. -/
theorem reducedPointsHom_mapPointsFunctor_reducedCoordinateHopfAlgebraCongr (P : GL (Fin n) k)
    (hP : ∀ x, q' ((P : Matrix (Fin n) (Fin n) k) *ᵥ x) = q x)
    (p : HopfAlgebra.points (R := k) (H := reducedCoordinateHopfAlgebra k n q')
      (CommAlgCat.of k A)) :
    (reducedPointsHom k n q A ((CommHopfAlgCat.Hom.mapPointsFunctor
        (reducedCoordinateHopfAlgebraCongr P hP).hom).app (CommAlgCat.of k A) p) : GL (Fin n) A) =
      GeneralLinearGroup.map (algebraMap k A) P⁻¹ * (reducedPointsHom k n q' A p : GL (Fin n) A) *
        (GeneralLinearGroup.map (algebraMap k A) P⁻¹)⁻¹ := by
  refine (congrArg Subtype.val (reducedPointsHom_apply k n q A _)).trans ?_
  rw [reducedPointsHom_apply,
    ← CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp _ _ _
      (mkQuotient_comp_reducedCoordinateHopfAlgebraCongr_hom P hP),
    CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply, CommHopfAlgCat.quotientPointsHom]
  -- `quotientPointsHom` is pullback along `mkQuotient` by definition, so both sides now
  -- use the same ambient point of `O(q')` in the unreduced conjugation formula.
  exact pointsMulEquiv_mapPointsFunctor_coordinateHopfAlgebraCongr A P hP _

/-- Pulling a point of the reduction back along the inverse coordinate isomorphism conjugates
its matrix by `P` after extending scalars. -/
theorem reducedPointsHom_mapPointsFunctor_reducedCoordinateHopfAlgebraCongr_inv (P : GL (Fin n) k)
    (hP : ∀ x, q' ((P : Matrix (Fin n) (Fin n) k) *ᵥ x) = q x)
    (p : HopfAlgebra.points (R := k) (H := reducedCoordinateHopfAlgebra k n q)
      (CommAlgCat.of k A)) :
    (reducedPointsHom k n q' A ((CommHopfAlgCat.Hom.mapPointsFunctor
        (reducedCoordinateHopfAlgebraCongr P hP).inv).app (CommAlgCat.of k A) p) : GL (Fin n) A) =
      GeneralLinearGroup.map (algebraMap k A) P * (reducedPointsHom k n q A p : GL (Fin n) A) *
        (GeneralLinearGroup.map (algebraMap k A) P)⁻¹ := by
  refine (congrArg Subtype.val (reducedPointsHom_apply k n q' A _)).trans ?_
  rw [reducedPointsHom_apply,
    ← CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp _ _ _
      (mkQuotient_comp_reducedCoordinateHopfAlgebraCongr_inv P hP),
    CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply, CommHopfAlgCat.quotientPointsHom]
  -- Pullback along `mkQuotient` gives the ambient point of `O(q)` on both sides.
  exact pointsMulEquiv_mapPointsFunctor_coordinateHopfAlgebraCongr_inv A P hP _

end TauCeti.QuadraticOrthogonal
