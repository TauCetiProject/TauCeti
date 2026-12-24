/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction
public import TauCeti.RepresentationTheory.Charpoly

/-!
# The determinant character of a finite free comodule

Evaluate the determinant at the universal point of an affine group. This gives an
algebraic character independent of any choice of basis. At an algebra-valued point
its value is the determinant of the action on the scalar extension. At a base-valued
point one can instead take the determinant on the original module.
-/

public noncomputable section

open Module TensorProduct WithConv

namespace TauCeti.Comodule

variable {R H M A ι : Type*} [CommRing H] [CommRing A]

section Matrix

variable [CommSemiring R] [Algebra R A] [Algebra R H] [Coalgebra R H]
  [AddCommMonoid M] [Module R M] [Comodule R H M]
  [Fintype ι] [DecidableEq ι]

/-- Evaluating the determinant of the coefficient matrix at a point amounts to taking
the determinant of the action of the point. -/
theorem map_det_coefficientMatrix (b : Basis ι R M) (g : H →ₐ[R] A) :
    g (coefficientMatrix (C := H) b).det = LinearMap.det (endOfPoint M g) := by
  rw [← LinearMap.det_toMatrix (b.baseChange A), toMatrix_endOfPoint]
  exact g.toRingHom.map_det _

/-- The determinant of the coefficient matrix is independent of the chosen basis. -/
theorem det_coefficientMatrix (b : Basis ι R M) :
    (coefficientMatrix (C := H) b).det = LinearMap.det (endOfPoint M (AlgHom.id R H)) :=
  map_det_coefficientMatrix b (AlgHom.id R H)

end Matrix

variable [CommRing R] [Algebra R A]

section Bialgebra

variable [Bialgebra R H] [AddCommMonoid M] [Module R M] [Comodule R H M]
  [Module.Free R M] [Module.Finite R M]

variable (R H M) in
/-- The determinant character as a group-like element, defined using the universal point. -/
def determinantCharacter : _root_.GroupLike R H :=
  ⟨LinearMap.det (endOfPoint M (AlgHom.id R H)), by
    classical
    rw [← det_coefficientMatrix (Module.Free.chooseBasis R M)]
    exact isGroupLikeElem_det_coefficientMatrix _⟩

/-- Compute the determinant character in any finite basis. -/
theorem val_determinantCharacter [Fintype ι] [DecidableEq ι] (b : Basis ι R M) :
    (determinantCharacter R H M).val = (coefficientMatrix (C := H) b).det :=
  (det_coefficientMatrix b).symm

variable (M) in
/-- The determinant character evaluates to the determinant of the extended action. -/
@[simp]
theorem apply_determinantCharacter (g : H →ₐ[R] A) :
    g (determinantCharacter R H M).val = LinearMap.det (endOfPoint M g) := by
  classical
  rw [val_determinantCharacter (Module.Free.chooseBasis R M), map_det_coefficientMatrix]

end Bialgebra

section Hopf

section Extension

variable [HopfAlgebra R H] (M) [AddCommMonoid M] [Module R M] [Comodule R H M]
  [Module.Free R M] [Module.Finite R M]

/-- For any coefficient ring, the determinant of the representation of points is
the value of the algebraic determinant character. -/
theorem detChar_pointsRepresentation :
    (pointsRepresentation (R := R) (H := H) (A := A) M).detChar =
      (determinantCharacter R H M).characterValue A := by
  ext g
  rw [Representation.coe_detChar_apply, pointsRepresentation_apply,
    _root_.GroupLike.val_characterValue, apply_determinantCharacter]

end Extension

variable [HopfAlgebra R H] (M) [AddCommGroup M] [Module R M] [Comodule R H M]
  [Module.Free R M] [Module.Finite R M]

/-- At base-valued points the determinant can be calculated before scalar extension. -/
theorem detChar_basePointsRepresentation :
    Representation.detChar (basePointsRepresentation (R := R) (H := H) M) =
      (determinantCharacter R H M).characterValue R := by
  rw [← detChar_pointsRepresentation]
  ext g
  rw [Representation.coe_detChar_apply, Representation.coe_detChar_apply]
  rw [← LinearMap.det_conj _ (TensorProduct.lid R M)]
  congr 1
  ext m
  simp

end Hopf

end TauCeti.Comodule
