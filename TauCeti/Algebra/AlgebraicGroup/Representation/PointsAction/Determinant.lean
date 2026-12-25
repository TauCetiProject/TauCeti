/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Character
public import TauCeti.RepresentationTheory.Charpoly

/-!
# The determinant character of a finite free comodule

Evaluate the determinant at the universal point of an affine group. This gives an
algebraic character independent of any choice of basis. At an algebra-valued point
its value is the determinant of the action on the scalar extension. At a base-valued
point one can instead take the determinant on the original module.
-/

public noncomputable section

open TensorProduct WithConv

namespace TauCeti.Comodule

variable {R H M A : Type*} [CommRing H] [CommRing A] [CommSemiring R] [Algebra R A]

section Hopf

section Extension

variable [HopfAlgebra R H] (M) [AddCommMonoid M] [Module R M] [Comodule R H M]
  [Module.Free R M] [Module.Finite R M]

/-- For any coefficient ring, the determinant of the representation of points is
the value of the algebraic determinant character. -/
theorem detChar_pointsRepresentation :
    (pointsRepresentation (R := R) (H := H) (A := A) M).detChar =
      (determinantGroupLike R H M).characterValue A := by
  ext g
  rw [Representation.coe_detChar_apply, pointsRepresentation_apply,
    _root_.GroupLike.val_characterValue, apply_determinantGroupLike]

end Extension

variable {k : Type*} [CommRing k] [HopfAlgebra k H] (M) [AddCommGroup M] [Module k M]
  [Comodule k H M] [Module.Free k M] [Module.Finite k M]

/-- At base-valued points the determinant can be calculated before scalar extension. -/
theorem detChar_basePointsRepresentation :
    Representation.detChar (basePointsRepresentation (R := k) (H := H) M) =
      (determinantGroupLike k H M).characterValue k := by
  rw [← detChar_pointsRepresentation]
  ext g
  rw [Representation.coe_detChar_apply, Representation.coe_detChar_apply]
  rw [← LinearMap.det_conj _ (TensorProduct.lid k M)]
  congr 1
  ext m
  simp

end Hopf

end TauCeti.Comodule
