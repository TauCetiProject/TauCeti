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
# The determinant of the representation on points

For a finite free comodule the determinant of the action on points is the value of an
algebraic character. We identify `Representation.detChar` for `pointsRepresentation` and
`basePointsRepresentation` with the `characterValue` of `TauCeti.Comodule.determinantGroupLike`
from `TauCeti.Algebra.Coalgebra.Comodule.Character`. This lets us apply results on algebraic
characters, including continuity over topological rings, to determinants.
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

/-- The determinant character of the action of the `k`-points on `M` is obtained by
evaluating the algebraic character `determinantGroupLike k H M` on those points. -/
theorem detChar_basePointsRepresentation :
    Representation.detChar (basePointsRepresentation (R := k) (H := H) M) =
      (determinantGroupLike k H M).characterValue k := by
  rw [← detChar_pointsRepresentation]
  ext g
  rw [Representation.coe_detChar_apply, Representation.coe_detChar_apply,
    basePointsRepresentation_eq_conj_endOfPoint, pointsRepresentation_apply,
    LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]

end Hopf

end TauCeti.Comodule
