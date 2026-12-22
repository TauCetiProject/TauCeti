/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.RationalPoint.ClosedPoint

/-!
# Closed points of smooth curves

On a smooth curve, the closed points of a given degree are the codimension-one points
with that residue degree.
-/

public section

open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] (d : ℕ)

/-- The points of codimension one and residue degree `d` on a smooth curve are precisely its
closed points of degree `d`. -/
def residueDegreeCodimensionOneEquivClosedPoints :
    {x : CodimensionOnePoint X // f.residueDegree x = d} ≃ f.closedPointsOfDegree d where
  toFun x := ⟨x.val, f.mem_closedPointsOfDegree_iff.mpr
    ⟨x.val.isClosed_singleton_of_relativeDimensionLE f, x.property⟩⟩
  invFun x := by
    obtain ⟨hclosed, hdegree⟩ := f.mem_closedPointsOfDegree_iff.mp x.property
    exact ⟨⟨x.val, coheight_eq_of_isClosed_of_smoothOfRelativeDimension f hclosed⟩, hdegree⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- The forward equivalence preserves the underlying point. -/
@[simp]
theorem residueDegreeCodimensionOneEquivClosedPoints_apply_val
    (x : {x : CodimensionOnePoint X // f.residueDegree x = d}) :
    (f.residueDegreeCodimensionOneEquivClosedPoints d x).val = x.val.val := by
  unfold residueDegreeCodimensionOneEquivClosedPoints
  rfl

/-- The inverse equivalence preserves the underlying point. -/
@[simp]
theorem residueDegreeCodimensionOneEquivClosedPoints_symm_apply_val (x : f.closedPointsOfDegree d) :
    ((f.residueDegreeCodimensionOneEquivClosedPoints d).symm x).val.val = x.val := by
  unfold residueDegreeCodimensionOneEquivClosedPoints
  rfl

end AlgebraicGeometry.Scheme.Hom
