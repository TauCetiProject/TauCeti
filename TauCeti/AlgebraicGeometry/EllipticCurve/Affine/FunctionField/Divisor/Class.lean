/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.ToClass
public import TauCeti.FieldTheory.FunctionField.Divisor.AffineModel
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber

/-!
# The points of a Weierstrass curve are the degree-zero divisor classes of its function field

The coordinate ring of an affine Weierstrass curve is an affine model of its function field whose
only place at infinity is `TauCeti.Place.infinity`, and that place is rational. The general
affine-model bridge therefore identifies the ideal class group of the coordinate ring with the
degree-zero divisor class group of the function field. Composing with the identification of the
points with that ideal class group gives the points as degree-zero divisor classes.

## Main results

* `WeierstrassCurve.Affine.pointEquivDegreeZeroDivisorClass`: **the points of `W` are the
  degree-zero divisor classes of `F(W)`.**
* `WeierstrassCurve.Affine.val_pointEquivDegreeZeroDivisorClass_some`: that equivalence sends an
  affine point `P` to the class of `(P) - (O)`, and
  `WeierstrassCurve.Affine.val_pointEquivDegreeZeroDivisorClass` reads every point, the point at
  infinity included, through its place.
* `WeierstrassCurve.Affine.val_pointEquivDegreeZeroDivisorClass_sub`: the difference `R - S` of
  two points goes to the class of `(R) - (S)`.
* `WeierstrassCurve.Affine.classNumber_eq_natCard_point`: the class number of `F(W)` is the number
  of points of `W`, the point at infinity included.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.3.4.
* [H. Stichtenoth, *Algebraic Function Fields and Codes*][stichtenoth2009], I.4.
-/

public section

namespace WeierstrassCurve.Affine

open TauCeti AlgebraicGeometry IsDedekindDomain Polynomial

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)
  [IsDedekindDomain W.CoordinateRing]

/-- **The ideal class of a point's place is the class Mathlib's `toClass` takes.** The place of a
point has the point's ideal `⟨X - x, Y - y⟩` underneath it, and `XYIdeal'` is that ideal as an
invertible fractional ideal. -/
@[simp]
theorem classGroupMk_pointPlace {x y : F} (h : W.Nonsingular x y) :
    (CoordinateRing.pointPlace h.left).classGroupMk =
      ClassGroup.mk W.FunctionField (CoordinateRing.XYIdeal' h) := by
  rw [IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk W.FunctionField]
  congr 1
  exact Units.ext (by rw [Units.val_mk0, CoordinateRing.XYIdeal'_eq,
    CoordinateRing.pointPlace_asIdeal])

/-- The class of `(P) - (O)` has degree zero: both places are rational. -/
-- Not `@[simp]`, unlike `classGroupMk_pointPlace` above: `Divisor.degreeClass_divisorClass` and
-- `Divisor.degree_ofPoint` are themselves `@[simp]` and rewrite this left-hand side to a
-- difference of place degrees, so the rule would not be in simp normal form.
theorem degreeClass_divisorClass_pointPlace_sub_infinity {x y : F} (h : W.Equation x y) :
    Divisor.degreeClass W.isFunctionField
        ((Place.orderSystem W.isFunctionField).divisorClass
          (WeilDivisor.ofPoint (Place.ofPrime F W.FunctionField (CoordinateRing.pointPlace h)) -
            WeilDivisor.ofPoint (Place.infinity W))) = 0 := by
  simp [Place.degree_ofPrime, CoordinateRing.pointPlace.finrank_residueField_eq_one]

variable [DecidableEq F]

/-- **The points of `W` are the degree-zero divisor classes of `F(W)`.** The point at infinity is
the trivial class and an affine point `P` is the class of `(P) - (O)`. -/
noncomputable def pointEquivDegreeZeroDivisorClass :
    W.Point ≃+ (Divisor.degreeClass W.isFunctionField).ker :=
  (Point.toClassEquiv (W := W)).trans
    (Divisor.degreeZeroClassGroupEquiv W.CoordinateRing W.isFunctionField
      W.setOf_exists_notMem_integers_eq_singleton_infinity (Place.degree_infinity (W := W))).symm

/-- **An affine point goes to the class of `(P) - (O)`.** This is the computation rule for
`pointEquivDegreeZeroDivisorClass`, whose value is otherwise opaque. -/
@[simp]
theorem val_pointEquivDegreeZeroDivisorClass_some {x y : F} (h : W.Nonsingular x y) :
    (W.pointEquivDegreeZeroDivisorClass (Point.some x y h) :
        (Place.orderSystem W.isFunctionField).ClassGroup) =
      (Place.orderSystem W.isFunctionField).divisorClass
        (WeilDivisor.ofPoint (Place.ofPrime F W.FunctionField (CoordinateRing.pointPlace h.left)) -
          WeilDivisor.ofPoint (Place.infinity W)) := by
  have hsingle := W.setOf_exists_notMem_integers_eq_singleton_infinity
  have hinf : ∃ r : W.CoordinateRing,
      algebraMap W.CoordinateRing W.FunctionField r ∉ (Place.infinity W).integers := by
    rw [Set.ext_iff] at hsingle
    exact (hsingle (Place.infinity W)).mpr rfl
  refine sub_eq_zero.mp (Divisor.eq_zero_of_classGroupHom_eq_zero_of_degreeClass_eq_zero
    W.CoordinateRing W.isFunctionField hsingle (Place.degree_infinity (W := W)) ?_ ?_)
  · rw [map_sub, W.degreeClass_divisorClass_pointPlace_sub_infinity h.left, sub_zero]
    exact AddMonoidHom.mem_ker.mp (W.pointEquivDegreeZeroDivisorClass (Point.some x y h)).property
  · rw [map_sub, sub_eq_zero, ← Divisor.degreeZeroClassGroupEquiv_apply W.CoordinateRing
      W.isFunctionField hsingle (Place.degree_infinity (W := W))]
    simp only [pointEquivDegreeZeroDivisorClass, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
      Point.toClassEquiv_apply, map_sub, Divisor.classGroupHom_divisorClass_ofPoint_ofPrime,
      Divisor.classGroupHom_divisorClass_ofPoint_of_exists_notMem_integers _ hinf, sub_zero]
    exact (W.classGroupMk_pointPlace h).symm

end WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine

open TauCeti AlgebraicGeometry

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]

/-- **Every point goes to the class of `(P) - (O)`**, the point at infinity included: the class
of a point is the class of its place minus the place at infinity. -/
theorem val_pointEquivDegreeZeroDivisorClass (R : W.Point) :
    (W.pointEquivDegreeZeroDivisorClass R : (Place.orderSystem W.isFunctionField).ClassGroup) =
      (Place.orderSystem W.isFunctionField).divisorClass
        (WeilDivisor.pointDifference (W.pointEquivDegreeOnePlace R).val (Place.infinity W)) := by
  cases R with
  | zero =>
    rw [coe_pointEquivDegreeOnePlace_zero, WeilDivisor.pointDifference_self, map_zero,
      ← Point.zero_def, map_zero, ZeroMemClass.coe_zero]
  | some x y hxy =>
    rw [coe_pointEquivDegreeOnePlace_some, val_pointEquivDegreeZeroDivisorClass_some,
      WeilDivisor.pointDifference]

/-- **A difference of points goes to the class of `(R) - (S)`**: the class of `R - S` is the
class of the place of `R` minus the place of `S`. -/
theorem val_pointEquivDegreeZeroDivisorClass_sub (R S : W.Point) :
    (W.pointEquivDegreeZeroDivisorClass (R - S) :
        (Place.orderSystem W.isFunctionField).ClassGroup) =
      (Place.orderSystem W.isFunctionField).divisorClass
        (WeilDivisor.pointDifference (W.pointEquivDegreeOnePlace R).val
          (W.pointEquivDegreeOnePlace S).val) := by
  rw [map_sub, AddSubgroup.coe_sub, val_pointEquivDegreeZeroDivisorClass,
    val_pointEquivDegreeZeroDivisorClass, ← map_sub, sub_eq_add_neg,
    ← WeilDivisor.pointDifference_swap, WeilDivisor.pointDifference_add_pointDifference_cancel]

omit [DecidableEq F] in
/-- **The class number of `F(W)` is the number of points of `W`**, the point at infinity
included: the points are the degree-zero divisor classes. Over a finite field both sides are the
positive integer `#W(F)`; over an infinite field with infinitely many points both are the junk
value `0` of `Nat.card`. -/
theorem classNumber_eq_natCard_point :
    Divisor.classNumber W.isFunctionField = Nat.card W.Point := by
  classical
  exact (Divisor.classNumber_def _).trans
    (Nat.card_congr W.pointEquivDegreeZeroDivisorClass.toEquiv).symm

end WeierstrassCurve.Affine

end
