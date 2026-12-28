/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.MarkedPoint

/-!
# The isogeny from an elliptic curve to its quadratic twist at a point

Let `E` be an elliptic curve over a field `K` in which `2 ≠ 0`, and let `t ∈ K` with
`Ψ₂Sq(t) ≠ 0`. Over a field `F ⊇ K` containing a square root of `Ψ₂Sq(t)`, the change of variables
`E.quadraticTwistAtVariableChange` carries `E` to its quadratic twist `E.quadraticTwistAt t`. This
file describes the isogeny of degree one from `E⁄F` to `(E.quadraticTwistAt t)⁄F` attached to that
change of variables, through its action on points.

It is separate from `QuadraticTwist/MarkedPoint.lean` so that the twist and its points do not
depend on isogenies.

## Main results

* `WeierstrassCurve.pointMap_ofIsogeny_quadraticTwistAtVariableChange`: the point map of the
  isogeny is the inverse of `quadraticTwistAtPointEquiv`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1 and X.5.
-/

public section

open TauCeti

namespace WeierstrassCurve

variable {K : Type*} [Field K] [NeZero (2 : K)] {E : WeierstrassCurve K} [E.IsElliptic] {t : K}
  {F : Type*} [Field F] [DecidableEq F] [Algebra K F] {s : F}

/-- **The isogeny of the change of variables realises `quadraticTwistAtPointEquiv`.** Over a
square root `s` of `Ψ₂Sq(t)`, the isogeny of the change of variables
`quadraticTwistAtVariableChange`, from `E⁄F` to the twist at `t` over `F`, acts on points as the
inverse of `quadraticTwistAtPointEquiv`. -/
theorem pointMap_ofIsogeny_quadraticTwistAtVariableChange (ht : E.Ψ₂Sq.eval t ≠ 0)
    (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) (P : (E.baseChange F).toAffine.Point) :
    haveI := E.isElliptic_quadraticTwistAt ht
    (Isogeny.Hom.ofIsogeny (Isogeny.variableChangeIsogeny _
        (E.quadraticTwistAtVariableChange_smul ht hs))).pointMap P =
      (E.quadraticTwistAtPointEquiv t ht hs).symm P := by
  rw [VariableChange.pointMap_ofIsogeny_variableChangeIsogeny, AddEquiv.eq_symm_apply,
    quadraticTwistAtPointEquiv_apply, AddEquiv.cast_apply, AddEquiv.cast_apply,
    cast_cast, cast_eq, AddEquiv.apply_symm_apply]

end WeierstrassCurve
