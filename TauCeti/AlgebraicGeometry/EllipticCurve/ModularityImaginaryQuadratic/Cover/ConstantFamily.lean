/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.Function
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.MarkedPoint

/-!
# The cover function of the twist family pulled back to the constant curve

Let `E` be an elliptic curve over a field `K` in which `2 ≠ 0`, and let `t ∈ K` with
`d = Ψ₂Sq(t) ≠ 0`. The twist `B_t = E.quadraticTwistAt t` carries the marked point
`R_t = E.quadraticTwistAtPoint`, and the cyclic cover of the elliptic prime switch is defined by
the normalized function `f_t = B_t.coverFunction n R_t` with divisor
`(S_t) - (-S_t) - n(R_t) + n(-R_t)`, `S_t = [n] R_t`, and value one at the origin.

Over a field `F ⊇ K` containing a square root `s` of `d` the twist becomes isomorphic to the
constant curve `E`, by the change of variables `E.quadraticTwistAtVariableChange` from `E⁄F` to
`B_t⁄F`. Its isogeny `φ` has degree one and sends the point `R = (t, (s - a₁t - a₃) / 2)` of `E`
to `R_t` (`WeierstrassCurve.pointMap_ofIsogeny_quadraticTwistAtVariableChange`). This file proves
that `φ` pulls `f_t`, extended to `F`, back to the normalized function `E.coverFunction n R` of
the constant curve (`WeierstrassCurve.fieldPullback_map_coverFunction_quadraticTwistAtPoint`): the
normalized cover functions of the twist family and of the constant family are identified under
the constant-family isomorphism.

For `E : y² = h(x)` one has `Ψ₂Sq = 4h`, so `s = 2r` with `r² = h(t)` and `R = (t, r)`. Up to the
change of Weierstrass model of `WeierstrassCurve.quadraticTwistAt`, this compares the function on
`h(t) y² = h(x)` attached to `(t, 1)` with the function on `E` attached to the parameter point
`(t, r)`.

## Main results

* `WeierstrassCurve.pointMap_ofIsogeny_quadraticTwistAtVariableChange`: the point map of the
  isogeny of `quadraticTwistAtVariableChange` is the inverse of `quadraticTwistAtPointEquiv`.
* `WeierstrassCurve.fieldPullback_map_coverFunction_quadraticTwistAtPoint`: the isogeny of
  `quadraticTwistAtVariableChange` pulls the cover function of the marked point of the twist back
  to the cover function of `R`.

## References

* OpenAI, [*Modularity of elliptic curves over imaginary quadratic fields*](
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Modularity-of-elliptic-curves-over-imaginary-quadratic-fields-October-4-2026/paper.pdf),
  §3, before Lemma 3.1, and Lemma 3.1, p. 5.
-/

public section

open TauCeti TauCeti.AlgebraicGeometry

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

/-- **The twist-family cover function on the constant curve.** Let `s ∈ F` be a square root of
`Ψ₂Sq(t)`. Extend the normalized cover function of the marked point `R_t` of the twist at `t` to
`F`, and pull it back along the isogeny of `quadraticTwistAtVariableChange` from `E⁄F` to the
twist. The result is the normalized cover function on `E⁄F` of the point
`R = (t, (s - a₁t - a₃) / 2)`, the point that the isomorphism sends to `R_t`. The extended
function lies in the function field of `(E.quadraticTwistAt t).map (algebraMap K F)`, which is
`(E.quadraticTwistAt t)⁄F` by the definition of `WeierstrassCurve.baseChange`. -/
theorem fieldPullback_map_coverFunction_quadraticTwistAtPoint [DecidableEq K]
    (ht : E.Ψ₂Sq.eval t ≠ 0) (hs : s ^ 2 = algebraMap K F (E.Ψ₂Sq.eval t)) (n : ℤ) :
    haveI := E.isElliptic_quadraticTwistAt ht
    (Isogeny.variableChangeIsogeny _ (E.quadraticTwistAtVariableChange_smul ht hs)).fieldPullback
        (Affine.FunctionField.map _ (algebraMap K F)
          ((E.quadraticTwistAt t).toAffine.coverFunction n (E.quadraticTwistAtPoint ht))) =
      (E.baseChange F).toAffine.coverFunction n
        (.some _ _ (nonsingular_baseChange_of_sq_eq ht hs)) := by
  have := E.isElliptic_quadraticTwistAt ht
  -- `map_coverFunction` lands on `(E.quadraticTwistAt t).map (algebraMap K F)`; restate its value
  -- on the base change `(E.quadraticTwistAt t)⁄F`, the same curve by the definition of
  -- `WeierstrassCurve.baseChange`, on which the isogeny and the point map below are defined
  have hmap : Affine.FunctionField.map _ (algebraMap K F)
      ((E.quadraticTwistAt t).toAffine.coverFunction n (E.quadraticTwistAtPoint ht)) =
        (((E.quadraticTwistAt t).baseChange F).toAffine.coverFunction n
          (Affine.Point.mapAlong (algebraMap K F) (algebraMap K F).injective
            (E.quadraticTwistAtPoint ht)) :
          ((E.quadraticTwistAt t).baseChange F).toAffine.FunctionField) := by
    have h := congrArg Units.val ((E.quadraticTwistAt t).toAffine.map_coverFunction
      (algebraMap K F) n (E.quadraticTwistAtPoint ht))
    rwa [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] at h
  -- the isomorphism sends `R` to the image of the marked point over `F`
  have hR := (AddEquiv.symm_apply_eq _).2
    (quadraticTwistAtPointEquiv_mapAlong_quadraticTwistAtPoint ht hs).symm
  rw [← pointMap_ofIsogeny_quadraticTwistAtVariableChange ht hs] at hR
  rw [hmap, ← hR]
  exact Affine.fieldPullback_coverFunction_pointMap _
    (Isogeny.degree_variableChangeIsogeny _ _) n _

end WeierstrassCurve
