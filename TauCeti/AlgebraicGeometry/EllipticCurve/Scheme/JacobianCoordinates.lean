/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Jacobian
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Addition.Points
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Neg
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Picard.Basic

/-!
# Points of the projective Weierstrass model in Jacobian coordinates

Let `W` be a Weierstrass curve and `E = projModel W` its projective model. Homogeneous coordinates
`[X : Y : Z]` with a unit coordinate in a ring `S` over `g : R →+* S` give a point of `E` with
values in `S` (`WeierstrassCurve.projModelPoint`). A solution `(X, Y, Z)` of the Jacobian
Weierstrass equation, with weights `2, 3, 1`, gives the homogeneous coordinates
`[XZ : Y : Z³]` (`WeierstrassCurve.Projective.fromJacobian`), hence a point of `E`.

This file reads the dictionary between the sections of `E` over a field, the points of `W`, the
places of its function field and the classes of degree-zero divisors in Jacobian coordinates. Over
a field `K`, for an elliptic Weierstrass curve `W`, the section with Jacobian coordinates
`(X, Y, Z)`

* corresponds to the point `Jacobian.Point.toAffine W P` of `W`, that is, to `(X/Z², Y/Z³)` if
  `Z ≠ 0` and to the point at infinity if `Z = 0`;
* passes through the codimension-one point of the place of that point;
* has Abel–Jacobi class `(y) - (O)` equal to `pointAddEquivPicZero` of that point.

The group law of `E` is read in the same coordinates: the Bosma–Lenstra addition morphism sends a
pair of field-valued points with Jacobian coordinates `P` and `Q` to the point with Jacobian
coordinates `Jacobian.add P Q`, Mathlib's Jacobian addition, and the negation morphism sends the
point with Jacobian coordinates `P` to the point with Jacobian coordinates `Jacobian.neg P`.

## Main results

* `WeierstrassCurve.projModelPointsEquiv_projModelPoint_fromJacobian`: the section with Jacobian
  coordinates `P` corresponds to `Jacobian.Point.toAffine W P`.
* `WeierstrassCurve.projModelPoint_fromJacobian_id_apply`: it passes through
  `projModelDegreeOnePoint (Jacobian.Point.toAffine W P)`.
* `WeierstrassCurve.abelJacobiPicZero_eq_pointAddEquivPicZero_fromJacobian`: the Abel–Jacobi class
  of the point it passes through is `pointAddEquivPicZero (Jacobian.Point.toAffine W P)`.
* `WeierstrassCurve.lift_projModelPoint_fromJacobian_additionMorphism_eq_add`: the addition
  morphism in Jacobian coordinates.
* `WeierstrassCurve.projModelPoint_fromJacobian_projModelNeg`: the negation morphism in Jacobian
  coordinates.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

section Ring

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

/-- **The negation morphism in Jacobian coordinates.** The negation morphism of `projModel W`
sends the point with Jacobian coordinates `P = (X, Y, Z)`, a solution of the Jacobian equation of
`W.map g` with homogeneous coordinates `[XZ : Y : Z³]`, to the point with Jacobian coordinates
`Jacobian.neg P = (X, -Y - a₁XZ - a₃Z³, Z)`, read on any chart on which its homogeneous coordinates
have a unit coordinate. -/
@[reassoc]
theorem projModelPoint_fromJacobian_projModelNeg {S : Type u} [CommRing S] {g : R →+* S}
    {P : Fin 3 → S} (hP : (W.toJacobian.map g).Equation P) {i : Fin 3}
    (hi : IsUnit (Projective.fromJacobian P i)) {j : Fin 3}
    (hj : IsUnit (Projective.fromJacobian ((W.toJacobian.map g).neg P) j)) :
    W.projModelPoint g (Projective.equation_fromJacobian hP) hi ≫ W.projModelNeg =
      W.projModelPoint g (Projective.equation_fromJacobian
        ((Jacobian.equation_neg P).mpr hP)) hj := by
  have h := Projective.fromJacobian_neg (W := W.map g) P
  rw [W.projModelPoint_projModelNeg hi (P := Projective.fromJacobian P) (h ▸ hj),
    projModelPoint_eq_projModelPoint_iff_of_apply_eq (congrFun h.symm j)]
  exact ⟨rfl, h.symm⟩

/-- **The addition morphism in Jacobian coordinates.** Let `g : R →+* K` be a ring homomorphism
to a field and let `P` and `Q` be solutions of the Jacobian Weierstrass equation of `W.map g`
whose homogeneous coordinates `Projective.fromJacobian P` and `Projective.fromJacobian Q` have unit
coordinates. Then the addition morphism `E ×_{Spec R} E ⟶ E` sends the pair of `K`-points of `E`
with Jacobian coordinates `P` and `Q` to the `K`-point with Jacobian coordinates their sum
`Jacobian.add P Q` in Mathlib's Jacobian group law on `W.map g`. -/
theorem lift_projModelPoint_fromJacobian_additionMorphism_eq_add [W.IsElliptic] {K : Type u}
    [Field K] {g : R →+* K} {P Q : Fin 3 → K} (hP : (W.toJacobian.map g).Equation P)
    (hQ : (W.toJacobian.map g).Equation Q) {i j m : Fin 3}
    (hi : IsUnit (Projective.fromJacobian P i)) (hj : IsUnit (Projective.fromJacobian Q j))
    (hm : IsUnit (Projective.fromJacobian ((W.toJacobian.map g).add P Q) m)) :
    pullback.lift (W.projModelPoint g (Projective.equation_fromJacobian hP) hi)
        (W.projModelPoint g (Projective.equation_fromJacobian hQ) hj)
        ((W.projModelPoint_projModelOver g _ hi).trans
          (W.projModelPoint_projModelOver g _ hj).symm) ≫ W.additionMorphism =
      W.projModelPoint g (Projective.equation_fromJacobian
        (Jacobian.nonsingular_add
          ((Jacobian.equation_iff_nonsingular_of_ne_zero
            (Projective.ne_zero_of_isUnit_fromJacobian hi)).mp hP)
          ((Jacobian.equation_iff_nonsingular_of_ne_zero
            (Projective.ne_zero_of_isUnit_fromJacobian hj)).mp hQ)).1) hm := by
  have hP' := (Jacobian.equation_iff_nonsingular_of_ne_zero
    (Projective.ne_zero_of_isUnit_fromJacobian hi)).mp hP
  have hQ' := (Jacobian.equation_iff_nonsingular_of_ne_zero
    (Projective.ne_zero_of_isUnit_fromJacobian hj)).mp hQ
  -- the projective sum of the homogeneous coordinates is nonsingular, so it has a unit coordinate
  obtain ⟨n, hn⟩ := Function.ne_iff.mp (Projective.ne_zero_of_nonsingular
    (Projective.nonsingular_add (Projective.nonsingular_fromJacobian hP')
      (Projective.nonsingular_fromJacobian hQ')))
  rw [W.lift_projModelPoint_additionMorphism_eq_add hi hj hn.isUnit,
    projModelPoint_eq_projModelPoint_iff]
  obtain ⟨u, hu⟩ := Projective.fromJacobian_add_equiv hP' hQ'
  exact ⟨rfl, u⁻¹, by rw [← hu, inv_smul_smul]⟩

end Ring

section Field

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] {P : Fin 3 → K}
  (hP : (W.toJacobian.map (RingHom.id K)).Equation P) {i : Fin 3}
  (hi : IsUnit (Projective.fromJacobian P i))

include hP in
/-- **Sections in Jacobian coordinates.** For a solution `P = (X, Y, Z)` of the Jacobian
Weierstrass equation, the section of `projModel W ⟶ Spec K` with homogeneous coordinates
`[XZ : Y : Z³]` corresponds to the point `Jacobian.Point.toAffine W P` of `W`: the point at
infinity if `Z = 0`, and the affine point `(X/Z², Y/Z³)` otherwise. -/
theorem projModelPointsEquiv_projModelPoint_fromJacobian :
    W.projModelPointsEquiv ⟨W.projModelPoint (RingHom.id K) (Projective.equation_fromJacobian hP)
      hi, by simp⟩ = Jacobian.Point.toAffine W.toJacobian P := by
  rw [projModelPointsEquiv_projModelPoint, Projective.Point.toAffine_fromJacobian]

include hP in
/-- **Places in Jacobian coordinates.** For a solution `P = (X, Y, Z)` of the Jacobian
Weierstrass equation, the section with homogeneous coordinates `[XZ : Y : Z³]` sends the point of
`Spec K` to the codimension-one point `projModelDegreeOnePoint` of `Jacobian.Point.toAffine W P`:
the point of the place at infinity if `Z = 0`, and of the place of `(X/Z², Y/Z³)` otherwise. -/
theorem projModelPoint_fromJacobian_id_apply (s : Spec (.of K)) :
    W.projModelPoint (RingHom.id K) (Projective.equation_fromJacobian hP) hi s =
      (W.projModelDegreeOnePoint (Jacobian.Point.toAffine W.toJacobian P)).val := by
  rw [projModelPoint_id_apply, Projective.Point.toAffine_fromJacobian]

open scoped Classical in
include hP in
/-- **Divisor classes in Jacobian coordinates.** For a solution `P = (X, Y, Z)` of the Jacobian
Weierstrass equation, if a codimension-one point `y` of the projective model lies on the section
with homogeneous coordinates `[XZ : Y : Z³]`, the class of `(y) - (O)` is `pointAddEquivPicZero`
of the point `Jacobian.Point.toAffine W P` of `W`. -/
theorem abelJacobiPicZero_eq_pointAddEquivPicZero_fromJacobian {y : CodimensionOnePoint W.projModel}
    {t : Spec (.of K)}
    (hy : (y : W.projModel) =
      W.projModelPoint (RingHom.id K) (Projective.equation_fromJacobian hP) hi t) :
    SchemeWeilDivisor.abelJacobiPicZero K W.residueDegree_projModelZeroPoint y =
      W.pointAddEquivPicZero (Jacobian.Point.toAffine W.toJacobian P) := by
  rw [W.abelJacobiPicZero_eq_pointAddEquivPicZero_projModelPointsEquiv
    ⟨W.projModelPoint (RingHom.id K) (Projective.equation_fromJacobian hP) hi, by simp⟩ hy,
    W.projModelPointsEquiv_projModelPoint_fromJacobian hP hi]

end Field

end WeierstrassCurve
