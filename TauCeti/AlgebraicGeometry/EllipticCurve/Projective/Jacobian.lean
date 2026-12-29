/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point
public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Point
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Nonsingular

/-!
# Jacobian coordinates as homogeneous coordinates

Mathlib describes the points of a Weierstrass curve `W` in two coordinate systems on top of the
affine one. In projective coordinates `[X : Y : Z]` all three coordinates have weight one and the
point is on the cubic `Y²Z + a₁XYZ + a₃YZ² = X³ + a₂X²Z + a₄XZ² + a₆Z³`; in Jacobian coordinates
`(X, Y, Z)` the weights are `2, 3, 1` and the point is on the weighted cubic
`Y² + a₁XYZ + a₃YZ³ = X³ + a₂X²Z² + a₄XZ⁴ + a₆Z⁶`. Both describe the affine point `(X/Z, Y/Z)`,
respectively `(X/Z², Y/Z³)`, when `Z ≠ 0`, and the point at infinity when `Z = 0`.

This file passes from the second to the first: the Jacobian representative `(X, Y, Z)` gives the
homogeneous representative `[XZ : Y : Z³]` (`WeierstrassCurve.Projective.fromJacobian`). The
projective equation at `[XZ : Y : Z³]` is `Z³` times the Jacobian equation at `(X, Y, Z)`, and both
give the affine point `(X/Z², Y/Z³)`. At infinity, a nonsingular Jacobian representative has
`Y ≠ 0`, so `[0 : Y : 0]` is the projective point at infinity. Over a field the passage preserves
nonsingularity, the affine point, negation exactly, and addition up to equivalence of homogeneous
representatives.

This is what lets a statement about homogeneous coordinates, such as the description of the points
of the projective Weierstrass scheme, be read in Jacobian coordinates, in which the division
polynomials describe multiplication by an integer. Along the way the file supplies two facts about
Jacobian representatives alone, the counterparts of facts about projective ones: negation preserves
the Jacobian equation, and over an integral domain, when the discriminant is nonzero, a nonzero
solution of the Jacobian equation is nonsingular.

## Main definitions

* `WeierstrassCurve.Projective.fromJacobian`: the homogeneous representative `[XZ : Y : Z³]` of a
  Jacobian representative `(X, Y, Z)`.

## Main results

* `WeierstrassCurve.Projective.fromJacobian_equiv`: Jacobian-equivalent representatives give
  equivalent homogeneous representatives, so the passage descends to point classes.
* `WeierstrassCurve.Projective.equation_fromJacobian`: a solution of the Jacobian equation gives a
  solution of the projective equation, over any commutative ring.
* `WeierstrassCurve.Projective.fromJacobian_neg`: the passage commutes with negation, over any
  commutative ring.
* `WeierstrassCurve.Projective.nonsingular_fromJacobian`: over a field, a nonsingular Jacobian
  representative gives a nonsingular homogeneous one.
* `WeierstrassCurve.Projective.Point.toAffine_fromJacobian`: over a field, the affine point of
  `fromJacobian P` is the affine point of the Jacobian representative `P`.
* `WeierstrassCurve.Projective.fromJacobian_add_equiv`: over a field, the passage carries the
  Jacobian sum of two nonsingular representatives to a representative of their projective sum.
* `WeierstrassCurve.Jacobian.equation_neg`: the Jacobian negative of a representative satisfies
  the Jacobian equation exactly when the representative does.
* `WeierstrassCurve.Jacobian.equation_iff_nonsingular_of_Δ_ne_zero_of_ne_zero`: over an integral
  domain, if the discriminant is nonzero, a nonzero Jacobian representative satisfies the Jacobian
  equation if and only if it is nonsingular. This is the Jacobian counterpart of
  `WeierstrassCurve.Projective.equation_iff_nonsingular_of_Δ_ne_zero_of_ne_zero`, and
  `WeierstrassCurve.Jacobian.equation_iff_nonsingular_of_ne_zero` is its form for elliptic curves.
-/

public section

namespace WeierstrassCurve.Projective

variable {R : Type*} [CommRing R]

/-- The **homogeneous representative `[XZ : Y : Z³]` of a Jacobian representative `(X, Y, Z)`**.
It gives the same affine point `(X/Z², Y/Z³)` when `Z ≠ 0`
(`WeierstrassCurve.Projective.Point.toAffine_fromJacobian`), and the point `[0 : Y : 0]` at
infinity when `Z = 0`. -/
def fromJacobian (P : Fin 3 → R) : Fin 3 → R :=
  ![P 0 * P 2, P 1, P 2 ^ 3]

@[simp]
theorem fromJacobian_X (P : Fin 3 → R) : fromJacobian P 0 = P 0 * P 2 :=
  (rfl)

@[simp]
theorem fromJacobian_Y (P : Fin 3 → R) : fromJacobian P 1 = P 1 :=
  (rfl)

@[simp]
theorem fromJacobian_Z (P : Fin 3 → R) : fromJacobian P 2 = P 2 ^ 3 :=
  (rfl)

/-- A Jacobian representative whose homogeneous representative has a unit coordinate is nonzero.
-/
theorem ne_zero_of_isUnit_fromJacobian [Nontrivial R] {P : Fin 3 → R} {i : Fin 3}
    (hi : IsUnit (fromJacobian P i)) : P ≠ 0 := by
  rintro rfl
  fin_cases i <;> simp [fromJacobian] at hi

/-- At infinity, the homogeneous representative is `[0 : Y : 0] = Y • [0 : 1 : 0]`. -/
theorem fromJacobian_of_Z_eq_zero {P : Fin 3 → R} (hPz : P 2 = 0) :
    fromJacobian P = P 1 • ![0, 1, 0] := by
  ext i
  fin_cases i <;> simp [fromJacobian, hPz]

/-- **The passage to homogeneous coordinates is equivariant.** The Jacobian scalar action
`u • (X, Y, Z) = (u²X, u³Y, uZ)` (`WeierstrassCurve.Jacobian.smul_fin3`, written out here because
the Jacobian and the projective scalar actions on `Fin 3 → R` cannot both be in scope) becomes the
projective scalar action of `u³`. -/
theorem fromJacobian_smul (u : R) (P : Fin 3 → R) :
    fromJacobian ![u ^ 2 * P 0, u ^ 3 * P 1, u * P 2] = u ^ 3 • fromJacobian P := by
  ext i
  fin_cases i <;> simp [fromJacobian] <;> ring

/-- **The passage to homogeneous coordinates respects equivalence.** Jacobian representatives `P`
and `Q` with the same class in `WeierstrassCurve.Jacobian.PointClass` give equivalent homogeneous
representatives, so `WeierstrassCurve.Projective.fromJacobian` descends to point classes. -/
theorem fromJacobian_equiv {P Q : Fin 3 → R} (h : (⟦P⟧ : Jacobian.PointClass R) = ⟦Q⟧) :
    fromJacobian P ≈ fromJacobian Q := by
  obtain ⟨u, rfl⟩ := Quotient.exact h
  -- the Jacobian action of the unit `u` is `Jacobian.smul_fin3` for `(u : R)`, by definition
  change fromJacobian ![(u : R) ^ 2 * Q 0, (u : R) ^ 3 * Q 1, (u : R) * Q 2] ≈ _
  rw [fromJacobian_smul]
  exact smul_equiv _ (u.isUnit.pow 3)

variable {W : WeierstrassCurve R}

/-- A solution `(X, Y, Z)` of the Jacobian Weierstrass equation gives a solution `[XZ : Y : Z³]`
of the projective one: the projective equation at `[XZ : Y : Z³]` is `Z³` times the Jacobian
equation at `(X, Y, Z)`. -/
theorem equation_fromJacobian {P : Fin 3 → R} (hP : W.toJacobian.Equation P) :
    W.toProjective.Equation (fromJacobian P) := by
  rw [Jacobian.equation_iff] at hP
  rw [equation_iff, fromJacobian_X, fromJacobian_Y, fromJacobian_Z]
  linear_combination P 2 ^ 3 * hP

/-- The homogeneous representative of the Jacobian negative `(X, -Y - a₁XZ - a₃Z³, Z)` is the
projective negative `[XZ : -Y - a₁XZ - a₃Z³ : Z³]` of `[XZ : Y : Z³]`. -/
theorem fromJacobian_neg (P : Fin 3 → R) :
    fromJacobian (W.toJacobian.neg P) = W.toProjective.neg (fromJacobian P) := by
  ext i
  fin_cases i <;>
    simp [fromJacobian, Jacobian.neg, Jacobian.negY, Projective.neg, Projective.negY, mul_assoc]

section Field

variable {F : Type*} [Field F] {W : WeierstrassCurve F} {P Q : Fin 3 → F}

/-- The first affine coordinate `XZ / Z³` of `[XZ : Y : Z³]` is the first affine coordinate
`X / Z²` of `(X, Y, Z)`. Both sides are `0` at infinity. -/
theorem fromJacobian_X_div_Z (P : Fin 3 → F) :
    fromJacobian P 0 / fromJacobian P 2 = P 0 / P 2 ^ 2 := by
  rw [fromJacobian_X, fromJacobian_Z]
  by_cases hPz : P 2 = 0
  · simp [hPz]
  · field_simp

/-- Away from infinity, `[XZ : Y : Z³]` is nonsingular for the projective equation exactly when
`(X, Y, Z)` is nonsingular for the Jacobian equation: both say that the affine point
`(X/Z², Y/Z³)` is nonsingular. -/
theorem nonsingular_fromJacobian_iff_of_Z_ne_zero (hPz : P 2 ≠ 0) :
    W.toProjective.Nonsingular (fromJacobian P) ↔ W.toJacobian.Nonsingular P := by
  rw [nonsingular_of_Z_ne_zero (by simpa using hPz), Jacobian.nonsingular_of_Z_ne_zero hPz,
    fromJacobian_X_div_Z P, fromJacobian_Y, fromJacobian_Z]

/-- Over a field, a nonsingular Jacobian representative `(X, Y, Z)` gives a nonsingular
homogeneous representative `[XZ : Y : Z³]`. The converse fails at infinity: `(0, 1, 0)` does not
satisfy the Jacobian equation, while its homogeneous representative `[0 : 1 : 0]` is nonsingular. -/
theorem nonsingular_fromJacobian (hP : W.toJacobian.Nonsingular P) :
    W.toProjective.Nonsingular (fromJacobian P) := by
  by_cases hPz : P 2 = 0
  · rw [fromJacobian_of_Z_eq_zero hPz,
      nonsingular_smul _ (Jacobian.isUnit_Y_of_Z_eq_zero hP hPz)]
    exact nonsingular_zero
  · exact (nonsingular_fromJacobian_iff_of_Z_ne_zero hPz).mpr hP

/-- **Jacobian and homogeneous coordinates give the same point.** Over a field, the affine point
of the homogeneous representative `[XZ : Y : Z³]` is the affine point of the Jacobian
representative `(X, Y, Z)`: the point at infinity if `Z = 0`, and `(X/Z², Y/Z³)` otherwise. Both
sides are `0` when `(X, Y, Z)` is singular. -/
@[simp]
theorem Point.toAffine_fromJacobian (P : Fin 3 → F) :
    Point.toAffine W.toProjective (fromJacobian P) = Jacobian.Point.toAffine W.toJacobian P := by
  by_cases hPz : P 2 = 0
  · rw [Point.toAffine_of_Z_eq_zero (by simp [hPz]), Jacobian.Point.toAffine_of_Z_eq_zero hPz]
  by_cases hP : W.toJacobian.Nonsingular P
  · rw [Point.toAffine_of_Z_ne_zero (nonsingular_fromJacobian hP) (by simpa using hPz),
      Jacobian.Point.toAffine_of_Z_ne_zero hP hPz, Affine.Point.some.injEq,
      fromJacobian_X_div_Z P, fromJacobian_Y, fromJacobian_Z]
    exact ⟨rfl, rfl⟩
  · rw [Point.toAffine_of_singular (mt (nonsingular_fromJacobian_iff_of_Z_ne_zero hPz).mp hP),
      Jacobian.Point.toAffine_of_singular hP]

/-- **The passage to homogeneous coordinates commutes with addition.** Over a field, the
homogeneous representative of the Jacobian sum `Jacobian.add P Q` of two nonsingular Jacobian
representatives is equivalent to the projective sum of the homogeneous representatives of `P` and
`Q`, that is, a nonzero multiple of it. -/
theorem fromJacobian_add_equiv (hP : W.toJacobian.Nonsingular P)
    (hQ : W.toJacobian.Nonsingular Q) :
    fromJacobian (W.toJacobian.add P Q) ≈
      W.toProjective.add (fromJacobian P) (fromJacobian Q) := by
  classical
  -- both sides are nonsingular, so it suffices that they have the same affine point
  rw [← Point.toAffine_eq_toAffine_iff (nonsingular_fromJacobian (Jacobian.nonsingular_add hP hQ))
    (nonsingular_add (nonsingular_fromJacobian hP) (nonsingular_fromJacobian hQ)),
    Point.toAffine_add (nonsingular_fromJacobian hP) (nonsingular_fromJacobian hQ),
    Point.toAffine_fromJacobian, Point.toAffine_fromJacobian, Point.toAffine_fromJacobian,
    Jacobian.Point.toAffine_add hP hQ]

end Field

end WeierstrassCurve.Projective

namespace WeierstrassCurve.Jacobian

open Projective

variable {R : Type*} [CommRing R]

/-- The negation `W'.neg P = (X, -Y - a₁XZ - a₃Z³, Z)` of a Jacobian representative
`P = (X, Y, Z)` is a solution of the Jacobian Weierstrass equation exactly when `P` is: the
Jacobian form of `WeierstrassCurve.Affine.equation_neg`. -/
theorem equation_neg {W' : Jacobian R} (P : Fin 3 → R) :
    W'.Equation (W'.neg P) ↔ W'.Equation P := by
  rw [equation_iff, equation_iff, neg_X, neg_Y, neg_Z, negY]
  constructor <;> intro h <;> linear_combination h

-- The field case: away from infinity it is the projective statement for `[XZ : Y : Z³]`.
private theorem equation_iff_nonsingular_of_ne_zero_of_field {F : Type*} [Field F]
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {P : Fin 3 → F} (hP : P ≠ 0) :
    W.toJacobian.Equation P ↔ W.toJacobian.Nonsingular P := by
  refine ⟨fun h ↦ ?_, And.left⟩
  by_cases hPz : P 2 = 0
  · -- at infinity the equation is `Y² = X³`, so `X` and `Y` are nonzero, and `3X²` or `2Y` is
    -- nonzero according as `2 = 0` or not
    have hXY := (equation_of_Z_eq_zero hPz).mp h
    have hy : P 1 ≠ 0 := fun hy ↦ hP <| funext fun i ↦ by
      fin_cases i
      · exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by simpa [hy] using hXY.symm)
      · exact hy
      · exact hPz
    have hx : P 0 ≠ 0 := fun hx ↦ hy (by simpa [hx] using hXY)
    refine (nonsingular_of_Z_eq_zero hPz).mpr ⟨h, ?_⟩
    by_cases h2 : (2 : F) = 0
    · exact Or.inl (by
        rw [show (3 : F) = 1 by linear_combination h2, one_mul]
        exact pow_ne_zero 2 hx)
    · exact Or.inr (Or.inl (mul_ne_zero h2 hy))
  · exact (nonsingular_fromJacobian_iff_of_Z_ne_zero hPz).mp <|
      (Projective.equation_iff_nonsingular_of_Δ_ne_zero_of_ne_zero hΔ fun h0 ↦
        pow_ne_zero 3 hPz <| by simpa using congrFun h0 2).mp (equation_fromJacobian h)

/-- Over an integral domain, if the discriminant is nonzero, then a nonzero Jacobian representative
satisfies the Jacobian Weierstrass equation if and only if it is nonsingular. The hypothesis that
the representative is nonzero is necessary: `(0, 0, 0)` satisfies the weighted homogeneous equation
but all three partial derivatives vanish there. -/
theorem equation_iff_nonsingular_of_Δ_ne_zero_of_ne_zero [IsDomain R]
    {W : WeierstrassCurve R} (hΔ : W.Δ ≠ 0) {P : Fin 3 → R} (hP : P ≠ 0) :
    W.toJacobian.Equation P ↔ W.toJacobian.Nonsingular P := by
  have hf := IsFractionRing.injective R (FractionRing R)
  rw [← W.toJacobian.map_equation hf, ← W.toJacobian.map_nonsingular hf]
  exact equation_iff_nonsingular_of_ne_zero_of_field
    (by simpa [map_Δ] using (map_ne_zero_iff _ hf).mpr hΔ) fun h0 ↦ hP <| funext fun i ↦
    hf (by simpa using congrFun h0 i)

/-- On an elliptic curve over an integral domain, a nonzero Jacobian representative satisfies the
Jacobian Weierstrass equation if and only if it is nonsingular. -/
theorem equation_iff_nonsingular_of_ne_zero [IsDomain R]
    {W : WeierstrassCurve R} [W.IsElliptic] {P : Fin 3 → R} (hP : P ≠ 0) :
    W.toJacobian.Equation P ↔ W.toJacobian.Nonsingular P :=
  equation_iff_nonsingular_of_Δ_ne_zero_of_ne_zero (W.coe_Δ' ▸ W.Δ'.ne_zero) hP

end WeierstrassCurve.Jacobian
