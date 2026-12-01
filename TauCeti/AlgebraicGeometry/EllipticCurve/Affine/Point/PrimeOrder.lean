/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GammaOneThreeForm
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TateNormalForm
public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.WorkedExamples

/-!
# Rational points of order `2`, `3`, `5` and `7` on elliptic curves

By Mazur's theorem, a rational point of prime order on an elliptic curve over `ℚ` has order `2`,
`3`, `5` or `7`. This file proves that each of these four orders occurs
(`TauCeti.exists_isElliptic_point_addOrderOf_eq`), with explicit witnesses:

| order | curve | point | `Δ` |
|---|---|---|---|
| `2` | `y² = x³ - x` | `(0, 0)` | `64` |
| `3` | `y² + y = x³` | `(0, 0)` | `-27` |
| `5` | `y² + y = x³ - x²` | `(0, 0)` | `-11` |
| `7` | `y² - xy - 4y = x³ - 4x²` | `(0, 0)` | `-1664` |

The first two are a two-torsion and a flex computation, valid in every characteristic
(`TauCeti.CurveX3SubX.addOrderOf_pointZero` and
`WeierstrassCurve.addOrderOf_gammaOneThreeForm_zero`); the third is the curve 11.a3
(`TauCeti.WorkedExamples.addOrderOf_curve11a3Point`). The fourth is the Tate normal form
`Y² + aXY + bY = X³ + bX²` with `(a, b) = (-1, -4)`, which this file treats over every field of
characteristic zero: the multiples of `P = (0, 0)` are

`2P = (4, 8)`, `3P = (2, 2)`, `4P = (2, 4) = -3P`,

so `7P = 0` (`TauCeti.PointedWeierstrassCurve.neg_one_neg_four_mem_tateNormalFormExactOrder_seven`).

## Main results

* `TauCeti.PointedWeierstrassCurve.neg_one_neg_four_mem_tateNormalFormExactOrder_seven`: over a
  field of characteristic zero, `Y² - XY - 4Y = X³ - 4X²` is elliptic and `(0, 0)` has exact
  order `7`.
* `TauCeti.exists_isElliptic_point_addOrderOf_eq`: for `P ∈ {2, 3, 5, 7}` there is an elliptic
  curve over `ℚ` with a rational point of exact order `P`.

## References

* B. Mazur, *Modular curves and the Eisenstein ideal*, Publ. Math. IHÉS 47 (1977), III §5,
  remark after Theorem 5.1.
* D. S. Kubert, *Universal bounds on the torsion of elliptic curves*, Proc. London Math. Soc. (3)
  33 (1976), 193–237 (the Tate normal forms of points of small order).
* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], Exercise 8.13.
-/

public section

open WeierstrassCurve Affine

namespace TauCeti

section Seven

variable {F : Type*} [Field F] [CharZero F]

/-- In characteristic zero, `Y² - XY - 4Y = X³ - 4X²` is an elliptic curve: its discriminant is
`-1664 = -2⁷ · 13`. -/
private theorem isElliptic_tateNormalForm_neg_one_neg_four :
    (tateNormalForm (-1 : F) (-4)).IsElliptic := by
  rw [isElliptic_iff, tateNormalForm_Δ, isUnit_iff_ne_zero]
  norm_num

/-- Every solution of `y² - xy - 4y = x³ - 4x²` is a nonsingular point of the curve. -/
private theorem nonsingular_tateNormalForm_neg_one_neg_four {x y : F}
    (h : y ^ 2 - x * y - 4 * y = x ^ 3 - 4 * x ^ 2) :
    (tateNormalForm (-1 : F) (-4)).toAffine.Nonsingular x y := by
  have := isElliptic_tateNormalForm_neg_one_neg_four (F := F)
  refine equation_iff_nonsingular.mp ?_
  rw [equation_iff]
  simp only [tateNormalForm_a₁, tateNormalForm_a₂, tateNormalForm_a₃, tateNormalForm_a₄,
    tateNormalForm_a₆]
  linear_combination h

private theorem neg_four_ne_zero : (-4 : F) ≠ 0 := by norm_num

section DecidableEq

variable [DecidableEq F]

/-- The point `(0, 0)` of `Y² - XY - 4Y = X³ - 4X²`. -/
private def pointSeven : (tateNormalForm (-1 : F) (-4)).toAffine.Point :=
  .some 0 0 (nonsingular_tateNormalForm_zero (-1) neg_four_ne_zero)

/-- `2 • (0, 0) = (4, 8)`: the tangent at `(0, 0)` is `Y = 0`. -/
private theorem two_nsmul_pointSeven :
    2 • pointSeven (F := F) =
      .some 4 8 (nonsingular_tateNormalForm_neg_one_neg_four (by norm_num)) := by
  have hy : (0 : F) ≠ (tateNormalForm (-1 : F) (-4)).toAffine.negY 0 0 := by
    norm_num [negY]
  rw [two_nsmul, pointSeven, Point.add_self_of_Y_ne hy, Point.some.injEq]
  constructor <;> norm_num [addX, addY, negAddY, negY, slope_of_Y_ne rfl hy]

/-- `3 • (0, 0) = (2, 2)`: the chord through `(0, 0)` and `(4, 8)` is `Y = 2X`. -/
private theorem three_nsmul_pointSeven :
    3 • pointSeven (F := F) =
      .some 2 2 (nonsingular_tateNormalForm_neg_one_neg_four (by norm_num)) := by
  have hx : (0 : F) ≠ 4 := by norm_num
  rw [succ_nsmul' _ 2, two_nsmul_pointSeven, pointSeven, Point.add_of_X_ne hx, Point.some.injEq]
  constructor <;> norm_num [addX, addY, negAddY, negY, slope_of_X_ne hx]

/-- `4 • (0, 0) = (2, 4)`: the chord through `(0, 0)` and `(2, 2)` is `Y = X`. -/
private theorem four_nsmul_pointSeven :
    4 • pointSeven (F := F) =
      .some 2 4 (nonsingular_tateNormalForm_neg_one_neg_four (by norm_num)) := by
  have hx : (0 : F) ≠ 2 := by norm_num
  rw [succ_nsmul' _ 3, three_nsmul_pointSeven, pointSeven, Point.add_of_X_ne hx,
    Point.some.injEq]
  constructor <;> norm_num [addX, addY, negAddY, negY, slope_of_X_ne hx]

/-- `7 • (0, 0) = 0`, since `4 • (0, 0) = (2, 4)` is the negative of `3 • (0, 0) = (2, 2)`. -/
private theorem seven_nsmul_pointSeven : 7 • pointSeven (F := F) = 0 := by
  rw [(by norm_num : (7 : ℕ) = 3 + 4), add_nsmul, three_nsmul_pointSeven, four_nsmul_pointSeven,
    Point.add_of_Y_eq rfl (by norm_num [negY])]

/-- **A point of order `7`.** Over a field of characteristic zero, the Tate normal form
`Y² - XY - 4Y = X³ - 4X²`, with `(a, b) = (-1, -4)`, is an elliptic curve of discriminant
`-1664` on which `(0, 0)` has exact order `7`. -/
theorem PointedWeierstrassCurve.neg_one_neg_four_mem_tateNormalFormExactOrder_seven :
    ((-1, -4) : F × F) ∈ PointedWeierstrassCurve.tateNormalFormExactOrder F 7 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  refine PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff.mpr
    ⟨(neg_four_ne_zero : ((-1, -4) : F × F).2 ≠ 0), ?_⟩
  rw [PointedWeierstrassCurve.tateNormalForm_def, PointedWeierstrassCurve.mem_exactOrder_iff]
  exact ⟨isElliptic_tateNormalForm_neg_one_neg_four,
    addOrderOf_eq_prime seven_nsmul_pointSeven (Point.some_ne_zero _)⟩

end DecidableEq

end Seven

/-- `Y² + Y = X³` is an elliptic curve over `ℚ`: its discriminant is `-27`. -/
private theorem isElliptic_gammaOneThreeForm_zero_one :
    (gammaOneThreeForm (0 : ℚ) 1).IsElliptic := by
  rw [isElliptic_iff, gammaOneThreeForm_Δ, isUnit_iff_ne_zero]
  norm_num

/-- **The prime orders `2`, `3`, `5` and `7` occur.** For each of these primes `P` there is an
elliptic curve over `ℚ` with a rational point of exact order `P`. By Mazur's theorem these are the
only prime orders of rational torsion points. -/
theorem exists_isElliptic_point_addOrderOf_eq (P : ℕ) (hP : P = 2 ∨ P = 3 ∨ P = 5 ∨ P = 7) :
    ∃ W : WeierstrassCurve ℚ, W.IsElliptic ∧ ∃ Q : W.toAffine.Point, addOrderOf Q = P := by
  rcases hP with rfl | rfl | rfl | rfl
  · exact ⟨CurveX3SubX.curve ℚ, inferInstance, _, CurveX3SubX.addOrderOf_pointZero⟩
  · exact ⟨_, isElliptic_gammaOneThreeForm_zero_one, _,
      addOrderOf_gammaOneThreeForm_zero 0 one_ne_zero⟩
  · exact ⟨_, inferInstance, _, WorkedExamples.addOrderOf_curve11a3Point⟩
  · obtain ⟨_, hX⟩ := PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff.mp
      (PointedWeierstrassCurve.neg_one_neg_four_mem_tateNormalFormExactOrder_seven (F := ℚ))
    exact ⟨_, ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hX).1, _,
      ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hX).2⟩

end TauCeti
