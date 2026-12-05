/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.TwoTorsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
import TauCeti.Algebra.Module.Torsion.Subgroup
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# Points of order two: translation, the `x`-coordinate of a double, and rational two-torsion

Let `W` be a Weierstrass curve over a field `F`, and let `T = (e, t)` be an affine point of order
two, so that `ψ₂(e, t) = 2t + a₁e + a₃` vanishes, and write `c_T = -W_X(e, t)` as in
`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.TwoTorsion`.

An affine point `(x, y)` has order two exactly when `ψ₂(x, y) = 0`, and the points `S` with
`2S = O` (the `2`-torsion) are `O`, `T` and the points `(e₀, t₀)` with `ψ₂(e₀, t₀) = 0` and
`e₀ ≠ e`. This file records these facts and the formulas in which `c_T` appears, valid in every
characteristic.

* Translation by `T` inverts `x - e` up to `c_T`: for an affine point `P = (x, y)` with `x ≠ e`,
  `(x(P + T) - e)(x - e) = c_T`. For every affine point `P = (x, y)`,
  `(y(P + T) - t)(x - e) = -(y - t + a₁(x - e))(x(P + T) - e)` and
  `ψ₂(P + T)(x - e) = -ψ₂(P)(x(P + T) - e)`.
* The `x`-coordinate of a double is `e` plus a square: for `P = (x, y)` with `ψ₂(x, y) ≠ 0`,
  `(x(2P) - e) ψ₂(x, y)² = ((x - e)² - c_T)²`.

The second formula says that `x - e`, as a function on the curve, becomes a square after pulling
back along multiplication by `2`, with square root `((x - e)² - c_T) / ψ₂`; the first says how that
root transforms under translation by the points of order two. Together they compute the Kummer map
of multiplication by `2` (Silverman X.1.4).

## Rational two-torsion

Now let `W` be an elliptic curve over `F`, and let `E(F)[2]` be the subgroup of its points over
`F` killed by `2`. A nonzero point `(x, y)` of `E(F)[2]` satisfies `2y + a₁x + a₃ = 0`, its
`x`-coordinate is a root of the two-division cubic `4x³ + b₂x² + 2b₄x + b₆`
(`WeierstrassCurve.twoTorsionPolynomial`), and two such points with the same `x`-coordinate are
equal or opposite, hence equal. So `E(F)[2]` has at most `1 + 3 = 4` elements; every nonzero
element has order two, so by Lagrange's theorem the count is `1`, `2` or `4`. Away from
characteristic `2` every root `x` of the cubic gives the point `(x, -(a₁x + a₃) / 2)`, and the
count is exactly one more than the number of roots of the cubic in `F`.

The two predicates `WeierstrassCurve.FullRationalTwo` and `WeierstrassCurve.RationalTwo` record
how much of the two-torsion is rational: all four points of order dividing two (over `F = ℚ`,
`E(ℚ)[2] ≅ (ℤ/2)²`), respectively some point of order two. Over `ℚ` they are the hypotheses under
which the mod `ℓ` representation `E[ℓ]` is irreducible for all large primes `ℓ`, as used by
Bennett and Siksek (Lemmas 3.3 and 3.5): a reducible `E[ℓ]` together with a rational point of
order two gives a rational cyclic isogeny of degree `2ℓ`, and together with full rational
two-torsion one of degree `4ℓ` on an isogenous curve, which the Mazur–Kenku classification
excludes for `ℓ ≥ 11`, respectively `ℓ ≥ 5`. Neither implication is proved here. Both
predicates are invariant under a change of variables.

## Main definitions

* `WeierstrassCurve.FullRationalTwo`: `E(F)[2]` has four elements.
* `WeierstrassCurve.RationalTwo`: `E(F)` has a point of order two.

## Main results

* `WeierstrassCurve.Affine.Point.some_add_self_eq_zero_iff`: `(x, y)` has order two exactly when
  `ψ₂(x, y) = 0`.
* `WeierstrassCurve.Affine.Point.some_mem_torsionBy_two`: such a point lies in `E[2]`.
* `WeierstrassCurve.Affine.Point.eq_zero_or_eq_or_exists_of_add_self_eq_zero`: a point `S` with
  `2S = O` is `O`, `T`, or a point of order two over another root.
* `WeierstrassCurve.Affine.Point.xCoord_add_sub_mul_sub`: `(x(P + T) - e)(x - e) = c_T`.
* `WeierstrassCurve.Affine.Point.yCoord_add_sub_mul_sub`:
  `(y(P + T) - t)(x - e) = -(y - t + a₁(x - e))(x(P + T) - e)`.
* `WeierstrassCurve.Affine.Point.evalEval_polynomialY_add_mul_sub`:
  `ψ₂(P + T)(x - e) = -ψ₂(P)(x(P + T) - e)`.
* `WeierstrassCurve.Affine.Point.xCoord_add_self_sub_mul_sq`:
  `(x(2P) - e) ψ₂(P)² = ((x - e)² - c_T)²`.
* `WeierstrassCurve.Affine.Point.sq_xCoord_add_sub_add_evalEval_polynomialX_div`: the square root
  `((x - e)² - c_T) / ψ₂` of `x(2P) - e` is fixed by translation by `O` and `T`, and changes sign
  under translation by the other two points of order two.
* `WeierstrassCurve.Affine.Point.two_ne_zero_of_two_lt_card`: more than two points of order
  dividing two force `2 ≠ 0` (for an elliptic curve), and
  `WeierstrassCurve.Affine.Point.two_ne_zero_of_two_lt_card_ker_nsmul_two` is the same for the
  kernel of multiplication by `2`.
* `WeierstrassCurve.Affine.Point.xCoord_add_sub`: when `(x - e)² = c_T`, translation by a point
  of order two sends `x - e` to `±(x - e)`, with the same signs.
* `WeierstrassCurve.natCard_torsionBy_two_le`: `#E(F)[2] ≤ 1 + #{rational roots of the cubic}`,
  in every characteristic, and `WeierstrassCurve.natCard_torsionBy_two`: equality away from
  characteristic `2`.
* `WeierstrassCurve.natCard_torsionBy_two_eq_one_or_two_or_four`: `#E(F)[2]` is `1`, `2` or `4`.
* `WeierstrassCurve.fullRationalTwo_iff_card_roots_toFinset` and
  `WeierstrassCurve.fullRationalTwo_iff_splits`: full rational two-torsion holds exactly when the
  two-division cubic has three roots in `F`, and away from characteristic `2` exactly when it
  splits over `F`.
* `WeierstrassCurve.rationalTwo_iff_one_lt_natCard` and
  `WeierstrassCurve.rationalTwo_iff_exists_isRoot`: a rational point of order two exists exactly
  when `E(F)[2]` has at least two elements, and away from characteristic `2` exactly when the
  two-division cubic has a root in `F`.
* `WeierstrassCurve.RationalTwo.exists_isRoot`: in every characteristic, a rational point of
  order two lies over a root of the two-division cubic.
* `WeierstrassCurve.FullRationalTwo.rationalTwo`: full rational two-torsion gives a rational
  point of order two.
* `WeierstrassCurve.fullRationalTwo_smul_iff` and
  `WeierstrassCurve.rationalTwo_smul_iff`: both predicates are invariant under a change of
  variables.
* `WeierstrassCurve.torsionBy_two_shortCurve_ne_bot_iff`: away from characteristic `2`, the
  curve `y² = x³ + Ax + B` has a point of order two exactly when `x³ + Ax + B` has a root; it is
  the short-model case of `WeierstrassCurve.rationalTwo_iff_exists_isRoot`, and
  `WeierstrassCurve.exists_root_of_torsionBy_two_shortCurve_ne_bot` is the forward direction,
  which needs no nonsingularity.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.2, III.2.3 and X.1.4.
* M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
  sums*, Ann. of Math. 191 (2020), 355–392, Lemmas 3.3 and 3.5.
-/

public section

namespace WeierstrassCurve.Affine

open Point

variable {F : Type*} [Field F] [DecidableEq F] {W : Affine F} {e t x y : F}

/-- **An affine point has order two exactly when `ψ₂` vanishes there.** -/
theorem Point.some_add_self_eq_zero_iff (h : W.Nonsingular x y) :
    some x y h + some x y h = 0 ↔ W.polynomialY.evalEval x y = 0 := by
  refine ⟨fun hS ↦ by_contra fun hy ↦ ?_, fun hy ↦
    add_self_of_Y_eq (evalEval_polynomialY_eq_zero_iff.1 hy)⟩
  rw [add_self_of_Y_ne (mt evalEval_polynomialY_eq_zero_iff.2 hy)] at hS
  exact some_ne_zero _ hS

/-- An affine point at which `ψ₂` vanishes is killed by two. -/
theorem Point.some_mem_torsionBy_two (h : W.Nonsingular x y)
    (hy : W.polynomialY.evalEval x y = 0) : some x y h ∈ AddSubgroup.torsionBy W.Point (2 : ℕ) := by
  rw [AddSubgroup.torsionBy.nsmul_iff, two_nsmul, (some_add_self_eq_zero_iff h).2 hy]

/-- **The points of order two, seen from any point**: for a point `T = (e, t)`, a point `S` with
`2S = O` is `O`, `T`, or a point `(e₀, t₀)` with `ψ₂(e₀, t₀) = 0` and `e₀ ≠ e`. -/
theorem Point.eq_zero_or_eq_or_exists_of_add_self_eq_zero (hT : W.Nonsingular e t)
    {S : W.Point} (hS : S + S = 0) :
    S = 0 ∨ S = some e t hT ∨ ∃ (e₀ t₀ : F) (hT₀ : W.Nonsingular e₀ t₀),
      W.polynomialY.evalEval e₀ t₀ = 0 ∧ e₀ ≠ e ∧ S = some e₀ t₀ hT₀ := by
  rcases S with _ | ⟨e₀, t₀, hT₀⟩
  · exact Or.inl rfl
  have hψ₀ := (some_add_self_eq_zero_iff hT₀).1 hS
  by_cases he : e₀ = e
  · subst he
    obtain rfl := Y_eq_of_evalEval_polynomialY_eq_zero hT₀.1 hψ₀ hT.1
    exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨e₀, t₀, hT₀, hψ₀, he, rfl⟩)

/-- **Translating by a point of order two inverts `x - e` up to `c_T`**: if `T = (e, t)` has
`ψ₂(e, t) = 0` and `P = (x, y)` has `x ≠ e`, then `(x(P + T) - e)(x - e) = -W_X(e, t)`. -/
theorem Point.xCoord_add_sub_mul_sub (hT : W.Nonsingular e t) (hψ : W.polynomialY.evalEval e t = 0)
    (h : W.Nonsingular x y) (hx : x ≠ e) :
    ((some x y h + some e t hT).xCoord - e) * (x - e) = -W.polynomialX.evalEval e t := by
  have key : (y - t) / (x - e) * (x - e) = y - t := div_mul_cancel₀ _ (sub_ne_zero.2 hx)
  have h₁ := (equation_iff ..).1 h.1
  have h₂ := (equation_iff ..).1 hT.1
  rw [evalEval_polynomialY] at hψ
  rw [add_of_X_ne hx, xCoord_some, slope_of_X_ne hx, evalEval_polynomialX]
  set ℓ := (y - t) / (x - e)
  apply mul_left_cancel₀ (sub_ne_zero.2 hx)
  simp only [addX]
  linear_combination h₁ - h₂ + (ℓ * (x - e) + (y - t) + W.a₁ * (x - e)) * key - (y - t) * hψ

/-- **The `y`-coordinate of a translate by a point of order two**: if `T = (e, t)` has
`ψ₂(e, t) = 0` and `P = (x, y)` is any affine point, then
`(y(P + T) - t)(x - e) = -(y - t + a₁(x - e))(x(P + T) - e)`. -/
theorem Point.yCoord_add_sub_mul_sub (hT : W.Nonsingular e t) (hψ : W.polynomialY.evalEval e t = 0)
    (h : W.Nonsingular x y) :
    ((some x y h + some e t hT).yCoord - t) * (x - e) =
      -(y - t + W.a₁ * (x - e)) * ((some x y h + some e t hT).xCoord - e) := by
  by_cases hx : x = e
  · subst hx
    obtain rfl := Y_eq_of_evalEval_polynomialY_eq_zero hT.1 hψ h.1
    simp
  have key : (y - t) / (x - e) * (x - e) = y - t := div_mul_cancel₀ _ (sub_ne_zero.2 hx)
  rw [evalEval_polynomialY] at hψ
  rw [add_of_X_ne hx, xCoord_some, yCoord_some, slope_of_X_ne hx]
  set ℓ := (y - t) / (x - e)
  simp only [addY, addX, negAddY, negY]
  linear_combination (x - (ℓ ^ 2 + W.a₁ * ℓ - W.a₂ - x - e)) * key - (x - e) * hψ

/-- **`ψ₂` under translation by a point of order two**: if `T = (e, t)` has `ψ₂(e, t) = 0` and
`P = (x, y)` is any affine point, then `ψ₂(P + T)(x - e) = -ψ₂(P)(x(P + T) - e)`. -/
theorem Point.evalEval_polynomialY_add_mul_sub (hT : W.Nonsingular e t)
    (hψ : W.polynomialY.evalEval e t = 0) (h : W.Nonsingular x y) :
    W.polynomialY.evalEval (some x y h + some e t hT).xCoord (some x y h + some e t hT).yCoord *
        (x - e) =
      -W.polynomialY.evalEval x y * ((some x y h + some e t hT).xCoord - e) := by
  by_cases hx : x = e
  · subst hx
    obtain rfl := Y_eq_of_evalEval_polynomialY_eq_zero hT.1 hψ h.1
    rw [add_self_of_Y_eq (evalEval_polynomialY_eq_zero_iff.1 hψ)]
    simp [hψ]
  have key : (y - t) / (x - e) * (x - e) = y - t := div_mul_cancel₀ _ (sub_ne_zero.2 hx)
  rw [evalEval_polynomialY] at hψ
  rw [add_of_X_ne hx, xCoord_some, yCoord_some, slope_of_X_ne hx, evalEval_polynomialY,
    evalEval_polynomialY]
  set ℓ := (y - t) / (x - e)
  simp only [addY, addX, negAddY, negY]
  linear_combination (ℓ ^ 2 + W.a₁ * ℓ - W.a₂ - x - e - x) * hψ -
    2 * (ℓ ^ 2 + W.a₁ * ℓ - W.a₂ - x - e - x) * key

/-- **The `x`-coordinate of a double is `e` plus a square**: if `T = (e, t)` has `ψ₂(e, t) = 0` and
`P = (x, y)` has `ψ₂(x, y) ≠ 0`, then `(x(2P) - e) ψ₂(x, y)² = ((x - e)² + W_X(e, t))²`. -/
theorem Point.xCoord_add_self_sub_mul_sq (hT : W.Equation e t) (hψ : W.polynomialY.evalEval e t = 0)
    (h : W.Nonsingular x y) (hy : W.polynomialY.evalEval x y ≠ 0) :
    ((some x y h + some x y h).xCoord - e) * W.polynomialY.evalEval x y ^ 2 =
      ((x - e) ^ 2 + W.polynomialX.evalEval e t) ^ 2 := by
  have hne : y ≠ W.negY x y := mt evalEval_polynomialY_eq_zero_iff.2 hy
  have h₁ := (equation_iff ..).1 h.1
  have h₂ := (equation_iff ..).1 hT
  rw [evalEval_polynomialY] at hψ hy
  rw [add_self_of_Y_ne hne, xCoord_some, slope_of_Y_ne rfl hne, sub_negY, evalEval_polynomialY,
    evalEval_polynomialX]
  have key : (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (2 * y + W.a₁ * x + W.a₃) *
      (2 * y + W.a₁ * x + W.a₃) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y :=
    div_mul_cancel₀ _ hy
  set ℓ := (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (2 * y + W.a₁ * x + W.a₃)
  set ψ := 2 * y + W.a₁ * x + W.a₃
  set N := 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y
  simp only [addX]
  linear_combination (ℓ * ψ + N + W.a₁ * ψ) * key -
    (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x + 4 * e) * h₁ + (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x + 4 * e) * h₂ +
    (-(2 * x + e + W.a₂) * (2 * t + W.a₁ * e + W.a₃) -
      W.a₁ * ((x - e) ^ 2 - (3 * e ^ 2 + 2 * W.a₂ * e + W.a₄ - W.a₁ * t))) * hψ

/-- **Translating a point with `ψ₂ ≠ 0` by a point of order two keeps `ψ₂ ≠ 0`.** -/
theorem Point.evalEval_polynomialY_add_ne_zero (h : W.Nonsingular x y)
    (hy : W.polynomialY.evalEval x y ≠ 0) {S : W.Point} (hS : S + S = 0) :
    W.polynomialY.evalEval (some x y h + S).xCoord (some x y h + S).yCoord ≠ 0 := by
  rcases S with _ | ⟨e₀, t₀, hT₀⟩
  · rwa [← zero_def, add_zero, xCoord_some, yCoord_some]
  have hψ₀ := (some_add_self_eq_zero_iff hT₀).1 hS
  have hx := X_ne_of_evalEval_polynomialY_ne_zero hT₀.1 hψ₀ h.1 hy
  have hA := xCoord_add_sub_mul_sub hT₀ hψ₀ h hx
  have hB := evalEval_polynomialY_add_mul_sub hT₀ hψ₀ h
  have hc : W.polynomialX.evalEval e₀ t₀ ≠ 0 := hT₀.2.resolve_right (not_not.2 hψ₀)
  intro h0
  rw [h0, zero_mul, neg_mul, zero_eq_neg, mul_eq_zero] at hB
  refine hB.elim hy fun hx' ↦ hc ?_
  rw [hx', zero_mul, zero_eq_neg] at hA
  exact hA

/-- **The square root of `x(2P) - e` under translation by `E[2]`**: if `T = (e, t)` has
`ψ₂(e, t) = 0`, `P = (x, y)` has `ψ₂(x, y) ≠ 0` and `2S = O`, then `r(P + S) = ±r(P)` for
`r = ((x - e)² + W_X(e, t)) / ψ₂`, with the sign `+` exactly when `S ∈ {O, T}`. -/
theorem Point.sq_xCoord_add_sub_add_evalEval_polynomialX_div (hT : W.Nonsingular e t)
    (hψ : W.polynomialY.evalEval e t = 0) (h : W.Nonsingular x y)
    (hy : W.polynomialY.evalEval x y ≠ 0) {S : W.Point} (hS : S + S = 0) :
    (((some x y h + S).xCoord - e) ^ 2 + W.polynomialX.evalEval e t) /
        W.polynomialY.evalEval (some x y h + S).xCoord (some x y h + S).yCoord =
      (if S = 0 ∨ S = some e t hT then 1 else -1) *
        (((x - e) ^ 2 + W.polynomialX.evalEval e t) / W.polynomialY.evalEval x y) := by
  have hy' := evalEval_polynomialY_add_ne_zero h hy hS
  rcases eq_zero_or_eq_or_exists_of_add_self_eq_zero hT hS with
    rfl | rfl | ⟨e₀, t₀, hT₀, hψ₀, he, rfl⟩
  · simp
  · rw [ite_eq_left (Or.inr rfl), one_mul, div_eq_div_iff hy' hy]
    have hx := X_ne_of_evalEval_polynomialY_ne_zero hT.1 hψ h.1 hy
    have hA := xCoord_add_sub_mul_sub hT hψ h hx
    have hB := evalEval_polynomialY_add_mul_sub hT hψ h
    set x' := (some x y h + some e t hT).xCoord
    set ψ := W.polynomialY.evalEval x y
    set c := W.polynomialX.evalEval e t
    apply mul_left_cancel₀ (sub_ne_zero.2 hx)
    linear_combination -((x - e) ^ 2 + c) * hB + ψ * ((x - e) + (x' - e)) * hA
  · rw [ite_eq_right (by simp [he]), neg_one_mul, ← neg_div, div_eq_div_iff hy' hy]
    have hx := X_ne_of_evalEval_polynomialY_ne_zero hT₀.1 hψ₀ h.1 hy
    have hA := xCoord_add_sub_mul_sub hT₀ hψ₀ h hx
    have hB := evalEval_polynomialY_add_mul_sub hT₀ hψ₀ h
    have hC := evalEval_polynomialX_add_evalEval_polynomialX hT.1 hψ hT₀.1 hψ₀ he
    set x' := (some x y h + some e₀ t₀ hT₀).xCoord
    set ψ := W.polynomialY.evalEval x y
    set c := W.polynomialX.evalEval e t
    apply mul_left_cancel₀ (sub_ne_zero.2 hx)
    linear_combination ((x - e) ^ 2 + c) * hB + ψ * ((x - e₀) - (x' - e₀)) * hC -
      ψ * ((x - e₀) - (x' - e₀)) * hA

/-- **The square root of `c_T` under translation by `E[2]`**: if `T = (e, t)` has `ψ₂(e, t) = 0`,
`P = (x, y)` satisfies `(x - e)² = c_T`, as when `2P = T`, and `2S = O`, then
`x(P + S) - e = ±(x - e)`, with the sign `+` exactly when `S ∈ {O, T}`. -/
theorem Point.xCoord_add_sub (hT : W.Nonsingular e t) (hψ : W.polynomialY.evalEval e t = 0)
    (h : W.Nonsingular x y)
    (hx2 : (x - e) ^ 2 + W.polynomialX.evalEval e t = 0) {S : W.Point} (hS : S + S = 0) :
    (some x y h + S).xCoord - e = (if S = 0 ∨ S = some e t hT then 1 else -1) * (x - e) := by
  have hy : W.polynomialY.evalEval x y ≠ 0 := by
    intro h0
    by_cases hx : x = e
    · subst hx
      obtain rfl := Y_eq_of_evalEval_polynomialY_eq_zero hT.1 hψ h.1
      exact (h.2.resolve_right (not_not.2 h0)) (by simpa using hx2)
    · have hC := evalEval_polynomialX_add_evalEval_polynomialX hT.1 hψ h.1 h0 hx
      exact (h.2.resolve_right (not_not.2 h0)) (by linear_combination hC - hx2)
  rcases eq_zero_or_eq_or_exists_of_add_self_eq_zero hT hS with
    rfl | rfl | ⟨e₀, t₀, hT₀, hψ₀, he, rfl⟩
  · simp
  · rw [ite_eq_left (Or.inr rfl), one_mul]
    have hx := X_ne_of_evalEval_polynomialY_ne_zero hT.1 hψ h.1 hy
    have hA := xCoord_add_sub_mul_sub hT hψ h hx
    apply mul_right_cancel₀ (sub_ne_zero.2 hx)
    linear_combination hA - hx2
  · rw [ite_eq_right (by simp [he]), neg_one_mul]
    have hx := X_ne_of_evalEval_polynomialY_ne_zero hT₀.1 hψ₀ h.1 hy
    have hA := xCoord_add_sub_mul_sub hT₀ hψ₀ h hx
    have hC := evalEval_polynomialX_add_evalEval_polynomialX hT.1 hψ hT₀.1 hψ₀ he
    apply mul_right_cancel₀ (sub_ne_zero.2 hx)
    linear_combination hA - hC + hx2

omit [DecidableEq F] in
/-- More than two points of order dividing two force `2 ≠ 0`: in characteristic two the affine
points of order dividing two lie on `a₁x + a₃ = 0`, and there is at most one of them. -/
theorem Point.two_ne_zero_of_two_lt_card [W.IsElliptic] {S : Finset W.Point}
    (hS : ∀ T ∈ S, -T = T) (hcard : 2 < S.card) : (2 : F) ≠ 0 := by
  classical
  intro h2
  let _ : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr h2
  -- An affine point of order dividing two satisfies `a₁x + a₃ = 0`, as `2y + a₁x + a₃ = 0`.
  have hlin {x y : F} (h : W.Nonsingular x y) (hT : -Point.some x y h = Point.some x y h) :
      W.a₁ * x + W.a₃ = 0 := by
    rw [Point.neg_some, Point.some.injEq] at hT
    have h := hT.2
    simp only [negY] at h
    linear_combination -h - y * h2
  have hle : (S.erase 0).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    obtain ⟨ha0, haS⟩ := Finset.mem_erase.mp ha
    obtain ⟨hb0, hbS⟩ := Finset.mem_erase.mp hb
    cases a with
    | zero => exact absurd rfl ha0
    | some x y h =>
    cases b with
    | zero => exact absurd rfl hb0
    | some x' y' h' =>
    have hx := hlin h (hS _ haS)
    have hx' := hlin h' (hS _ hbS)
    -- `a₁ = 0` would force `a₃ = 0`, and then the discriminant vanishes.
    have ha1 : W.a₁ ≠ 0 := fun h1 ↦ by
      have h3 : W.a₃ = 0 := by simpa [h1] using hx
      exact W.isUnit_Δ.ne_zero (by simp [W.Δ_of_char_two, h1, h3])
    have hxx : x = x' := mul_left_cancel₀ ha1 (by linear_combination hx - hx')
    subst hxx
    have hn : W.negY x y' = y' := by
      have h := hS _ hbS
      rw [Point.neg_some, Point.some.injEq] at h
      exact h.2
    obtain rfl : y = y' := (Y_eq_of_X_eq h.left h'.left rfl).elim id (·.trans hn)
    rfl
  have := Finset.pred_card_le_card_erase (s := S) (a := 0)
  omega

/-- More than two points killed by `2` force `2 ≠ 0` (for an elliptic curve). -/
theorem Point.two_ne_zero_of_two_lt_card_ker_nsmul_two [W.IsElliptic]
    (hcard : 2 < Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker) : (2 : F) ≠ 0 := by
  set k := (nsmulAddMonoidHom (α := W.Point) 2).ker
  have : Finite k := Nat.finite_of_card_ne_zero (by lia)
  let _ := Fintype.ofFinite k
  refine two_ne_zero_of_two_lt_card (S := (Finset.univ : Finset k).map (.subtype (· ∈ k)))
    (fun _ hT ↦ ?_) (by rwa [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card])
  obtain ⟨⟨T, hT⟩, -, rfl⟩ := Finset.mem_map.mp hT
  exact neg_eq_of_add_eq_zero_right (by simpa [k, two_nsmul] using hT)

end WeierstrassCurve.Affine

namespace WeierstrassCurve

/-! ### Rational two-torsion -/

section RationalTwo

open Finset Polynomial

variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}

/-- The `x`-coordinate of a nonzero point of `E(F)[2]` is a root of the two-division cubic. -/
theorem xCoord_mem_roots_twoTorsionPolynomial [W.IsElliptic] {P : W.toAffine.Point}
    (hP : P ∈ AddSubgroup.torsionBy W.toAffine.Point 2) (h0 : P ≠ 0) :
    Affine.Point.xCoord P ∈ W.twoTorsionPolynomial.roots := by
  obtain ⟨x, y, h, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero h0
  rw [W.mem_roots_twoTorsionPolynomial_iff W.isUnit_Δ.ne_zero, Affine.Point.xCoord_some]
  exact Affine.Point.isRoot_twoTorsionPolynomial_of_add_self h
    (AddSubgroup.mem_torsionBy_two_iff.mp hP)

/-- **Nonzero points of `E(F)[2]` are determined by their `x`-coordinate**: two points with the
same `x`-coordinate are equal or opposite, and a point of order two is its own opposite. -/
theorem eq_of_xCoord_eq_of_mem_torsionBy_two {P Q : W.toAffine.Point}
    (hP : P ∈ AddSubgroup.torsionBy W.toAffine.Point 2) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0)
    (h : Affine.Point.xCoord P = Affine.Point.xCoord Q) : P = Q := by
  rcases (Affine.Point.xCoord_eq_xCoord_iff hP0 hQ0).mp h with h | h
  · exact h
  · -- `P` has order dividing two, so `P = -P = Q`.
    have hneg : -P = P := neg_eq_of_add_eq_zero_left (AddSubgroup.mem_torsionBy_two_iff.mp hP)
    grind

variable (W)

/-- The map sending `0` to `none` and a nonzero point of `E(F)[2]` to its `x`-coordinate, a root
of the two-division cubic. -/
private noncomputable def twoTorsionToRoots [W.IsElliptic] :
    AddSubgroup.torsionBy W.toAffine.Point 2 → Option W.twoTorsionPolynomial.roots.toFinset :=
  fun P ↦ if h : (P : W.toAffine.Point) = 0 then none else
    some ⟨Affine.Point.xCoord (P : W.toAffine.Point),
      Multiset.mem_toFinset.mpr (xCoord_mem_roots_twoTorsionPolynomial P.property h)⟩

private theorem twoTorsionToRoots_injective [W.IsElliptic] :
    Function.Injective W.twoTorsionToRoots := by
  intro P Q h
  by_cases hP : (P : W.toAffine.Point) = 0 <;> by_cases hQ : (Q : W.toAffine.Point) = 0 <;>
    simp only [twoTorsionToRoots, hP, hQ, dite_true, dite_false, reduceCtorEq, Option.some.injEq,
      Subtype.mk.injEq] at h
  · exact Subtype.ext (hP.trans hQ.symm)
  · exact Subtype.ext (eq_of_xCoord_eq_of_mem_torsionBy_two P.property hP hQ h)

/-- `E(F)[2]` is finite: it injects into the roots of the two-division cubic, with `0` added. -/
private theorem finite_torsionBy_two [W.IsElliptic] :
    Finite (AddSubgroup.torsionBy W.toAffine.Point 2) :=
  Finite.of_injective _ W.twoTorsionToRoots_injective

/-- Away from characteristic `2`, every root of the two-division cubic is the `x`-coordinate of a
point of order two, so the map to the roots is surjective. -/
private theorem twoTorsionToRoots_surjective [NeZero (2 : F)] [W.IsElliptic] :
    Function.Surjective W.twoTorsionToRoots := by
  rintro (_ | ⟨x, hx⟩)
  · exact ⟨0, by simp [twoTorsionToRoots]⟩
  · rw [Multiset.mem_toFinset, W.mem_roots_twoTorsionPolynomial_iff W.isUnit_Δ.ne_zero,
      Affine.Point.isRoot_twoTorsionPolynomial_iff inferInstance W.isUnit_Δ.ne_zero] at hx
    obtain ⟨y, h, hP⟩ := hx
    refine ⟨⟨_, AddSubgroup.mem_torsionBy_two_iff.mpr hP⟩, ?_⟩
    simp [twoTorsionToRoots, Affine.Point.some_ne_zero]

/-- **`E(F)[2]` has at most one more element than the two-division cubic has roots in `F`**, in
every characteristic: the nonzero points of order dividing two are determined by their
`x`-coordinates, which are roots. -/
theorem natCard_torsionBy_two_le [W.IsElliptic] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) ≤
      #W.twoTorsionPolynomial.roots.toFinset + 1 := by
  rw [← Nat.card_eq_finsetCard, ← Finite.card_option]
  exact Nat.card_le_card_of_injective _ W.twoTorsionToRoots_injective

/-- **`E(F)[2]` has one more element than the two-division cubic has roots in `F`**, away from
characteristic `2`: the nonzero points of order two are the points `(x, -(a₁x + a₃) / 2)` over
the roots `x` of the cubic. -/
theorem natCard_torsionBy_two [NeZero (2 : F)] [W.IsElliptic] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) =
      #W.twoTorsionPolynomial.roots.toFinset + 1 := by
  rw [← Nat.card_eq_finsetCard, ← Finite.card_option]
  exact Nat.card_eq_of_bijective _
    ⟨W.twoTorsionToRoots_injective, W.twoTorsionToRoots_surjective⟩

/-- **`E(F)[2]` has at most four elements.** -/
theorem natCard_torsionBy_two_le_four [W.IsElliptic] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) ≤ 4 :=
  W.natCard_torsionBy_two_le.trans (Nat.add_le_add_right Cubic.card_roots_le 1)

/-- **`E(F)[2]` has `1`, `2` or `4` elements**, in every characteristic: it has at most four
elements, and three is excluded since every nonzero element has order two, which divides the
order of the group. -/
theorem natCard_torsionBy_two_eq_one_or_two_or_four [W.IsElliptic] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) = 1 ∨
      Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) = 2 ∨
      Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) = 4 := by
  have := W.finite_torsionBy_two
  have hle := W.natCard_torsionBy_two_le_four
  have hpos : 0 < Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) := Nat.card_pos
  have h3 : Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) ≠ 3 := by
    intro h3
    have : Nontrivial (AddSubgroup.torsionBy W.toAffine.Point 2) :=
      Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨P, hP⟩ := exists_ne (0 : AddSubgroup.torsionBy W.toAffine.Point 2)
    have := addOrderOf_dvd_natCard P
    rw [h3, addOrderOf_eq_prime (p := 2) (by simp [Subtype.ext_iff, two_nsmul,
      ← AddSubgroup.mem_torsionBy_two_iff]) hP] at this
    norm_num at this
  omega

/-- **Full rational two-torsion**: all four points of order dividing two of `W` are defined over
the base field `F`, that is, the subgroup `E(F)[2]` of points over `F` killed by `2` has four
elements. Away from characteristic `2` this means that the two-division cubic
`4x³ + b₂x² + 2b₄x + b₆` splits over `F` (`WeierstrassCurve.fullRationalTwo_iff_splits`). -/
def FullRationalTwo : Prop :=
  Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) = 4

/-- **A rational point of order two**: `W` has a nonzero point over the base field `F` killed by
`2`. Away from characteristic `2` this means that the two-division cubic
`4x³ + b₂x² + 2b₄x + b₆` has a root in `F` (`WeierstrassCurve.rationalTwo_iff_exists_isRoot`). -/
def RationalTwo : Prop :=
  ∃ P : W.toAffine.Point, P ≠ 0 ∧ 2 • P = 0

theorem fullRationalTwo_def :
    W.FullRationalTwo ↔ Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) = 4 :=
  Iff.rfl

theorem rationalTwo_def : W.RationalTwo ↔ ∃ P : W.toAffine.Point, P ≠ 0 ∧ 2 • P = 0 :=
  Iff.rfl

/-- **A rational point of order two exists exactly when `E(F)[2]` is nontrivial.** -/
theorem rationalTwo_iff_torsionBy_two_ne_bot :
    W.RationalTwo ↔ AddSubgroup.torsionBy W.toAffine.Point 2 ≠ ⊥ := by
  simp [rationalTwo_def, AddSubgroup.ne_bot_iff_exists_ne_zero, two_nsmul, two_zsmul, and_comm]

/-- **A rational point of order two lies over a root of the two-division cubic**, in every
characteristic and with no nonsingularity hypothesis: its `x`-coordinate is a root. -/
theorem RationalTwo.exists_isRoot (h : W.RationalTwo) :
    ∃ x, W.twoTorsionPolynomial.toPoly.IsRoot x := by
  obtain ⟨P, hP0, hP⟩ := h
  obtain ⟨x, y, hxy, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hP0
  exact ⟨x, Affine.Point.isRoot_twoTorsionPolynomial_of_add_self hxy (by rwa [two_nsmul] at hP)⟩

/-- **A rational point of order two exists exactly when `E(F)[2]` has at least two elements.** -/
theorem rationalTwo_iff_one_lt_natCard [W.IsElliptic] :
    W.RationalTwo ↔ 1 < Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) := by
  have := W.finite_torsionBy_two
  rw [rationalTwo_iff_torsionBy_two_ne_bot, Finite.one_lt_card_iff_nontrivial,
    AddSubgroup.nontrivial_iff_ne_bot]

/-- **Full rational two-torsion gives a rational point of order two.** -/
theorem FullRationalTwo.rationalTwo (h : W.FullRationalTwo) : W.RationalTwo := by
  have h4 := (fullRationalTwo_def W).mp h
  have := Nat.finite_of_card_ne_zero (h4.trans_ne four_ne_zero)
  rw [rationalTwo_iff_torsionBy_two_ne_bot, ← AddSubgroup.nontrivial_iff_ne_bot,
    ← Finite.one_lt_card_iff_nontrivial, h4]
  norm_num

/-- **Full rational two-torsion is three rational roots of the two-division cubic.** In
characteristic `2` neither holds: the cubic has degree at most two, and `E(F)[2]` has at most one
more element than it has roots. -/
theorem fullRationalTwo_iff_card_roots_toFinset [W.IsElliptic] :
    W.FullRationalTwo ↔ #W.twoTorsionPolynomial.roots.toFinset = 3 := by
  rw [fullRationalTwo_def]
  by_cases h2 : (2 : F) = 0
  · have ha : W.twoTorsionPolynomial.a = 0 := by
      rw [twoTorsionPolynomial_a, show (4 : F) = 2 * 2 by norm_num, h2, zero_mul]
    have hroots : #W.twoTorsionPolynomial.roots.toFinset ≤ 2 :=
      (Multiset.toFinset_card_le _).trans
        ((card_roots' _).trans (Cubic.natDegree_of_a_eq_zero ha))
    have := W.natCard_torsionBy_two_le
    omega
  · have : NeZero (2 : F) := ⟨h2⟩
    rw [natCard_torsionBy_two]
    omega

/-- **Full rational two-torsion is the splitting of the two-division cubic over the base field**,
away from characteristic `2`: the cubic `4x³ + b₂x² + 2b₄x + b₆` is then a product of linear
factors over `F`. -/
theorem fullRationalTwo_iff_splits [NeZero (2 : F)] [W.IsElliptic] :
    W.FullRationalTwo ↔ W.twoTorsionPolynomial.toPoly.Splits := by
  have ha := W.twoTorsionPolynomial_a_ne_zero
  have hdeg := Cubic.natDegree_of_a_ne_zero ha
  rw [fullRationalTwo_iff_card_roots_toFinset, splits_iff_card_roots, hdeg, Cubic.roots]
  refine ⟨fun h ↦ le_antisymm (hdeg ▸ card_roots' _) (h ▸ Multiset.toFinset_card_le _),
    fun h ↦ ?_⟩
  -- The cubic splits, and its discriminant `16Δ` is nonzero, so its three roots are distinct.
  have hsplit : (W.twoTorsionPolynomial.toPoly.map (RingHom.id F)).Splits := by
    rwa [Polynomial.map_id, splits_iff_card_roots, hdeg]
  have hnodup := (Cubic.discr_ne_zero_iff_roots_nodup ha hsplit).mp
    (W.twoTorsionPolynomial_discr_ne_zero_of_isElliptic (Ne.isUnit (NeZero.ne 2)))
  rw [Cubic.map_roots, Polynomial.map_id] at hnodup
  rw [Multiset.toFinset_card_of_nodup hnodup, h]

/-- **A rational point of order two is a rational root of the two-division cubic**, away from
characteristic `2`. -/
theorem rationalTwo_iff_exists_isRoot [NeZero (2 : F)] [W.IsElliptic] :
    W.RationalTwo ↔ ∃ x, W.twoTorsionPolynomial.toPoly.IsRoot x := by
  refine ⟨RationalTwo.exists_isRoot W, fun h ↦ ?_⟩
  rw [rationalTwo_iff_one_lt_natCard, natCard_torsionBy_two]
  simpa [Finset.Nonempty, W.mem_roots_twoTorsionPolynomial_iff W.isUnit_Δ.ne_zero] using h

/-- **Full rational two-torsion is invariant under a change of variables.** -/
@[simp]
theorem fullRationalTwo_smul_iff (C : VariableChange F) :
    (C • W).FullRationalTwo ↔ W.FullRationalTwo := by
  let e := Affine.Point.addEquivVariableChange W C
  rw [fullRationalTwo_def, fullRationalTwo_def,
    Nat.card_congr (e.toEquiv.subtypeEquiv fun P ↦ ?_)]
  simp only [AddSubgroup.mem_torsionBy_two_iff, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    ← map_add, map_eq_zero_iff e e.injective]

/-- **A rational point of order two persists under a change of variables.** -/
@[simp]
theorem rationalTwo_smul_iff (C : VariableChange F) :
    (C • W).RationalTwo ↔ W.RationalTwo := by
  let e := Affine.Point.addEquivVariableChange W C
  refine ⟨fun ⟨P, hP, h2⟩ ↦ ⟨e P, (map_ne_zero_iff e e.injective).mpr hP, ?_⟩,
    fun ⟨P, hP, h2⟩ ↦ ⟨e.symm P, (map_ne_zero_iff e.symm e.symm.injective).mpr hP, ?_⟩⟩
  · rw [← map_nsmul, h2, map_zero]
  · rw [← map_nsmul, h2, map_zero]

end RationalTwo

/-! ### Short Weierstrass models -/

section ShortCurve

variable {F : Type*} [Field F] [DecidableEq F] [NeZero (2 : F)] {A B : F}

/-- **A point of order two on `y² = x³ + Ax + B` lies over a root of `x³ + Ax + B`**, in
characteristic different from `2`: if `E[2]` is nontrivial then the cubic has a root. No
nonsingularity of the curve is needed; the converse, `torsionBy_two_shortCurve_ne_bot_iff`, needs
it, since a root at the singular point of a singular cubic gives no point. -/
theorem exists_root_of_torsionBy_two_shortCurve_ne_bot
    (h : AddSubgroup.torsionBy (shortCurve A B).toAffine.Point 2 ≠ ⊥) :
    ∃ x : F, x ^ 3 + A * x + B = 0 := by
  obtain ⟨x, hx⟩ := ((rationalTwo_iff_torsionBy_two_ne_bot _).mpr h).exists_isRoot
  refine ⟨x, ?_⟩
  rw [Polynomial.IsRoot.def, eval_toPoly_twoTorsionPolynomial_shortCurve] at hx
  have h4 : (4 : F) ≠ 0 := by
    simpa using (shortCurve A B).twoTorsionPolynomial_a_ne_zero
  exact (mul_eq_zero.mp hx).resolve_left h4

/-- **The curve `y² = x³ + Ax + B` has a point of order two exactly when `x³ + Ax + B` has a
root**, for an elliptic curve in characteristic different from `2`: `E[2] ≠ 0` if and only if
the cubic has a root in the base field. -/
theorem torsionBy_two_shortCurve_ne_bot_iff [(shortCurve A B).IsElliptic] :
    AddSubgroup.torsionBy (shortCurve A B).toAffine.Point 2 ≠ ⊥ ↔
      ∃ x : F, x ^ 3 + A * x + B = 0 := by
  have h4 : (4 : F) ≠ 0 := by
    simpa using (shortCurve A B).twoTorsionPolynomial_a_ne_zero
  rw [← rationalTwo_iff_torsionBy_two_ne_bot, rationalTwo_iff_exists_isRoot]
  simp [eval_toPoly_twoTorsionPolynomial_shortCurve, h4]

end ShortCurve

end WeierstrassCurve
