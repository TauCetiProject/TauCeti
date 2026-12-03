/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.TwoTorsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

/-!
# Translation by a point of order two, and the `x`-coordinate of a double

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
* `WeierstrassCurve.torsionBy_two_shortCurve_ne_bot_iff`: away from characteristic `2`, the
  curve `y² = x³ + Ax + B` has a point of order two exactly when `x³ + Ax + B` has a root, and
  `WeierstrassCurve.exists_root_of_torsionBy_two_shortCurve_ne_bot` is the forward direction,
  which needs no nonsingularity.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.2.3 and X.1.4.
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

variable {F : Type*} [Field F] [DecidableEq F] [NeZero (2 : F)] {A B : F}

/-- **A point of order two on `y² = x³ + Ax + B` lies over a root of `x³ + Ax + B`**, in
characteristic different from `2`: if `E[2]` is nontrivial then the cubic has a root. No
nonsingularity of the curve is needed; the converse, `torsionBy_two_shortCurve_ne_bot_iff`, needs
it, since a root at the singular point of a singular cubic gives no point. -/
theorem exists_root_of_torsionBy_two_shortCurve_ne_bot
    (h : AddSubgroup.torsionBy (shortCurve A B).toAffine.Point 2 ≠ ⊥) :
    ∃ x : F, x ^ 3 + A * x + B = 0 := by
  obtain ⟨⟨P, hP⟩, hP0⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp h
  rw [Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff, two_zsmul] at hP
  rcases P with _ | ⟨x, y, hxy⟩
  · exact absurd rfl hP0
  refine ⟨x, ?_⟩
  have hx := Affine.Point.isRoot_twoTorsionPolynomial_of_add_self hxy hP
  rw [Polynomial.IsRoot.def, eval_toPoly_twoTorsionPolynomial_shortCurve] at hx
  have h4 : (4 : F) ≠ 0 := by
    simpa [show (4 : F) = 2 * 2 by norm_num] using NeZero.ne (2 : F)
  exact (mul_eq_zero.mp hx).resolve_left h4

/-- **The curve `y² = x³ + Ax + B` has a point of order two exactly when `x³ + Ax + B` has a
root**, for an elliptic curve in characteristic different from `2`: `E[2] ≠ 0` if and only if
the cubic has a root in the base field. -/
theorem torsionBy_two_shortCurve_ne_bot_iff [(shortCurve A B).IsElliptic] :
    AddSubgroup.torsionBy (shortCurve A B).toAffine.Point 2 ≠ ⊥ ↔
      ∃ x : F, x ^ 3 + A * x + B = 0 := by
  refine ⟨exists_root_of_torsionBy_two_shortCurve_ne_bot, fun ⟨x, hx⟩ ↦ ?_⟩
  have hroot : (shortCurve A B).twoTorsionPolynomial.toPoly.IsRoot x := by
    rw [Polynomial.IsRoot.def, eval_toPoly_twoTorsionPolynomial_shortCurve, hx, mul_zero]
  obtain ⟨y, hxy, hP⟩ := (Affine.Point.isRoot_twoTorsionPolynomial_iff inferInstance
    (shortCurve A B).isUnit_Δ.ne_zero x).mp hroot
  refine AddSubgroup.ne_bot_iff_exists_ne_zero.mpr ⟨⟨_, ?_⟩, fun h0 ↦
    Affine.Point.some_ne_zero hxy (congrArg Subtype.val h0)⟩
  rw [Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff, two_zsmul]
  exact hP

end WeierstrassCurve
