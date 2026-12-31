/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Invariant
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant

/-!
# The `j`-invariant at a root of the `3`-division polynomial

Let `W` be a Weierstrass curve over a commutative ring `R` and let `x : R` be a root of the
`3`-division polynomial `Ψ₃`. Over a field, if `W` is nonsingular, `x` is the abscissa of a point
`P` of order `3` over an algebraic closure, and `{O, P, -P}` is a subgroup of order `3` whose
abscissa is defined over the ground field.
This file shows that the `j`-invariant of `W` then lies on the `j`-line of the modular curve
`X₀(3)`: in its Hauptmodul `u`,

`j · u = (u + 27)(u + 3)³`,

with `u = Δ / Ψ₂Sq(x)²` (`WeierstrassCurve.j_mul_eq_of_eval_Ψ₃_eq_zero`). Geometrically `Ψ₂Sq(x)`
is `ψ₂(P)² = (2y + a₁x + a₃)²`, which is a unit because `P` is not a point of order `2`
(`WeierstrassCurve.isUnit_eval_Ψ₂Sq_of_eval_Ψ₃_eq_zero`), and `u` is a unit as well, so the
parameter avoids the two cusps `u = 0` and `u = ∞` of `X₀(3)`
(`WeierstrassCurve.exists_isUnit_j_mul_eq_of_eval_Ψ₃_eq_zero`).

The proof is a computation with the invariants of the curve translated so that `x` becomes `0`.
After the translation `X ↦ X + x`, the invariants `b₂, b₄, b₆, b₈` become

`T = b₂ + 12x`, `I = 6x² + b₂x + b₄` (`WeierstrassCurve.invar` at `x`), `B = Ψ₂Sq(x)`,
`Ψ₃(x)`,

and the `b`-relation `4b₈ = b₂b₆ - b₄²` becomes `T·B = I²` at a root of `Ψ₃`
(`WeierstrassCurve.four_mul_Ψ₃`; `WeierstrassCurve.C_Δ` and `WeierstrassCurve.C_c₄` give `Δ` and
`c₄` in the same invariants). With it,
`Δ = I³ - 27B² = B(TI - 27B)` and `c₄ B² = I(I³ - 24B²)`, which give the three statements above.
The relations `T·B = I²` and `Δ = I³ - 27B²`, and the resulting unit `Ψ₂Sq(x)`, are proved in
`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant`.
Nothing here depends on the characteristic of `R`.

## Main results

* `WeierstrassCurve.j_mul_eq_of_eval_Ψ₃_eq_zero`: if `u Ψ₂Sq(x)² = Δ`, then
  `j u = (u + 27)(u + 3)³`.
* `WeierstrassCurve.exists_isUnit_j_mul_eq_of_eval_Ψ₃_eq_zero`: such a `u` exists and is a unit.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1 (the invariants of a
  Weierstrass equation and their transformation under a change of variables) and Exercise 3.7
  (the division polynomials).
* A. J. Barrios, *Explicit classification of isogeny graphs of rational elliptic curves*,
  arXiv:2208.05603v1 (2022), Theorem 2.3 and Table 1, for the `j`-map
  `j = (u + 27)(u + 3)³ / u` of `X₀(3)`.
-/

public section

open Polynomial

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) {x : R}

/-- **The `j`-invariant at a root of `Ψ₃` lies on the `j`-line of `X₀(3)`.** If `x` is a root of the
`3`-division polynomial of an elliptic curve over a commutative ring and `u Ψ₂Sq(x)² = Δ`, then
`j u = (u + 27)(u + 3)³`. -/
theorem j_mul_eq_of_eval_Ψ₃_eq_zero [W.IsElliptic] (hx : W.Ψ₃.eval x = 0) {u : R}
    (hu : u * W.Ψ₂Sq.eval x ^ 2 = W.Δ) : W.j * u = (u + 27) * (u + 3) ^ 3 := by
  have hb := W.translated_b_relation_of_eval_Ψ₃_eq_zero hx
  have hj : W.j * W.Δ = W.c₄ ^ 3 := by
    rw [j, mul_comm, ← coe_Δ', Units.mul_inv_cancel_left]
  have h4 := congr(eval x $W.C_c₄)
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_C, eval_X, eval_ofNat] at h4
  -- `c₄ Ψ₂Sq(x)² = invar(x) (invar(x)³ - 24 Ψ₂Sq(x)²)`
  have hc : W.c₄ * W.Ψ₂Sq.eval x ^ 2 =
      W.invar.eval x * (W.invar.eval x ^ 3 - 24 * W.Ψ₂Sq.eval x ^ 2) := by
    linear_combination W.Ψ₂Sq.eval x ^ 2 * h4 +
      ((W.b₂ + 12 * x) * W.Ψ₂Sq.eval x + W.invar.eval x ^ 2) * hb
  -- Cancel the unit `Ψ₂Sq(x)⁸`: both sides become `invar(x)³ (invar(x)³ - 24 Ψ₂Sq(x)²)³`.
  refine ((W.isUnit_eval_Ψ₂Sq_of_eval_Ψ₃_eq_zero hx).pow 8).mul_right_cancel ?_
  calc W.j * u * W.Ψ₂Sq.eval x ^ 8 = W.c₄ ^ 3 * W.Ψ₂Sq.eval x ^ 6 := by
        linear_combination W.j * W.Ψ₂Sq.eval x ^ 6 * hu + W.Ψ₂Sq.eval x ^ 6 * hj
    _ = (W.Δ + 27 * W.Ψ₂Sq.eval x ^ 2) * (W.Δ + 3 * W.Ψ₂Sq.eval x ^ 2) ^ 3 := by
        rw [W.Δ_eq_of_eval_Ψ₃_eq_zero hx]
        linear_combination ((W.c₄ * W.Ψ₂Sq.eval x ^ 2) ^ 2 + W.c₄ * W.Ψ₂Sq.eval x ^ 2 *
          (W.invar.eval x * (W.invar.eval x ^ 3 - 24 * W.Ψ₂Sq.eval x ^ 2)) +
          (W.invar.eval x * (W.invar.eval x ^ 3 - 24 * W.Ψ₂Sq.eval x ^ 2)) ^ 2) * hc
    _ = (u + 27) * (u + 3) ^ 3 * W.Ψ₂Sq.eval x ^ 8 := by
        rw [← hu]
        ring

/-- **A root of `Ψ₃` gives a point of `X₀(3)` away from the cusps.** If `x` is a root of the
`3`-division polynomial of an elliptic curve over a commutative ring, there is a unit `u` with
`j u = (u + 27)(u + 3)³`, namely `u = Δ / Ψ₂Sq(x)²`. -/
theorem exists_isUnit_j_mul_eq_of_eval_Ψ₃_eq_zero [W.IsElliptic] (hx : W.Ψ₃.eval x = 0) :
    ∃ u : R, IsUnit u ∧ W.j * u = (u + 27) * (u + 3) ^ 3 := by
  obtain ⟨B, hB⟩ := W.isUnit_eval_Ψ₂Sq_of_eval_Ψ₃_eq_zero hx
  refine ⟨W.Δ * ↑(B⁻¹ ^ 2), W.isUnit_Δ.mul (Units.isUnit _),
    W.j_mul_eq_of_eval_Ψ₃_eq_zero hx ?_⟩
  rw [← hB]
  simp [mul_assoc, ← mul_pow]

end WeierstrassCurve
