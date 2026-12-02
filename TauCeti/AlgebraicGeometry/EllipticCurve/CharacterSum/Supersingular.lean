/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Equation
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular
-- Proof-only: `deg Ψ₂Sq ≤ 3`.
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
-- Proof-only: the Frobenius trace as a character sum.
import TauCeti.AlgebraicGeometry.EllipticCurve.CharacterSum
-- Proof-only: `Ψ₂Sq = 4 (X³ + a₂X² + a₄X + a₆)` in normal form.
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
-- Proof-only: the trace criterion `W` supersingular `↔ p ∣ a_q`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
-- Proof-only: multiplicativity of the coefficient of `X ^ (q - 1)` in `g ^ ((q - 1) / 2)`.
import TauCeti.Algebra.Polynomial.PowChar
-- Proof-only: `∑ x, g(x) = -g.coeff (q - 1)` for `deg g < 2 (q - 1)`.
import TauCeti.FieldTheory.Finite.PowerSums

/-!
# Supersingularity from the coefficients of `Ψ₂Sq ^ ((p - 1) / 2)`

Let `W` be an elliptic curve over a finite field `F` of odd characteristic `p` with `q` elements.
Completing the square writes `W` as `(2y + a₁x + a₃)² = Ψ₂Sq(x)`, where
`Ψ₂Sq = 4X³ + b₂X² + 2b₄X + b₆`, so the trace of Frobenius is the character sum
`a_q = -∑ₓ χ(Ψ₂Sq(x))`. In `F` the quadratic character is Euler's `χ(a) = a ^ ((q - 1) / 2)`, and
summing the polynomial `Ψ₂Sq ^ ((q - 1) / 2)`, of degree below `2 (q - 1)`, over `F` picks out
minus its coefficient of `X ^ (q - 1)`. Hence `a_q` reduces modulo `p` to the coefficient of
`X ^ (q - 1)` in `Ψ₂Sq ^ ((q - 1) / 2)`.

That coefficient is the norm from `F` to `𝔽_p` of the coefficient `A` of `X ^ (p - 1)` in
`Ψ₂Sq ^ ((p - 1) / 2)` (`Polynomial.coeff_pow_pow_sub_one_div_two`), so it vanishes exactly when
`A` does. With the trace criterion (`W` is supersingular exactly when `p ∣ a_q`), this is
Silverman's criterion V.4.1(a): `W` is supersingular exactly when `A = 0`. For a model
`y² = f(x)` in normal form `Ψ₂Sq = 4f`, so the criterion reads off the coefficient of `X ^ (p - 1)`
in `f ^ ((p - 1) / 2)`; for the Legendre curve `y² = x (x - 1) (x - λ)` this is the coefficient of
`X ^ (p - 1)` in `(X (X - 1) (X - λ)) ^ ((p - 1) / 2)`, the polynomial in `λ` whose roots are the
supersingular Legendre parameters (Silverman V.4.1(b)).

The coefficient `A` is, up to a nonzero constant, the Hasse invariant of `W`. The criterion is
stated over finite fields; extending it to all fields of characteristic `p` needs, in addition,
that a supersingular curve is defined over a finite field (Silverman V.3.1(a)).

## Main results

* `WeierstrassCurve.intCast_frobeniusTrace_eq_coeff_Ψ₂Sq_pow`: over a finite field of odd
  characteristic with `q` elements, `a_q` is the coefficient of `X ^ (q - 1)` in
  `Ψ₂Sq ^ ((q - 1) / 2)` modulo the characteristic.
* `WeierstrassCurve.isSupersingular_iff_coeff_Ψ₂Sq_pow_eq_zero`: an elliptic curve over a finite
  field of odd characteristic `p` is supersingular exactly when the coefficient of `X ^ (p - 1)` in
  `Ψ₂Sq ^ ((p - 1) / 2)` vanishes.
* `WeierstrassCurve.isSupersingular_iff_coeff_pow_eq_zero_of_isCharNeTwoNF`: the same for
  `y² = f(x)`, with `f` in place of `Ψ₂Sq`.
* `TauCeti.isSupersingular_legendre_iff`: the Legendre curve `y² = x (x - 1) (x - λ)` is
  supersingular exactly when the coefficient of `X ^ (p - 1)` in
  `(X (X - 1) (X - λ)) ^ ((p - 1) / 2)` vanishes.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], V.4.1.
-/

public section

open Polynomial

namespace WeierstrassCurve

variable {F : Type*} [Field F]

/-- **The trace of Frobenius modulo the characteristic**: over a finite field of odd
characteristic with `q` elements, the image of `a_q(W)` in the field is the coefficient of
`X ^ (q - 1)` in `Ψ₂Sq ^ ((q - 1) / 2)`, where `Ψ₂Sq = 4X³ + b₂X² + 2b₄X + b₆`. Singular models are
included. -/
theorem intCast_frobeniusTrace_eq_coeff_Ψ₂Sq_pow [Fintype F] (W : WeierstrassCurve F)
    (hF : ringChar F ≠ 2) :
    (W.frobeniusTrace : F) =
      (W.Ψ₂Sq ^ ((Fintype.card F - 1) / 2)).coeff (Fintype.card F - 1) := by
  classical
  have hq := FiniteField.odd_card_of_char_ne_two hF
  have hq' := Fintype.one_lt_card (α := F)
  -- Euler: `χ(a) = a ^ (q / 2)` in `F`, and `q / 2 = (q - 1) / 2` as `q` is odd
  have hpow : Fintype.card F / 2 = (Fintype.card F - 1) / 2 := by omega
  have hdeg : (W.Ψ₂Sq ^ ((Fintype.card F - 1) / 2)).natDegree < 2 * (Fintype.card F - 1) :=
    (natDegree_pow_le_of_le _ W.natDegree_Ψ₂Sq_le).trans_lt (by omega)
  rw [W.frobeniusTrace_eq_neg_sum_quadraticChar hF]
  push_cast
  simp_rw [quadraticChar_eq_pow_of_char_ne_two' hF, hpow, ← eval_pow]
  rw [TauCeti.FiniteField.sum_eval_of_natDegree_lt hdeg, neg_neg]

variable [Finite F] {p : ℕ} [CharP F p]

/-- **Silverman V.4.1(a)**: an elliptic curve `W` over a finite field of odd characteristic `p` is
supersingular exactly when the coefficient of `X ^ (p - 1)` in `Ψ₂Sq ^ ((p - 1) / 2)` vanishes,
where `Ψ₂Sq = 4X³ + b₂X² + 2b₄X + b₆` and `W` is `(2y + a₁x + a₃)² = Ψ₂Sq(x)`. -/
theorem isSupersingular_iff_coeff_Ψ₂Sq_pow_eq_zero (W : WeierstrassCurve F) [W.IsElliptic]
    (hp : p ≠ 2) :
    W.IsSupersingular p ↔ (W.Ψ₂Sq ^ ((p - 1) / 2)).coeff (p - 1) = 0 := by
  let := Fintype.ofFinite F
  obtain ⟨n, hprime, hcard⟩ := FiniteField.card F p
  have : ExpChar F p := .prime hprime
  -- the coefficient for `q = p ^ n` is the norm of the coefficient for `p`, which vanishes
  -- exactly when the latter does, as `n ≥ 1`
  have hn : ∑ i ∈ Finset.range n, p ^ i ≠ 0 :=
    (Finset.sum_pos (fun i _ ↦ pow_pos hprime.pos i) (Finset.nonempty_range_iff.2 n.ne_zero)).ne'
  rw [isSupersingular_iff_dvd_frobeniusTrace, ← CharP.intCast_eq_zero_iff F p,
    W.intCast_frobeniusTrace_eq_coeff_Ψ₂Sq_pow (by rwa [ringChar.eq F p]), hcard,
    coeff_pow_pow_sub_one_div_two (W.natDegree_Ψ₂Sq_le.trans (by norm_num))
      (hprime.odd_of_ne_two hp), pow_eq_zero_iff hn]

/-- **Silverman V.4.1(a) in normal form**: the elliptic curve `y² = f(x)`, with
`f = X³ + a₂X² + a₄X + a₆`, over a finite field of odd characteristic `p` is supersingular exactly
when the coefficient of `X ^ (p - 1)` in `f ^ ((p - 1) / 2)` vanishes. -/
theorem isSupersingular_iff_coeff_pow_eq_zero_of_isCharNeTwoNF (W : WeierstrassCurve F)
    [W.IsElliptic] [W.IsCharNeTwoNF] (hp : p ≠ 2) :
    W.IsSupersingular p ↔
      ((X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) ^ ((p - 1) / 2)).coeff (p - 1) = 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero (by rwa [ringChar.eq F p])
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  rw [W.isSupersingular_iff_coeff_Ψ₂Sq_pow_eq_zero hp, Ψ₂Sq_of_isCharNeTwoNF, mul_pow, ← C_pow,
    coeff_C_mul, mul_eq_zero, or_iff_right (pow_ne_zero _ h4)]

end WeierstrassCurve

namespace TauCeti

open WeierstrassCurve

variable {F : Type*} [Field F] [Finite F] {p : ℕ} [CharP F p]

/-- **Supersingular Legendre curves** (the coefficient form of Silverman V.4.1(b), over a finite
field): over a finite field of odd characteristic `p`, the elliptic curve `y² = x (x - 1) (x - λ)`
is supersingular exactly when the coefficient of `X ^ (p - 1)` in
`(X (X - 1) (X - λ)) ^ ((p - 1) / 2)` vanishes. -/
theorem isSupersingular_legendre_iff (l : F) [(legendre l).IsElliptic] (hp : p ≠ 2) :
    (legendre l).IsSupersingular p ↔
      ((X * (X - 1) * (X - C l)) ^ ((p - 1) / 2)).coeff (p - 1) = 0 := by
  -- the cubic of `legendre l` is `X³ - (1 + l) X² + l X = X (X - 1) (X - l)`
  have hf : X ^ 3 + C (legendre l).a₂ * X ^ 2 + C (legendre l).a₄ * X + C (legendre l).a₆ =
      X * (X - 1) * (X - C l) := by
    simp only [legendre_a₂, legendre_a₄, legendre_a₆, map_neg, map_add, map_one, map_zero]
    ring
  rw [isSupersingular_iff_coeff_pow_eq_zero_of_isCharNeTwoNF _ hp, hf]

end TauCeti
