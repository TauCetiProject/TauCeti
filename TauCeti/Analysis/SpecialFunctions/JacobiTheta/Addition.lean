/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.RiemannFormula

/-!
# Addition and duplication formulas for the theta functions

This file proves the addition formulas of Jacobi's theta functions (DLMF 20.7.6–20.7.9): for all
complex `z`, `w` and `τ`, writing `θⱼ(u)` for `θⱼ(u|τ)`,

  `θ₁(z + w)θ₁(z - w)θ₄²(0) = θ₃²(z)θ₂²(w) - θ₂²(z)θ₃²(w) = θ₁²(z)θ₄²(w) - θ₄²(z)θ₁²(w)`,
  `θ₂(z + w)θ₂(z - w)θ₄²(0) = θ₄²(z)θ₂²(w) - θ₁²(z)θ₃²(w) = θ₂²(z)θ₄²(w) - θ₃²(z)θ₁²(w)`,
  `θ₃(z + w)θ₃(z - w)θ₄²(0) = θ₄²(z)θ₃²(w) - θ₁²(z)θ₂²(w) = θ₃²(z)θ₄²(w) - θ₂²(z)θ₁²(w)`,
  `θ₄(z + w)θ₄(z - w)θ₄²(0) = θ₃²(z)θ₃²(w) - θ₂²(z)θ₂²(w) = θ₄²(z)θ₄²(w) - θ₁²(z)θ₁²(w)`,

the mixed formula `θ₁(z + w)θ₃(z - w)θ₂(0)θ₄(0) = θ₁(z)θ₃(z)θ₂(w)θ₄(w) + θ₂(z)θ₄(z)θ₁(w)θ₃(w)`
and, at `w = z`, the duplication formula (DLMF 20.7.10)

  `2 θ₁(z)θ₂(z)θ₃(z)θ₄(z) = θ₁(2z)θ₂(0)θ₃(0)θ₄(0)`.

At `w = 0` the addition formulas are the quadratic relations, and they are the theta-function
form of the addition theorems of the Jacobian elliptic functions: divided by `θ₄²(z)θ₄²(w)`, the
right side of the second form for `θ₄` is the common denominator `1 - k² sn²(u) sn²(v)` of those
theorems. The mixed formula also gives the derivative of a theta quotient (DLMF 20.7.25):

  `d/dz (θ₂(z)/θ₄(z)) = -θ₃²(0) θ₁(z)θ₃(z)/θ₄²(z)` wherever `θ₄(z) ≠ 0`,

the theta-function form of `cn′ = -sn dn`.

## Implementation notes

All the identities come from Riemann's theta formula
(`TauCeti.two_mul_jacobiThetaThree_mul_eq_sum`) at arguments shifted by half periods, as in
Mumford, Ch. I §5. Its instance at `(z + πτ/2, z + πτ/2, w, w)` reads
`2θ₂²(z)θ₃²(w) = θ₃(z + w)θ₃(z - w)θ₂²(0) + θ₂(z + w)θ₂(z - w)θ₃²(0) - θ₁(z + w)θ₁(z - w)θ₄²(0)`;
subtracting it from the same identity with `z` and `w` exchanged isolates the product of the
`θ₁`, and the half-period translations carry the result to `θ₂`, `θ₃` and `θ₄`. The mixed formula
is the instance at `(z + w + π/2 + πτ/2, z - w, πτ/2, π/2)`. Translated by `π/2`, its odd part
in `w` is `θ₂(0)θ₄(0)(θ₂(z + w)θ₄(z - w) - θ₂(z - w)θ₄(z + w)) = -2θ₁(z)θ₃(z)θ₁(w)θ₃(w)`, whose
derivative at `w = 0` is, by Jacobi's derivative formula `θ₁′(0) = θ₂(0)θ₃(0)θ₄(0)`, the
derivative of `θ₂/θ₄` up to the factor `2θ₂(0)θ₄(0)θ₄²(z)`.

## Main results

* `TauCeti.jacobiThetaOne_add_mul_jacobiThetaOne_sub_mul_jacobiThetaFour_zero_sq`, …,
  `TauCeti.jacobiThetaFour_add_mul_jacobiThetaFour_sub_mul_jacobiThetaFour_zero_sq`: the addition
  formulas, in the first of the two forms above; the primed versions give the second form.
* `jacobiThetaOne_add_mul_jacobiThetaThree_sub_mul_jacobiThetaTwo_zero_mul_jacobiThetaFour_zero`:
  the mixed formula.
* `TauCeti.two_mul_jacobiThetaOne_mul_jacobiThetaTwo_mul_jacobiThetaThree_mul_jacobiThetaFour`:
  the duplication formula.
* `TauCeti.hasDerivAt_jacobiThetaTwo_div_jacobiThetaFour`: the derivative of `θ₂/θ₄`.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §§21.2–21.22 and 21.6,
  and Ch. XXI, Misc. Ex. 1–5, pp. 487–488.
* D. Mumford, *Tata Lectures on Theta I*, Birkhäuser, 1983, Ch. I §5, Table III, p. 22.
* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, (1.4.22)–(1.4.53).
* NIST *Digital Library of Mathematical Functions*, 20.7.6–20.7.10 and 20.7.25.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-! ### Riemann's formula at prescribed arguments -/

/-- Riemann's theta formula, with the transformed arguments `a′, b′, c′, d′` given by equations so
that they can be written in the form the half-period translations apply to. -/
private theorem two_mul_jacobiThetaThree_mul_eq_sum_of_eq {a b c d a' b' c' d' : ℂ} (τ : ℂ)
    (ha : a' = (a + b + c + d) / 2) (hb : b' = (a + b - c - d) / 2)
    (hc : c' = (a - b + c - d) / 2) (hd : d' = (a - b - c + d) / 2) :
    2 * jacobiThetaThree a τ * jacobiThetaThree b τ * jacobiThetaThree c τ * jacobiThetaThree d τ =
      jacobiThetaOne a' τ * jacobiThetaOne b' τ * jacobiThetaOne c' τ * jacobiThetaOne d' τ +
        jacobiThetaTwo a' τ * jacobiThetaTwo b' τ * jacobiThetaTwo c' τ * jacobiThetaTwo d' τ +
        jacobiThetaThree a' τ * jacobiThetaThree b' τ * jacobiThetaThree c' τ *
          jacobiThetaThree d' τ +
        jacobiThetaFour a' τ * jacobiThetaFour b' τ * jacobiThetaFour c' τ *
          jacobiThetaFour d' τ := by
  subst ha hb hc hd
  exact two_mul_jacobiThetaThree_mul_eq_sum a b c d τ

/-- `M(z + w|τ)⁻¹ M(z - w|τ)⁻¹ = M(z|τ)⁻²`. -/
private theorem inv_thetaMultiplier_add_mul_inv_thetaMultiplier_sub (z w τ : ℂ) :
    (thetaMultiplier (z + w) τ)⁻¹ * (thetaMultiplier (z - w) τ)⁻¹ =
      (thetaMultiplier z τ)⁻¹ ^ 2 := by
  rw [← mul_inv, inv_pow, sq, thetaMultiplier_mul_thetaMultiplier,
    thetaMultiplier_mul_thetaMultiplier, add_add_sub_cancel]

/-- Riemann's formula at `(z + πτ/2, z + πτ/2, w, w)`:
`2θ₂²(z)θ₃²(w) = θ₃(z + w)θ₃(z - w)θ₂²(0) + θ₂(z + w)θ₂(z - w)θ₃²(0) - θ₁(z + w)θ₁(z - w)θ₄²(0)`.
-/
private theorem two_mul_jacobiThetaTwo_sq_mul_jacobiThetaThree_sq (z w τ : ℂ) :
    2 * jacobiThetaTwo z τ ^ 2 * jacobiThetaThree w τ ^ 2 =
      jacobiThetaThree (z + w) τ * jacobiThetaThree (z - w) τ * jacobiThetaTwo 0 τ ^ 2 +
        jacobiThetaTwo (z + w) τ * jacobiThetaTwo (z - w) τ * jacobiThetaThree 0 τ ^ 2 -
        jacobiThetaOne (z + w) τ * jacobiThetaOne (z - w) τ * jacobiThetaFour 0 τ ^ 2 := by
  have h := two_mul_jacobiThetaThree_mul_eq_sum_of_eq (a := z + π * τ / 2) (b := z + π * τ / 2)
    (c := w) (d := w) (a' := z + w + π * τ / 2) (b' := z - w + π * τ / 2) (c' := 0) (d' := 0) τ
    (by ring) (by ring) (by ring) (by ring)
  simp only [jacobiThetaOne_zero, jacobiThetaTwo_add_pi_mul_div_two,
    jacobiThetaThree_add_pi_mul_div_two, jacobiThetaFour_add_pi_mul_div_two] at h
  -- `h` is the claim multiplied by `M(z|τ)⁻²`, with `M(z + w|τ)⁻¹ M(z - w|τ)⁻¹` on the right
  refine mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero (thetaMultiplier_ne_zero z τ))) ?_
  linear_combination h + (jacobiThetaThree (z + w) τ * jacobiThetaThree (z - w) τ *
      jacobiThetaTwo 0 τ ^ 2 + jacobiThetaTwo (z + w) τ * jacobiThetaTwo (z - w) τ *
        jacobiThetaThree 0 τ ^ 2 - jacobiThetaOne (z + w) τ * jacobiThetaOne (z - w) τ *
          jacobiThetaFour 0 τ ^ 2) * inv_thetaMultiplier_add_mul_inv_thetaMultiplier_sub z w τ +
    (thetaMultiplier (z + w) τ)⁻¹ * (thetaMultiplier (z - w) τ)⁻¹ * jacobiThetaOne (z + w) τ *
      jacobiThetaOne (z - w) τ * jacobiThetaFour 0 τ ^ 2 * I_sq

/-- The previous identity at `(z + π/2, w + π/2)`:
`2θ₁²(z)θ₄²(w) = θ₃(z + w)θ₃(z - w)θ₂²(0) - θ₂(z + w)θ₂(z - w)θ₃²(0) + θ₁(z + w)θ₁(z - w)θ₄²(0)`.
-/
private theorem two_mul_jacobiThetaOne_sq_mul_jacobiThetaFour_sq (z w τ : ℂ) :
    2 * jacobiThetaOne z τ ^ 2 * jacobiThetaFour w τ ^ 2 =
      jacobiThetaThree (z + w) τ * jacobiThetaThree (z - w) τ * jacobiThetaTwo 0 τ ^ 2 -
        jacobiThetaTwo (z + w) τ * jacobiThetaTwo (z - w) τ * jacobiThetaThree 0 τ ^ 2 +
        jacobiThetaOne (z + w) τ * jacobiThetaOne (z - w) τ * jacobiThetaFour 0 τ ^ 2 := by
  have h := two_mul_jacobiThetaTwo_sq_mul_jacobiThetaThree_sq (z + π / 2) (w + π / 2) τ
  rw [show z + π / 2 + (w + π / 2) = z + w + π by ring,
    show z + π / 2 - (w + π / 2) = z - w by ring, jacobiThetaTwo_add_pi_div_two,
    jacobiThetaThree_add_pi_div_two, jacobiThetaOne_add_pi, jacobiThetaTwo_add_pi,
    jacobiThetaThree_add_pi] at h
  linear_combination h

/-! ### The addition formulas -/

/-- The addition formula `θ₁(z + w)θ₁(z - w)θ₄²(0) = θ₃²(z)θ₂²(w) - θ₂²(z)θ₃²(w)`, for all `z`,
`w` and `τ` (DLMF 20.7.6). -/
theorem jacobiThetaOne_add_mul_jacobiThetaOne_sub_mul_jacobiThetaFour_zero_sq (z w τ : ℂ) :
    jacobiThetaOne (z + w) τ * jacobiThetaOne (z - w) τ * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaThree z τ ^ 2 * jacobiThetaTwo w τ ^ 2 -
        jacobiThetaTwo z τ ^ 2 * jacobiThetaThree w τ ^ 2 := by
  have h₁ := two_mul_jacobiThetaTwo_sq_mul_jacobiThetaThree_sq z w τ
  have h₂ := two_mul_jacobiThetaTwo_sq_mul_jacobiThetaThree_sq w z τ
  rw [add_comm w z, ← neg_sub z w, jacobiThetaOne_neg, jacobiThetaTwo_neg,
    jacobiThetaThree_neg] at h₂
  linear_combination (h₁ - h₂) / 2

/-- The addition formula `θ₁(z + w)θ₁(z - w)θ₄²(0) = θ₁²(z)θ₄²(w) - θ₄²(z)θ₁²(w)`, for all `z`,
`w` and `τ` (DLMF 20.7.6). -/
theorem jacobiThetaOne_add_mul_jacobiThetaOne_sub_mul_jacobiThetaFour_zero_sq' (z w τ : ℂ) :
    jacobiThetaOne (z + w) τ * jacobiThetaOne (z - w) τ * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaOne z τ ^ 2 * jacobiThetaFour w τ ^ 2 -
        jacobiThetaFour z τ ^ 2 * jacobiThetaOne w τ ^ 2 := by
  have h₁ := two_mul_jacobiThetaOne_sq_mul_jacobiThetaFour_sq z w τ
  have h₂ := two_mul_jacobiThetaOne_sq_mul_jacobiThetaFour_sq w z τ
  rw [add_comm w z, ← neg_sub z w, jacobiThetaOne_neg, jacobiThetaTwo_neg,
    jacobiThetaThree_neg] at h₂
  linear_combination (h₂ - h₁) / 2

/-- The addition formula `θ₂(z + w)θ₂(z - w)θ₄²(0) = θ₄²(z)θ₂²(w) - θ₁²(z)θ₃²(w)`, for all `z`,
`w` and `τ` (DLMF 20.7.7). -/
theorem jacobiThetaTwo_add_mul_jacobiThetaTwo_sub_mul_jacobiThetaFour_zero_sq (z w τ : ℂ) :
    jacobiThetaTwo (z + w) τ * jacobiThetaTwo (z - w) τ * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaFour z τ ^ 2 * jacobiThetaTwo w τ ^ 2 -
        jacobiThetaOne z τ ^ 2 * jacobiThetaThree w τ ^ 2 := by
  have h := jacobiThetaOne_add_mul_jacobiThetaOne_sub_mul_jacobiThetaFour_zero_sq (z + π / 2) w τ
  rw [show z + π / 2 + w = z + w + π / 2 by ring, show z + π / 2 - w = z - w + π / 2 by ring,
    jacobiThetaOne_add_pi_div_two, jacobiThetaOne_add_pi_div_two, jacobiThetaThree_add_pi_div_two,
    jacobiThetaTwo_add_pi_div_two] at h
  linear_combination h

/-- The addition formula `θ₂(z + w)θ₂(z - w)θ₄²(0) = θ₂²(z)θ₄²(w) - θ₃²(z)θ₁²(w)`, for all `z`,
`w` and `τ` (DLMF 20.7.7). -/
theorem jacobiThetaTwo_add_mul_jacobiThetaTwo_sub_mul_jacobiThetaFour_zero_sq' (z w τ : ℂ) :
    jacobiThetaTwo (z + w) τ * jacobiThetaTwo (z - w) τ * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaTwo z τ ^ 2 * jacobiThetaFour w τ ^ 2 -
        jacobiThetaThree z τ ^ 2 * jacobiThetaOne w τ ^ 2 := by
  have h := jacobiThetaOne_add_mul_jacobiThetaOne_sub_mul_jacobiThetaFour_zero_sq' (z + π / 2) w τ
  rw [show z + π / 2 + w = z + w + π / 2 by ring, show z + π / 2 - w = z - w + π / 2 by ring,
    jacobiThetaOne_add_pi_div_two, jacobiThetaOne_add_pi_div_two, jacobiThetaOne_add_pi_div_two,
    jacobiThetaFour_add_pi_div_two] at h
  linear_combination h

/-- The addition formula `θ₄(z + w)θ₄(z - w)θ₄²(0) = θ₃²(z)θ₃²(w) - θ₂²(z)θ₂²(w)`, for all `z`,
`w` and `τ` (DLMF 20.7.9). -/
theorem jacobiThetaFour_add_mul_jacobiThetaFour_sub_mul_jacobiThetaFour_zero_sq (z w τ : ℂ) :
    jacobiThetaFour (z + w) τ * jacobiThetaFour (z - w) τ * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaThree z τ ^ 2 * jacobiThetaThree w τ ^ 2 -
        jacobiThetaTwo z τ ^ 2 * jacobiThetaTwo w τ ^ 2 := by
  have h := jacobiThetaOne_add_mul_jacobiThetaOne_sub_mul_jacobiThetaFour_zero_sq
    (z + π * τ / 2) w τ
  rw [show z + π * τ / 2 + w = z + w + π * τ / 2 by ring,
    show z + π * τ / 2 - w = z - w + π * τ / 2 by ring, jacobiThetaOne_add_pi_mul_div_two,
    jacobiThetaOne_add_pi_mul_div_two, jacobiThetaThree_add_pi_mul_div_two,
    jacobiThetaTwo_add_pi_mul_div_two] at h
  -- `h` is the claim multiplied by `-M(z|τ)⁻²`, with `M(z + w|τ)⁻¹ M(z - w|τ)⁻¹` on the left
  refine mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero (thetaMultiplier_ne_zero z τ))) ?_
  linear_combination -h - jacobiThetaFour (z + w) τ * jacobiThetaFour (z - w) τ *
      jacobiThetaFour 0 τ ^ 2 * inv_thetaMultiplier_add_mul_inv_thetaMultiplier_sub z w τ +
    (thetaMultiplier (z + w) τ)⁻¹ * (thetaMultiplier (z - w) τ)⁻¹ * jacobiThetaFour (z + w) τ *
      jacobiThetaFour (z - w) τ * jacobiThetaFour 0 τ ^ 2 * I_sq

/-- The addition formula `θ₄(z + w)θ₄(z - w)θ₄²(0) = θ₄²(z)θ₄²(w) - θ₁²(z)θ₁²(w)`, for all `z`,
`w` and `τ` (DLMF 20.7.9). -/
theorem jacobiThetaFour_add_mul_jacobiThetaFour_sub_mul_jacobiThetaFour_zero_sq' (z w τ : ℂ) :
    jacobiThetaFour (z + w) τ * jacobiThetaFour (z - w) τ * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaFour z τ ^ 2 * jacobiThetaFour w τ ^ 2 -
        jacobiThetaOne z τ ^ 2 * jacobiThetaOne w τ ^ 2 := by
  have h := jacobiThetaOne_add_mul_jacobiThetaOne_sub_mul_jacobiThetaFour_zero_sq'
    (z + π * τ / 2) w τ
  rw [show z + π * τ / 2 + w = z + w + π * τ / 2 by ring,
    show z + π * τ / 2 - w = z - w + π * τ / 2 by ring, jacobiThetaOne_add_pi_mul_div_two,
    jacobiThetaOne_add_pi_mul_div_two, jacobiThetaOne_add_pi_mul_div_two,
    jacobiThetaFour_add_pi_mul_div_two] at h
  refine mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero (thetaMultiplier_ne_zero z τ))) ?_
  linear_combination -h - jacobiThetaFour (z + w) τ * jacobiThetaFour (z - w) τ *
      jacobiThetaFour 0 τ ^ 2 * inv_thetaMultiplier_add_mul_inv_thetaMultiplier_sub z w τ +
    (thetaMultiplier (z + w) τ)⁻¹ * (thetaMultiplier (z - w) τ)⁻¹ * jacobiThetaFour (z + w) τ *
      jacobiThetaFour (z - w) τ * jacobiThetaFour 0 τ ^ 2 * I_sq -
    (thetaMultiplier z τ)⁻¹ ^ 2 * (jacobiThetaFour z τ ^ 2 * jacobiThetaFour w τ ^ 2 -
      jacobiThetaOne z τ ^ 2 * jacobiThetaOne w τ ^ 2) * I_sq

/-- The addition formula `θ₃(z + w)θ₃(z - w)θ₄²(0) = θ₄²(z)θ₃²(w) - θ₁²(z)θ₂²(w)`, for all `z`,
`w` and `τ` (DLMF 20.7.8). -/
theorem jacobiThetaThree_add_mul_jacobiThetaThree_sub_mul_jacobiThetaFour_zero_sq (z w τ : ℂ) :
    jacobiThetaThree (z + w) τ * jacobiThetaThree (z - w) τ * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaFour z τ ^ 2 * jacobiThetaThree w τ ^ 2 -
        jacobiThetaOne z τ ^ 2 * jacobiThetaTwo w τ ^ 2 := by
  have h := jacobiThetaFour_add_mul_jacobiThetaFour_sub_mul_jacobiThetaFour_zero_sq
    (z + π / 2) w τ
  rw [show z + π / 2 + w = z + w + π / 2 by ring, show z + π / 2 - w = z - w + π / 2 by ring,
    jacobiThetaFour_add_pi_div_two, jacobiThetaFour_add_pi_div_two,
    jacobiThetaThree_add_pi_div_two, jacobiThetaTwo_add_pi_div_two] at h
  linear_combination h

/-- The addition formula `θ₃(z + w)θ₃(z - w)θ₄²(0) = θ₃²(z)θ₄²(w) - θ₂²(z)θ₁²(w)`, for all `z`,
`w` and `τ` (DLMF 20.7.8). -/
theorem jacobiThetaThree_add_mul_jacobiThetaThree_sub_mul_jacobiThetaFour_zero_sq' (z w τ : ℂ) :
    jacobiThetaThree (z + w) τ * jacobiThetaThree (z - w) τ * jacobiThetaFour 0 τ ^ 2 =
      jacobiThetaThree z τ ^ 2 * jacobiThetaFour w τ ^ 2 -
        jacobiThetaTwo z τ ^ 2 * jacobiThetaOne w τ ^ 2 := by
  have h := jacobiThetaFour_add_mul_jacobiThetaFour_sub_mul_jacobiThetaFour_zero_sq'
    (z + π / 2) w τ
  rw [show z + π / 2 + w = z + w + π / 2 by ring, show z + π / 2 - w = z - w + π / 2 by ring,
    jacobiThetaFour_add_pi_div_two, jacobiThetaFour_add_pi_div_two,
    jacobiThetaFour_add_pi_div_two, jacobiThetaOne_add_pi_div_two] at h
  linear_combination h

/-! ### The mixed formula and duplication -/

/-- The mixed addition formula
`θ₁(z + w)θ₃(z - w)θ₂(0)θ₄(0) = θ₁(z)θ₃(z)θ₂(w)θ₄(w) + θ₂(z)θ₄(z)θ₁(w)θ₃(w)`, for all `z`, `w`
and `τ`. -/
theorem
    jacobiThetaOne_add_mul_jacobiThetaThree_sub_mul_jacobiThetaTwo_zero_mul_jacobiThetaFour_zero
    (z w τ : ℂ) :
    jacobiThetaOne (z + w) τ * jacobiThetaThree (z - w) τ * jacobiThetaTwo 0 τ *
        jacobiThetaFour 0 τ =
      jacobiThetaOne z τ * jacobiThetaThree z τ * jacobiThetaTwo w τ * jacobiThetaFour w τ +
        jacobiThetaTwo z τ * jacobiThetaFour z τ * jacobiThetaOne w τ * jacobiThetaThree w τ := by
  have h := two_mul_jacobiThetaThree_mul_eq_sum_of_eq (a := z + w + π / 2 + π * τ / 2)
    (b := z - w) (c := 0 + π * τ / 2) (d := 0 + π / 2) (a' := z + π / 2 + π * τ / 2) (b' := z)
    (c' := w + π * τ / 2) (d' := w + π / 2) τ (by ring) (by ring) (by ring) (by ring)
  simp only [jacobiThetaOne_add_pi_div_two_add_pi_mul_div_two,
    jacobiThetaTwo_add_pi_div_two_add_pi_mul_div_two,
    jacobiThetaThree_add_pi_div_two_add_pi_mul_div_two,
    jacobiThetaFour_add_pi_div_two_add_pi_mul_div_two] at h
  simp only [jacobiThetaOne_add_pi_mul_div_two, jacobiThetaTwo_add_pi_mul_div_two,
    jacobiThetaThree_add_pi_mul_div_two, jacobiThetaFour_add_pi_mul_div_two,
    jacobiThetaOne_add_pi_div_two, jacobiThetaTwo_add_pi_div_two, jacobiThetaThree_add_pi_div_two,
    jacobiThetaFour_add_pi_div_two] at h
  have hM : (thetaMultiplier (z + w) τ)⁻¹ * (thetaMultiplier 0 τ)⁻¹ =
      (thetaMultiplier z τ)⁻¹ * (thetaMultiplier w τ)⁻¹ := by
    rw [← mul_inv, ← mul_inv, thetaMultiplier_mul_thetaMultiplier,
      thetaMultiplier_mul_thetaMultiplier, add_zero]
  -- `h` is twice the claim multiplied by `i M(z|τ)⁻¹ M(w|τ)⁻¹`, up to `hM` and `i² = -1`
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
    (inv_ne_zero (thetaMultiplier_ne_zero z τ))) (inv_ne_zero (thetaMultiplier_ne_zero w τ))) ?_
  linear_combination h - 2 * I * jacobiThetaOne (z + w) τ * jacobiThetaThree (z - w) τ *
    jacobiThetaTwo 0 τ * jacobiThetaFour 0 τ * hM

/-- The duplication formula `2 θ₁(z)θ₂(z)θ₃(z)θ₄(z) = θ₁(2z)θ₂(0)θ₃(0)θ₄(0)`, for all `z` and
`τ` (DLMF 20.7.10). -/
theorem two_mul_jacobiThetaOne_mul_jacobiThetaTwo_mul_jacobiThetaThree_mul_jacobiThetaFour
    (z τ : ℂ) :
    2 * jacobiThetaOne z τ * jacobiThetaTwo z τ * jacobiThetaThree z τ * jacobiThetaFour z τ =
      jacobiThetaOne (2 * z) τ * jacobiThetaTwo 0 τ * jacobiThetaThree 0 τ *
        jacobiThetaFour 0 τ := by
  have h :=
    jacobiThetaOne_add_mul_jacobiThetaThree_sub_mul_jacobiThetaTwo_zero_mul_jacobiThetaFour_zero
      z z τ
  rw [← two_mul, sub_self] at h
  linear_combination -h

/-! ### The derivative of `θ₂/θ₄` -/

/-- The mixed formula translated by `π/2`:
`θ₂(z + w)θ₄(z - w)θ₂(0)θ₄(0) = θ₂(z)θ₄(z)θ₂(w)θ₄(w) - θ₁(z)θ₃(z)θ₁(w)θ₃(w)`. -/
private theorem jacobiThetaTwo_add_mul_jacobiThetaFour_sub_mul (z w τ : ℂ) :
    jacobiThetaTwo (z + w) τ * jacobiThetaFour (z - w) τ * jacobiThetaTwo 0 τ *
        jacobiThetaFour 0 τ =
      jacobiThetaTwo z τ * jacobiThetaFour z τ * jacobiThetaTwo w τ * jacobiThetaFour w τ -
        jacobiThetaOne z τ * jacobiThetaThree z τ * jacobiThetaOne w τ * jacobiThetaThree w τ := by
  have h :=
    jacobiThetaOne_add_mul_jacobiThetaThree_sub_mul_jacobiThetaTwo_zero_mul_jacobiThetaFour_zero
      (z + π / 2) w τ
  rw [show z + π / 2 + w = z + w + π / 2 by ring, show z + π / 2 - w = z - w + π / 2 by ring]
    at h
  simp only [jacobiThetaOne_add_pi_div_two, jacobiThetaTwo_add_pi_div_two,
    jacobiThetaThree_add_pi_div_two, jacobiThetaFour_add_pi_div_two] at h
  linear_combination h

/-- The Wronskian `θ₂′(z)θ₄(z) - θ₂(z)θ₄′(z) = -θ₃²(0)θ₁(z)θ₃(z)`, for `0 < τ.im`. -/
private theorem deriv_jacobiThetaTwo_mul_jacobiThetaFour_sub {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    deriv (jacobiThetaTwo · τ) z * jacobiThetaFour z τ -
        jacobiThetaTwo z τ * deriv (jacobiThetaFour · τ) z =
      -(jacobiThetaThree 0 τ ^ 2 * jacobiThetaOne z τ * jacobiThetaThree z τ) := by
  have hd₂ := differentiable_jacobiThetaTwo hτ
  have hd₄ := differentiable_jacobiThetaFour hτ
  -- the odd part in `w` of the translated mixed formula, as an identity of functions of `w`
  have hfun : (fun w ↦ jacobiThetaTwo 0 τ * jacobiThetaFour 0 τ *
      (jacobiThetaTwo (z + w) τ * jacobiThetaFour (z - w) τ -
        jacobiThetaTwo (z - w) τ * jacobiThetaFour (z + w) τ)) = fun w ↦
        -(2 * (jacobiThetaOne z τ * jacobiThetaThree z τ) *
          (jacobiThetaOne w τ * jacobiThetaThree w τ)) := by
    funext w
    have h₁ := jacobiThetaTwo_add_mul_jacobiThetaFour_sub_mul z w τ
    have h₂ := jacobiThetaTwo_add_mul_jacobiThetaFour_sub_mul z (-w) τ
    rw [← sub_eq_add_neg, sub_neg_eq_add, jacobiThetaOne_neg, jacobiThetaTwo_neg,
      jacobiThetaThree_neg, jacobiThetaFour_neg] at h₂
    linear_combination h₁ - h₂
  -- its derivative at `w = 0`, computed from either side
  have hL : HasDerivAt (fun w ↦ jacobiThetaTwo 0 τ * jacobiThetaFour 0 τ *
      (jacobiThetaTwo (z + w) τ * jacobiThetaFour (z - w) τ -
        jacobiThetaTwo (z - w) τ * jacobiThetaFour (z + w) τ))
      (jacobiThetaTwo 0 τ * jacobiThetaFour 0 τ * (2 * (deriv (jacobiThetaTwo · τ) z *
        jacobiThetaFour z τ - jacobiThetaTwo z τ * deriv (jacobiThetaFour · τ) z))) 0 := by
    have hp₂ := (hd₂ (z + 0)).hasDerivAt.comp_const_add z 0
    have hm₂ := (hd₂ (z - 0)).hasDerivAt.comp_const_sub z 0
    have hp₄ := (hd₄ (z + 0)).hasDerivAt.comp_const_add z 0
    have hm₄ := (hd₄ (z - 0)).hasDerivAt.comp_const_sub z 0
    convert ((hp₂.mul hm₄).sub (hm₂.mul hp₄)).const_mul
      (jacobiThetaTwo 0 τ * jacobiThetaFour 0 τ) using 1
    simp only [add_zero, sub_zero]
    ring
  have hR : HasDerivAt (fun w ↦ jacobiThetaTwo 0 τ * jacobiThetaFour 0 τ *
      (jacobiThetaTwo (z + w) τ * jacobiThetaFour (z - w) τ -
        jacobiThetaTwo (z - w) τ * jacobiThetaFour (z + w) τ))
      (-(2 * (jacobiThetaOne z τ * jacobiThetaThree z τ) *
        (deriv (jacobiThetaOne · τ) 0 * jacobiThetaThree 0 τ))) 0 := by
    rw [hfun]
    convert (((differentiable_jacobiThetaOne hτ 0).hasDerivAt.mul
      (differentiable_jacobiThetaThree hτ 0).hasDerivAt).const_mul
        (2 * (jacobiThetaOne z τ * jacobiThetaThree z τ))).neg using 1
    rw [jacobiThetaOne_zero]
    ring
  have h := hL.unique hR
  rw [deriv_jacobiThetaOne_zero] at h
  -- `h` is twice the claim multiplied by `θ₂(0)θ₄(0)`, which does not vanish
  refine mul_left_cancel₀ (mul_ne_zero (jacobiThetaTwo_zero_ne_zero hτ)
    (jacobiThetaFour_zero_ne_zero hτ)) ?_
  linear_combination h / 2

/-- The derivative of the theta quotient `θ₂/θ₄`:
`d/dz (θ₂(z|τ)/θ₄(z|τ)) = -θ₃²(0|τ) θ₁(z|τ)θ₃(z|τ)/θ₄²(z|τ)` wherever `θ₄(z|τ) ≠ 0`
(DLMF 20.7.25; Whittaker–Watson §21.6 for `θ₁/θ₄`). -/
theorem hasDerivAt_jacobiThetaTwo_div_jacobiThetaFour {z τ : ℂ}
    (hz : jacobiThetaFour z τ ≠ 0) :
    HasDerivAt (fun u ↦ jacobiThetaTwo u τ / jacobiThetaFour u τ)
      (-(jacobiThetaThree 0 τ ^ 2 * jacobiThetaOne z τ * jacobiThetaThree z τ) /
        jacobiThetaFour z τ ^ 2) z := by
  have hτ : 0 < τ.im := by
    by_contra h
    exact hz (jacobiThetaFour_undef z (not_lt.1 h))
  rw [← deriv_jacobiThetaTwo_mul_jacobiThetaFour_sub hτ z]
  exact (differentiable_jacobiThetaTwo hτ z).hasDerivAt.div
    (differentiable_jacobiThetaFour hτ z).hasDerivAt hz

end TauCeti
