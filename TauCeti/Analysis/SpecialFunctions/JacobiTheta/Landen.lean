/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Watson
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Landen's transformations of the theta functions

The changes of nome `τ ↦ 2τ` and `τ ↦ 4τ` for Jacobi's theta functions. For all complex `z`
and `τ` (DLMF 20.7.11–20.7.12, in product form),

  `θ₁(z|τ) θ₂(z|τ) = θ₄(0|2τ) θ₁(2z|2τ)`,   `θ₃(z|τ) θ₄(z|τ) = θ₄(0|2τ) θ₄(2z|2τ)`,
  `2 θ₁(z|2τ) θ₄(z|2τ) = θ₂(0|τ) θ₁(z|τ)`,   `2 θ₂(z|2τ) θ₃(z|2τ) = θ₂(0|τ) θ₂(z|τ)`.

Dividing by the theta constants, which do not vanish for `0 < τ.im`, gives **Landen's
transformations of order 2** (DLMF 20.7.15–20.7.19), with `A(τ) = 1/θ₄(0|2τ)`:

  `θ₁(2z|2τ) = A θ₁(z|τ) θ₂(z|τ)`,           `θ₂(2z|2τ) = A θ₁(π/4 − z|τ) θ₁(π/4 + z|τ)`,
  `θ₃(2z|2τ) = A θ₃(π/4 − z|τ) θ₃(π/4 + z|τ)`, `θ₄(2z|2τ) = A θ₃(z|τ) θ₄(z|τ)`,

and, composing two of them, **of order 4** (DLMF 20.7.20–20.7.24), with
`B(τ) = 1/(θ₃(0|τ) θ₄(0|τ) θ₃(π/4|τ))`:

  `θ₁(4z|4τ) = B θ₁(z|τ) θ₁(π/4 − z|τ) θ₁(π/4 + z|τ) θ₂(z|τ)`,
  `θ₂(4z|4τ) = B θ₂(π/8 − z|τ) θ₂(π/8 + z|τ) θ₂(3π/8 − z|τ) θ₂(3π/8 + z|τ)`,
  `θ₃(4z|4τ) = B θ₃(π/8 − z|τ) θ₃(π/8 + z|τ) θ₃(3π/8 − z|τ) θ₃(3π/8 + z|τ)`,
  `θ₄(4z|4τ) = B θ₄(z|τ) θ₄(π/4 − z|τ) θ₄(π/4 + z|τ) θ₃(z|τ)`.

For `τ.im ≤ 0` both sides of each of these identities are the junk value `0`. The factors `A` and
`B` are written out. Splitting the series of `θ₃` by the parity of its index gives
`θ₃(π/4|τ) = θ₄(0|4τ)`, so `θ₃(π/4|τ)`, like the other theta constants, does not vanish for
`0 < τ.im`.

The theta constants satisfy the **arithmetic–geometric mean step**

  `(θ₃²(0|τ) + θ₄²(0|τ))/2 = θ₃²(0|2τ)`,   `θ₃(0|τ) θ₄(0|τ) = θ₄²(0|2τ)`.

The geometric-mean half is the product form `θ₃(z|τ) θ₄(z|τ) = θ₄(0|2τ) θ₄(2z|2τ)` at `z = 0`;
the arithmetic-mean half is Watson's identity for `θ₃(z|τ) θ₃(w|τ)` at `z = w = 0` and at
`z = w = π/2`, added together. So the AGM iteration on `(θ₃²(0|τ), θ₄²(0|τ))` is the doubling
`τ ↦ 2τ`; this is the route from the theta constants to the complete elliptic integral
`K = (π/2) θ₃²(0|τ)`.

At `τ + ½`, where the nome `e^{iπτ}` becomes `i e^{iπτ}`, the product forms give the **eta form**
(a corrected form of DLMF 20.7.34): for `0 < τ.im`,

  `θ₁(z|2τ) θ₃(z|2τ)/θ₁(z|τ + ½) = θ₂(z|2τ) θ₄(z|2τ)/θ₂(z|τ + ½) = e^{−iπ/8} η(τ) η(4τ)/η(2τ)`

where the denominators do not vanish, with Mathlib's Dedekind eta function `η`. The constant is
`θ₂(0|τ + ½)/(2 e^{iπ/4})`, and the product formula for `θ₂(0|τ + ½)` together with Euler's identity
`∏_{n ≥ 1} (1 + qⁿ) ∏_{n ≥ 0} (1 - q^{2n+1}) = 1` identifies it with the eta quotient. Its square
is `e^{−iπ/4} θ₂(0|2τ) θ₄(0|2τ)/2`. DLMF prints the principal square root of this square, which is
not the eta quotient on all of the upper half-plane.

All of the identities between `τ` and `2τ` follow from Watson's identities between `τ` and `2τ`
(`TauCeti.jacobiThetaThree_mul_jacobiThetaThree`, `TauCeti.jacobiThetaOne_mul_jacobiThetaOne`,
`TauCeti.jacobiThetaTwo_mul_jacobiThetaTwo`) at half-period-related arguments, for instance
`w = z + π/2`, where `θ₂(π/2|2τ) = 0`.

## Main results

* `TauCeti.jacobiThetaOne_mul_jacobiThetaTwo`, `TauCeti.jacobiThetaThree_mul_jacobiThetaFour`,
  `TauCeti.two_mul_jacobiThetaOne_mul_jacobiThetaFour`,
  `TauCeti.two_mul_jacobiThetaTwo_mul_jacobiThetaThree`: the product forms of DLMF 20.7.11–20.7.12;
  `TauCeti.jacobiThetaOne_pi_div_four_sub_mul_jacobiThetaOne_pi_div_four_add`,
  `TauCeti.jacobiThetaThree_pi_div_four_sub_mul_jacobiThetaThree_pi_div_four_add`: those of
  DLMF 20.7.17–20.7.18.
* `TauCeti.jacobiThetaOne_mul_jacobiThetaTwo_div`, …: the quotient forms of DLMF 20.7.11–20.7.12,
  where the denominator does not vanish.
* `TauCeti.jacobiThetaOne_two_mul_two_mul`, …: Landen's transformations of order 2.
* `TauCeti.jacobiThetaOne_four_mul_four_mul`, …: Landen's transformations of order 4.
* `TauCeti.jacobiThetaThree_eq_jacobiThetaThree_add_jacobiThetaTwo`:
  `θ₃(z|τ) = θ₃(2z|4τ) + θ₂(2z|4τ)`;
  `TauCeti.jacobiThetaFour_eq_jacobiThetaThree_sub_jacobiThetaTwo`:
  `θ₄(z|τ) = θ₃(2z|4τ) − θ₂(2z|4τ)`; `TauCeti.jacobiThetaThree_pi_div_four`:
  `θ₃(π/4|τ) = θ₄(0|4τ)`.
* `TauCeti.jacobiThetaThree_mul_jacobiThetaFour_add_jacobiThetaFour_mul_jacobiThetaThree`:
  `θ₃(z|τ) θ₄(w|τ) + θ₄(z|τ) θ₃(w|τ) = 2 θ₄(z + w|2τ) θ₄(z − w|2τ)`.
* `TauCeti.jacobiThetaThree_zero_sq_add_jacobiThetaFour_zero_sq`,
  `TauCeti.jacobiThetaThree_zero_mul_jacobiThetaFour_zero`: the AGM step.
* `TauCeti.jacobiThetaTwo_zero_add_one_div_two_eq_eta`: `θ₂(0|τ + ½) = 2 e^{iπ/8} η(τ) η(4τ)/η(2τ)`.
* `TauCeti.jacobiThetaOne_mul_jacobiThetaThree_div_eq_eta`,
  `TauCeti.jacobiThetaTwo_mul_jacobiThetaFour_div_eq_eta`: the eta form, and
  `TauCeti.jacobiThetaTwo_zero_mul_jacobiThetaFour_zero_eq_eta`: its square.

The statements of order 2 and 4 and their proofs are adapted from `jacobiThetaOneTau_landen`, …,
`jacobiThetaFourTau_landen_four`, `jacobiTheta_reduction_two_mul`,
`jacobiTheta_reduction_two_tau` and `jacobiThetaThreeTau_eq_four_mul_tau` in
`DLMF/Theta/Identities/AdditionAndLanden.lean` of B. Braams' lean-DLMF
(<https://github.com/bjbraams/lean-DLMF>, Apache-2.0).

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §21.52, pp. 476–477.
* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, §1.8, (1.8.1)–(1.8.15),
  pp. 17–18, and Ch. 1, Ex. 21, p. 23.
* J. V. Armitage, W. F. Eberlein, *Elliptic Functions*, Cambridge University Press, 2006, §4.8,
  (4.56)–(4.57), pp. 99–100.
* NIST *Digital Library of Mathematical Functions*, §20.7(iv) and §20.7(vi),
  <https://dlmf.nist.gov/20.7>.
-/

public section

open Complex
open scoped Real ModularForm

namespace TauCeti

/-! ### Product forms -/

/-- `θ₁(z|τ) θ₂(z|τ) = θ₄(0|2τ) θ₁(2z|2τ)` for all `z`, `τ` (DLMF 20.7.11). -/
theorem jacobiThetaOne_mul_jacobiThetaTwo (z τ : ℂ) :
    jacobiThetaOne z τ * jacobiThetaTwo z τ =
      jacobiThetaFour 0 (2 * τ) * jacobiThetaOne (2 * z) (2 * τ) := by
  have h := jacobiThetaOne_mul_jacobiThetaOne z (z + π / 2) τ
  rw [jacobiThetaOne_add_pi_div_two, show z + (z + π / 2) = 2 * z + π / 2 by ring,
    show z - (z + π / 2) = -(π / 2) by ring, jacobiThetaTwo_neg, jacobiThetaThree_neg,
    jacobiThetaTwo_pi_div_two, jacobiThetaThree_pi_div_two, jacobiThetaTwo_add_pi_div_two] at h
  linear_combination h

/-- `θ₃(z|τ) θ₄(z|τ) = θ₄(0|2τ) θ₄(2z|2τ)` for all `z`, `τ` (DLMF 20.7.11). -/
theorem jacobiThetaThree_mul_jacobiThetaFour (z τ : ℂ) :
    jacobiThetaThree z τ * jacobiThetaFour z τ =
      jacobiThetaFour 0 (2 * τ) * jacobiThetaFour (2 * z) (2 * τ) := by
  have h := jacobiThetaThree_mul_jacobiThetaThree z (z + π / 2) τ
  rw [jacobiThetaThree_add_pi_div_two, show z + (z + π / 2) = 2 * z + π / 2 by ring,
    show z - (z + π / 2) = -(π / 2) by ring, jacobiThetaTwo_neg, jacobiThetaThree_neg,
    jacobiThetaTwo_pi_div_two, jacobiThetaThree_pi_div_two, jacobiThetaThree_add_pi_div_two] at h
  linear_combination h

/-- `2 θ₁(z|2τ) θ₄(z|2τ) = θ₂(0|τ) θ₁(z|τ)` for all `z`, `τ` (DLMF 20.7.12). -/
theorem two_mul_jacobiThetaOne_mul_jacobiThetaFour (z τ : ℂ) :
    2 * (jacobiThetaOne z (2 * τ) * jacobiThetaFour z (2 * τ)) =
      jacobiThetaTwo 0 τ * jacobiThetaOne z τ := by
  have h := jacobiThetaTwo_mul_jacobiThetaTwo (z + π / 2) 0 τ
  rw [add_zero, sub_zero, jacobiThetaTwo_add_pi_div_two, jacobiThetaTwo_add_pi_div_two,
    jacobiThetaThree_add_pi_div_two] at h
  linear_combination h

/-- `2 θ₂(z|2τ) θ₃(z|2τ) = θ₂(0|τ) θ₂(z|τ)` for all `z`, `τ` (DLMF 20.7.12). -/
theorem two_mul_jacobiThetaTwo_mul_jacobiThetaThree (z τ : ℂ) :
    2 * (jacobiThetaTwo z (2 * τ) * jacobiThetaThree z (2 * τ)) =
      jacobiThetaTwo 0 τ * jacobiThetaTwo z τ := by
  have h := jacobiThetaTwo_mul_jacobiThetaTwo z 0 τ
  rw [add_zero, sub_zero] at h
  linear_combination -h

/-- `θ₁(π/4 − z|τ) θ₁(π/4 + z|τ) = θ₄(0|2τ) θ₂(2z|2τ)` for all `z`, `τ` (DLMF 20.7.17, in product
form). -/
theorem jacobiThetaOne_pi_div_four_sub_mul_jacobiThetaOne_pi_div_four_add (z τ : ℂ) :
    jacobiThetaOne (π / 4 - z) τ * jacobiThetaOne (π / 4 + z) τ =
      jacobiThetaFour 0 (2 * τ) * jacobiThetaTwo (2 * z) (2 * τ) := by
  have h := jacobiThetaOne_mul_jacobiThetaOne (π / 4 - z) (π / 4 + z) τ
  rw [show π / 4 - z + (π / 4 + z) = π / 2 by ring, show π / 4 - z - (π / 4 + z) = -(2 * z) by ring,
    jacobiThetaTwo_neg, jacobiThetaThree_neg, jacobiThetaTwo_pi_div_two,
    jacobiThetaThree_pi_div_two] at h
  linear_combination h

/-- `θ₃(π/4 − z|τ) θ₃(π/4 + z|τ) = θ₄(0|2τ) θ₃(2z|2τ)` for all `z`, `τ` (DLMF 20.7.18, in product
form). -/
theorem jacobiThetaThree_pi_div_four_sub_mul_jacobiThetaThree_pi_div_four_add (z τ : ℂ) :
    jacobiThetaThree (π / 4 - z) τ * jacobiThetaThree (π / 4 + z) τ =
      jacobiThetaFour 0 (2 * τ) * jacobiThetaThree (2 * z) (2 * τ) := by
  have h := jacobiThetaThree_mul_jacobiThetaThree (π / 4 - z) (π / 4 + z) τ
  rw [show π / 4 - z + (π / 4 + z) = π / 2 by ring, show π / 4 - z - (π / 4 + z) = -(2 * z) by ring,
    jacobiThetaTwo_neg, jacobiThetaThree_neg, jacobiThetaTwo_pi_div_two,
    jacobiThetaThree_pi_div_two] at h
  linear_combination h

/-! ### Quotient forms -/

/-- `θ₁(z|τ) θ₂(z|τ) / θ₁(2z|2τ) = θ₄(0|2τ)` where the denominator does not vanish
(DLMF 20.7.11). -/
theorem jacobiThetaOne_mul_jacobiThetaTwo_div {z τ : ℂ} (h : jacobiThetaOne (2 * z) (2 * τ) ≠ 0) :
    jacobiThetaOne z τ * jacobiThetaTwo z τ / jacobiThetaOne (2 * z) (2 * τ) =
      jacobiThetaFour 0 (2 * τ) := by
  rw [div_eq_iff h, jacobiThetaOne_mul_jacobiThetaTwo]

/-- `θ₃(z|τ) θ₄(z|τ) / θ₄(2z|2τ) = θ₄(0|2τ)` where the denominator does not vanish
(DLMF 20.7.11). -/
theorem jacobiThetaThree_mul_jacobiThetaFour_div {z τ : ℂ}
    (h : jacobiThetaFour (2 * z) (2 * τ) ≠ 0) :
    jacobiThetaThree z τ * jacobiThetaFour z τ / jacobiThetaFour (2 * z) (2 * τ) =
      jacobiThetaFour 0 (2 * τ) := by
  rw [div_eq_iff h, jacobiThetaThree_mul_jacobiThetaFour]

/-- `θ₁(z|2τ) θ₄(z|2τ) / θ₁(z|τ) = θ₂(0|τ)/2` where the denominator does not vanish
(DLMF 20.7.12). -/
theorem jacobiThetaOne_mul_jacobiThetaFour_div {z τ : ℂ} (h : jacobiThetaOne z τ ≠ 0) :
    jacobiThetaOne z (2 * τ) * jacobiThetaFour z (2 * τ) / jacobiThetaOne z τ =
      jacobiThetaTwo 0 τ / 2 := by
  rw [div_eq_iff h]
  linear_combination two_mul_jacobiThetaOne_mul_jacobiThetaFour z τ / 2

/-- `θ₂(z|2τ) θ₃(z|2τ) / θ₂(z|τ) = θ₂(0|τ)/2` where the denominator does not vanish
(DLMF 20.7.12). -/
theorem jacobiThetaTwo_mul_jacobiThetaThree_div {z τ : ℂ} (h : jacobiThetaTwo z τ ≠ 0) :
    jacobiThetaTwo z (2 * τ) * jacobiThetaThree z (2 * τ) / jacobiThetaTwo z τ =
      jacobiThetaTwo 0 τ / 2 := by
  rw [div_eq_iff h]
  linear_combination two_mul_jacobiThetaTwo_mul_jacobiThetaThree z τ / 2

/-! ### Landen's transformations of order 2 -/

/-- A theta function `f` at `2τ` equals a product `P` at `τ` divided by `θ₄(0|2τ)` as soon as
`θ₄(0|2τ)` times it is `P`: for `0 < τ.im` the theta constant does not vanish, and otherwise
both sides are `0`. -/
private theorem eq_div_jacobiThetaFour_zero_two_mul {f P τ : ℂ} (hf : (2 * τ).im ≤ 0 → f = 0)
    (hP : τ.im ≤ 0 → P = 0) (h : jacobiThetaFour 0 (2 * τ) * f = P) :
    f = P / jacobiThetaFour 0 (2 * τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · rw [hf (by simpa [mul_nonpos_iff_pos_imp_nonpos] using hτ), hP hτ, zero_div]
  · rw [eq_div_iff (jacobiThetaFour_zero_ne_zero (by simpa using hτ)), ← h, mul_comm]

/-- **Landen's transformation** of order 2 for `θ₁`: `θ₁(2z|2τ) = θ₁(z|τ) θ₂(z|τ)/θ₄(0|2τ)` for
all `z`, `τ` (DLMF 20.7.16). -/
theorem jacobiThetaOne_two_mul_two_mul (z τ : ℂ) :
    jacobiThetaOne (2 * z) (2 * τ) =
      jacobiThetaOne z τ * jacobiThetaTwo z τ / jacobiThetaFour 0 (2 * τ) :=
  eq_div_jacobiThetaFour_zero_two_mul (jacobiThetaOne_undef _)
    (fun hτ => by rw [jacobiThetaOne_undef _ hτ, zero_mul])
    (jacobiThetaOne_mul_jacobiThetaTwo z τ).symm

/-- **Landen's transformation** of order 2 for `θ₂`:
`θ₂(2z|2τ) = θ₁(π/4 − z|τ) θ₁(π/4 + z|τ)/θ₄(0|2τ)` for all `z`, `τ` (DLMF 20.7.17). -/
theorem jacobiThetaTwo_two_mul_two_mul (z τ : ℂ) :
    jacobiThetaTwo (2 * z) (2 * τ) =
      jacobiThetaOne (π / 4 - z) τ * jacobiThetaOne (π / 4 + z) τ / jacobiThetaFour 0 (2 * τ) :=
  eq_div_jacobiThetaFour_zero_two_mul (jacobiThetaTwo_undef _)
    (fun hτ => by rw [jacobiThetaOne_undef _ hτ, zero_mul])
    (jacobiThetaOne_pi_div_four_sub_mul_jacobiThetaOne_pi_div_four_add z τ).symm

/-- **Landen's transformation** of order 2 for `θ₃`:
`θ₃(2z|2τ) = θ₃(π/4 − z|τ) θ₃(π/4 + z|τ)/θ₄(0|2τ)` for all `z`, `τ` (DLMF 20.7.18). -/
theorem jacobiThetaThree_two_mul_two_mul (z τ : ℂ) :
    jacobiThetaThree (2 * z) (2 * τ) =
      jacobiThetaThree (π / 4 - z) τ * jacobiThetaThree (π / 4 + z) τ /
        jacobiThetaFour 0 (2 * τ) :=
  eq_div_jacobiThetaFour_zero_two_mul (jacobiThetaThree_undef _)
    (fun hτ => by rw [jacobiThetaThree_undef _ hτ, zero_mul])
    (jacobiThetaThree_pi_div_four_sub_mul_jacobiThetaThree_pi_div_four_add z τ).symm

/-- **Landen's transformation** of order 2 for `θ₄`: `θ₄(2z|2τ) = θ₃(z|τ) θ₄(z|τ)/θ₄(0|2τ)` for
all `z`, `τ` (DLMF 20.7.19). -/
theorem jacobiThetaFour_two_mul_two_mul (z τ : ℂ) :
    jacobiThetaFour (2 * z) (2 * τ) =
      jacobiThetaThree z τ * jacobiThetaFour z τ / jacobiThetaFour 0 (2 * τ) :=
  eq_div_jacobiThetaFour_zero_two_mul (jacobiThetaFour_undef _)
    (fun hτ => by rw [jacobiThetaThree_undef _ hτ, zero_mul])
    (jacobiThetaThree_mul_jacobiThetaFour z τ).symm

/-! ### The AGM step -/

/-- `θ₃(0|τ) θ₄(0|τ) = θ₄²(0|2τ)` for all `τ`: the geometric-mean half of the AGM step. -/
theorem jacobiThetaThree_zero_mul_jacobiThetaFour_zero (τ : ℂ) :
    jacobiThetaThree 0 τ * jacobiThetaFour 0 τ = jacobiThetaFour 0 (2 * τ) ^ 2 := by
  rw [jacobiThetaThree_mul_jacobiThetaFour, mul_zero, sq]

/-- `θ₃²(0|τ) + θ₄²(0|τ) = 2 θ₃²(0|2τ)` for all `τ`: the arithmetic-mean half of the AGM step. -/
theorem jacobiThetaThree_zero_sq_add_jacobiThetaFour_zero_sq (τ : ℂ) :
    jacobiThetaThree 0 τ ^ 2 + jacobiThetaFour 0 τ ^ 2 = 2 * jacobiThetaThree 0 (2 * τ) ^ 2 := by
  linear_combination jacobiThetaThree_zero_sq τ + jacobiThetaFour_zero_sq τ

/-! ### The factor of order 4 -/

/-- `θ₃(z|τ) = θ₃(2z|4τ) + θ₂(2z|4τ)` for all `z`, `τ`: the terms of even and of odd index in the
bilateral series of `θ₃`. -/
theorem jacobiThetaThree_eq_jacobiThetaThree_add_jacobiThetaTwo (z τ : ℂ) :
    jacobiThetaThree z τ = jacobiThetaThree (2 * z) (4 * τ) + jacobiThetaTwo (2 * z) (4 * τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h4τ : (4 * τ).im ≤ 0 := by simpa [mul_nonpos_iff_pos_imp_nonpos] using hτ
    rw [jacobiThetaThree_undef _ hτ, jacobiThetaThree_undef _ h4τ, jacobiThetaTwo_undef _ h4τ,
      add_zero]
  have h4τ : 0 < (4 * τ).im := by simpa using hτ
  set f : ℤ → ℂ := fun n ↦ cexp (π * I * τ * n ^ 2) * cexp (2 * n * I * z)
  have h2 : Function.Injective fun k : ℤ ↦ 2 * k := mul_right_injective₀ two_ne_zero
  have he : HasSum (f ∘ fun k : ℤ ↦ 2 * k) (jacobiThetaThree (2 * z) (4 * τ)) :=
    (hasSum_int_jacobiThetaThree (2 * z) h4τ).congr_fun fun k ↦ by
      simp only [f, Function.comp_apply, ← exp_add]
      congr 1
      push_cast
      ring
  have ho : HasSum (f ∘ (fun k : ℤ ↦ k + 1) ∘ fun k : ℤ ↦ 2 * k)
      (jacobiThetaTwo (2 * z) (4 * τ)) :=
    (hasSum_int_jacobiThetaTwo (2 * z) h4τ).congr_fun fun k ↦ by
      simp only [f, Function.comp_apply, ← exp_add]
      congr 1
      push_cast
      ring
  refine (hasSum_int_jacobiThetaThree z hτ).unique
    ((h2.hasSum_range_iff.2 he).add_isCompl ?_ (((add_left_injective 1).comp h2).hasSum_range_iff.2
      ho))
  convert Int.isCompl_even_odd using 1 <;> ext n
  · simp [even_iff_exists_two_mul]
  · simp [odd_iff_exists_bit1, eq_comm]

/-- `θ₄(z|τ) = θ₃(2z|4τ) − θ₂(2z|4τ)` for all `z`, `τ`: the terms of even and of odd index in the
bilateral series of `θ₄`. -/
theorem jacobiThetaFour_eq_jacobiThetaThree_sub_jacobiThetaTwo (z τ : ℂ) :
    jacobiThetaFour z τ = jacobiThetaThree (2 * z) (4 * τ) - jacobiThetaTwo (2 * z) (4 * τ) := by
  rw [← jacobiThetaThree_add_pi_div_two, jacobiThetaThree_eq_jacobiThetaThree_add_jacobiThetaTwo,
    mul_add, mul_div_cancel₀ _ two_ne_zero, jacobiThetaThree_add_pi, jacobiThetaTwo_add_pi,
    sub_eq_add_neg]

/-- `θ₃(z|τ) θ₄(w|τ) + θ₄(z|τ) θ₃(w|τ) = 2 θ₄(z + w|2τ) θ₄(z − w|2τ)` for all `z`, `w`, `τ`. -/
theorem jacobiThetaThree_mul_jacobiThetaFour_add_jacobiThetaFour_mul_jacobiThetaThree (z w τ : ℂ) :
    jacobiThetaThree z τ * jacobiThetaFour w τ + jacobiThetaFour z τ * jacobiThetaThree w τ =
      2 * (jacobiThetaFour (z + w) (2 * τ) * jacobiThetaFour (z - w) (2 * τ)) := by
  rw [jacobiThetaFour_mul_jacobiThetaFour, show z + w + (z - w) = 2 * z by ring,
    show z + w - (z - w) = 2 * w by ring, show 2 * (2 * τ) = 4 * τ by ring]
  simp only [jacobiThetaThree_eq_jacobiThetaThree_add_jacobiThetaTwo _ τ,
    jacobiThetaFour_eq_jacobiThetaThree_sub_jacobiThetaTwo _ τ]
  ring

/-- `θ₃(π/4|τ) = θ₄(0|4τ)` for all `τ`. -/
theorem jacobiThetaThree_pi_div_four (τ : ℂ) :
    jacobiThetaThree (π / 4) τ = jacobiThetaFour 0 (4 * τ) := by
  rw [jacobiThetaThree_eq_jacobiThetaThree_add_jacobiThetaTwo,
    show 2 * (π / 4 : ℂ) = π / 2 by ring, jacobiThetaThree_pi_div_two, jacobiThetaTwo_pi_div_two,
    add_zero]

/-- `θ₃(π/4|τ) ≠ 0` for `0 < τ.im`. -/
theorem jacobiThetaThree_pi_div_four_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaThree (π / 4) τ ≠ 0 := by
  rw [jacobiThetaThree_pi_div_four]
  exact jacobiThetaFour_zero_ne_zero (by simpa using hτ)

/-! ### Landen's transformations of order 4 -/

/-- A theta function at `4z|4τ` equals a product `P` at `τ` divided by `B(τ)⁻¹`, as soon as
`θ₄(0|4τ) θ₄²(0|2τ)` times it is `P`: by the AGM step and `θ₃(π/4|τ) = θ₄(0|4τ)` this factor is
`B(τ)⁻¹ = θ₃(0|τ) θ₄(0|τ) θ₃(π/4|τ)`, which does not vanish for `0 < τ.im`, and otherwise both
sides are `0`. -/
private theorem eq_div_landenFactor {f P τ : ℂ} (hf : (4 * τ).im ≤ 0 → f = 0)
    (hP : τ.im ≤ 0 → P = 0)
    (h : jacobiThetaFour 0 (4 * τ) * jacobiThetaFour 0 (2 * τ) ^ 2 * f = P) :
    f = P / (jacobiThetaThree 0 τ * jacobiThetaFour 0 τ * jacobiThetaThree (π / 4) τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · rw [hf (by simpa [mul_nonpos_iff_pos_imp_nonpos] using hτ), hP hτ, zero_div]
  · rw [eq_div_iff (mul_ne_zero (mul_ne_zero (jacobiThetaThree_zero_ne_zero hτ)
      (jacobiThetaFour_zero_ne_zero hτ)) (jacobiThetaThree_pi_div_four_ne_zero hτ)), ← h,
      jacobiThetaThree_zero_mul_jacobiThetaFour_zero, jacobiThetaThree_pi_div_four]
    ring

/-- **Landen's transformation** of order 4 for `θ₁`: for all `z`, `τ` (DLMF 20.7.21),
`θ₁(4z|4τ) = θ₁(z|τ) θ₁(π/4 − z|τ) θ₁(π/4 + z|τ) θ₂(z|τ) / (θ₃(0|τ) θ₄(0|τ) θ₃(π/4|τ))`. -/
theorem jacobiThetaOne_four_mul_four_mul (z τ : ℂ) :
    jacobiThetaOne (4 * z) (4 * τ) =
      jacobiThetaOne z τ * jacobiThetaOne (π / 4 - z) τ * jacobiThetaOne (π / 4 + z) τ *
          jacobiThetaTwo z τ /
        (jacobiThetaThree 0 τ * jacobiThetaFour 0 τ * jacobiThetaThree (π / 4) τ) := by
  refine eq_div_landenFactor (jacobiThetaOne_undef _)
    (fun hτ => by rw [jacobiThetaOne_undef _ hτ]; ring) ?_
  have h₄ := jacobiThetaOne_mul_jacobiThetaTwo (2 * z) (2 * τ)
  rw [show 2 * (2 * z) = 4 * z by ring, show 2 * (2 * τ) = 4 * τ by ring] at h₄
  linear_combination (-jacobiThetaFour 0 (2 * τ) ^ 2) * h₄ +
    (-(jacobiThetaFour 0 (2 * τ) * jacobiThetaTwo (2 * z) (2 * τ))) *
      jacobiThetaOne_mul_jacobiThetaTwo z τ -
    (jacobiThetaOne z τ * jacobiThetaTwo z τ) *
      jacobiThetaOne_pi_div_four_sub_mul_jacobiThetaOne_pi_div_four_add z τ

/-- **Landen's transformation** of order 4 for `θ₂`: for all `z`, `τ` (DLMF 20.7.22),
`θ₂(4z|4τ) = θ₂(π/8 − z|τ) θ₂(π/8 + z|τ) θ₂(3π/8 − z|τ) θ₂(3π/8 + z|τ) /`
`(θ₃(0|τ) θ₄(0|τ) θ₃(π/4|τ))`. -/
theorem jacobiThetaTwo_four_mul_four_mul (z τ : ℂ) :
    jacobiThetaTwo (4 * z) (4 * τ) =
      jacobiThetaTwo (π / 8 - z) τ * jacobiThetaTwo (π / 8 + z) τ *
          jacobiThetaTwo (3 * π / 8 - z) τ * jacobiThetaTwo (3 * π / 8 + z) τ /
        (jacobiThetaThree 0 τ * jacobiThetaFour 0 τ * jacobiThetaThree (π / 4) τ) := by
  refine eq_div_landenFactor (jacobiThetaTwo_undef _)
    (fun hτ => by rw [jacobiThetaTwo_undef _ hτ]; ring) ?_
  have h₄ :=
    jacobiThetaOne_pi_div_four_sub_mul_jacobiThetaOne_pi_div_four_add (2 * z) (2 * τ)
  rw [show 2 * (2 * z) = 4 * z by ring, show 2 * (2 * τ) = 4 * τ by ring] at h₄
  have hm := jacobiThetaOne_mul_jacobiThetaTwo (π / 8 - z) τ
  have hp := jacobiThetaOne_mul_jacobiThetaTwo (π / 8 + z) τ
  rw [show 2 * (π / 8 - z) = π / 4 - 2 * z by ring] at hm
  rw [show 2 * (π / 8 + z) = π / 4 + 2 * z by ring] at hp
  rw [show 3 * π / 8 - z = π / 2 - (π / 8 + z) by ring,
    show 3 * π / 8 + z = π / 2 - (π / 8 - z) by ring, jacobiThetaTwo_pi_div_two_sub,
    jacobiThetaTwo_pi_div_two_sub]
  linear_combination (-jacobiThetaFour 0 (2 * τ) ^ 2) * h₄ +
    (-(jacobiThetaFour 0 (2 * τ) * jacobiThetaOne (π / 4 + 2 * z) (2 * τ))) * hm -
    (jacobiThetaOne (π / 8 - z) τ * jacobiThetaTwo (π / 8 - z) τ) * hp

/-- **Landen's transformation** of order 4 for `θ₃`: for all `z`, `τ` (DLMF 20.7.23),
`θ₃(4z|4τ) = θ₃(π/8 − z|τ) θ₃(π/8 + z|τ) θ₃(3π/8 − z|τ) θ₃(3π/8 + z|τ) /`
`(θ₃(0|τ) θ₄(0|τ) θ₃(π/4|τ))`. -/
theorem jacobiThetaThree_four_mul_four_mul (z τ : ℂ) :
    jacobiThetaThree (4 * z) (4 * τ) =
      jacobiThetaThree (π / 8 - z) τ * jacobiThetaThree (π / 8 + z) τ *
          jacobiThetaThree (3 * π / 8 - z) τ * jacobiThetaThree (3 * π / 8 + z) τ /
        (jacobiThetaThree 0 τ * jacobiThetaFour 0 τ * jacobiThetaThree (π / 4) τ) := by
  refine eq_div_landenFactor (jacobiThetaThree_undef _)
    (fun hτ => by rw [jacobiThetaThree_undef _ hτ]; ring) ?_
  have h₄ :=
    jacobiThetaThree_pi_div_four_sub_mul_jacobiThetaThree_pi_div_four_add (2 * z) (2 * τ)
  rw [show 2 * (2 * z) = 4 * z by ring, show 2 * (2 * τ) = 4 * τ by ring] at h₄
  have hm := jacobiThetaThree_mul_jacobiThetaFour (π / 8 - z) τ
  have hp := jacobiThetaThree_mul_jacobiThetaFour (π / 8 + z) τ
  rw [show 2 * (π / 8 - z) = π / 4 - 2 * z by ring,
    ← jacobiThetaThree_pi_div_two_sub (π / 4 - 2 * z),
    show π / 2 - (π / 4 - 2 * z) = π / 4 + 2 * z by ring] at hm
  rw [show 2 * (π / 8 + z) = π / 4 + 2 * z by ring,
    ← jacobiThetaThree_pi_div_two_sub (π / 4 + 2 * z),
    show π / 2 - (π / 4 + 2 * z) = π / 4 - 2 * z by ring] at hp
  rw [show 3 * π / 8 - z = π / 2 - (π / 8 + z) by ring,
    show 3 * π / 8 + z = π / 2 - (π / 8 - z) by ring, jacobiThetaThree_pi_div_two_sub,
    jacobiThetaThree_pi_div_two_sub]
  linear_combination (-jacobiThetaFour 0 (2 * τ) ^ 2) * h₄ +
    (-(jacobiThetaFour 0 (2 * τ) * jacobiThetaThree (π / 4 - 2 * z) (2 * τ))) * hm -
    (jacobiThetaThree (π / 8 - z) τ * jacobiThetaFour (π / 8 - z) τ) * hp

/-- **Landen's transformation** of order 4 for `θ₄`: for all `z`, `τ` (DLMF 20.7.24),
`θ₄(4z|4τ) = θ₄(z|τ) θ₄(π/4 − z|τ) θ₄(π/4 + z|τ) θ₃(z|τ) / (θ₃(0|τ) θ₄(0|τ) θ₃(π/4|τ))`. -/
theorem jacobiThetaFour_four_mul_four_mul (z τ : ℂ) :
    jacobiThetaFour (4 * z) (4 * τ) =
      jacobiThetaFour z τ * jacobiThetaFour (π / 4 - z) τ * jacobiThetaFour (π / 4 + z) τ *
          jacobiThetaThree z τ /
        (jacobiThetaThree 0 τ * jacobiThetaFour 0 τ * jacobiThetaThree (π / 4) τ) := by
  refine eq_div_landenFactor (jacobiThetaFour_undef _)
    (fun hτ => by rw [jacobiThetaFour_undef _ hτ]; ring) ?_
  have h₄ := jacobiThetaThree_mul_jacobiThetaFour (2 * z) (2 * τ)
  rw [show 2 * (2 * z) = 4 * z by ring, show 2 * (2 * τ) = 4 * τ by ring] at h₄
  rw [← jacobiThetaThree_pi_div_two_sub (π / 4 - z), ← jacobiThetaThree_pi_div_two_sub (π / 4 + z),
    show π / 2 - (π / 4 - z) = π / 4 + z by ring, show π / 2 - (π / 4 + z) = π / 4 - z by ring]
  linear_combination (-jacobiThetaFour 0 (2 * τ) ^ 2) * h₄ +
    (-(jacobiThetaFour 0 (2 * τ) * jacobiThetaThree (2 * z) (2 * τ))) *
      jacobiThetaThree_mul_jacobiThetaFour z τ -
    (jacobiThetaThree z τ * jacobiThetaFour z τ) *
      jacobiThetaThree_pi_div_four_sub_mul_jacobiThetaThree_pi_div_four_add z τ

/-! ### The eta form -/

/-- The theta constant `θ₂(0|τ + ½)` as an eta quotient: for `0 < τ.im`,
`θ₂(0|τ + ½) = 2 e^{iπ/8} η(τ) η(4τ)/η(2τ)`, with Mathlib's Dedekind eta function. -/
theorem jacobiThetaTwo_zero_add_one_div_two_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaTwo 0 (τ + 1 / 2) = 2 * cexp (π * I / 8) * (η τ * η (4 * τ) / η (2 * τ)) := by
  set Q := cexp (2 * π * I * τ) with hQdef
  have hQ : ‖Q‖ < 1 := TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 hτ
  have hQ' : ‖-Q‖ < 1 := by rwa [norm_neg]
  have h2τ : 0 < (2 * τ).im := by simpa using hτ
  -- `η(4τ) = e^{iπτ/6} η(2τ) ∏_{n ≥ 1} (1 + Q²ⁿ)`
  have hη₄ := ModularForm.eta_two_mul h2τ
  rw [show 2 * (2 * τ) = 4 * τ by ring, show cexp (2 * π * I * (2 * τ)) = Q ^ 2 by
    rw [hQdef, ← exp_natCast_mul]; congr 1; push_cast; ring] at hη₄
  -- with `P(q) = ∏_{n ≥ 1} (1 + qⁿ)` and `E(q) = ∏_{n ≥ 1} (1 - qⁿ)`:
  -- `P(-Q)² E(-Q) = E(Q) P(Q²)`, by `P(q) E(q) = E(q²)`, the splitting of `P(-Q)` into odd and
  -- even factors, and Euler's identity
  have e₁ := tprod_one_add_pow_mul_tprod_one_sub_pow hQ'
  have e₂ := tprod_one_add_pow_mul_tprod_one_sub_pow hQ
  have e₃ := tprod_one_add_pow_eq_tprod_one_add_pow_odd_mul hQ'
  have e₄ := tprod_one_add_pow_mul_tprod_one_sub_pow_odd hQ
  rw [neg_sq] at e₁ e₃
  rw [tprod_congr fun n : ℕ ↦ show 1 + (-Q) ^ (2 * n + 1) = 1 - Q ^ (2 * n + 1) by
    rw [Odd.neg_pow (odd_two_mul_add_one n), ← sub_eq_add_neg]] at e₃
  have hprod : (∏' n : ℕ, (1 + (-Q) ^ (n + 1))) ^ 2 * ∏' n : ℕ, (1 - (-Q) ^ (n + 1)) =
      (∏' n : ℕ, (1 - Q ^ (n + 1))) * ∏' n : ℕ, (1 + (Q ^ 2) ^ (n + 1)) := by
    linear_combination (∏' n : ℕ, (1 + (-Q) ^ (n + 1))) * e₁ -
      (∏' n : ℕ, (1 + (-Q) ^ (n + 1))) * e₂ +
      ((∏' n : ℕ, (1 + Q ^ (n + 1))) * ∏' n : ℕ, (1 - Q ^ (n + 1))) * e₃ +
      ((∏' n : ℕ, (1 + (Q ^ 2) ^ (n + 1))) * ∏' n : ℕ, (1 - Q ^ (n + 1))) * e₄
  have hS : cexp (2 * π * I * (τ + 1 / 2)) = -Q := by
    rw [hQdef, show 2 * π * I * (τ + 1 / 2) = 2 * π * I * τ + π * I by ring, exp_add,
      exp_pi_mul_I, mul_neg_one]
  have hexp : cexp (π * I * (τ + 1 / 2) / 4) =
      cexp (π * I / 8) * (cexp (2 * π * I * τ / 24) * cexp (π * I * (2 * τ) / 12)) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  have hcancel : η τ * (cexp (π * I * (2 * τ) / 12) * η (2 * τ) *
      ∏' n : ℕ, (1 + (Q ^ 2) ^ (n + 1))) / η (2 * τ) =
      η τ * (cexp (π * I * (2 * τ) / 12) * ∏' n : ℕ, (1 + (Q ^ 2) ^ (n + 1))) := by
    field_simp [_root_.ModularForm.eta_ne_zero h2τ]
  rw [jacobiThetaTwo_zero_eq_mul_tprod (by simpa using hτ), hS, hη₄, hcancel,
    ModularForm.eta_eq_exp_mul_tprod τ, hexp]
  linear_combination (2 * cexp (π * I / 8) * (cexp (2 * π * I * τ / 24) *
    cexp (π * I * (2 * τ) / 12))) * hprod

/-- `θ₂(0|τ + ½) = 2 e^{iπ/4} · e^{−iπ/8} η(τ) η(4τ)/η(2τ)`, the form in which the constant of the
eta form appears. -/
private theorem jacobiThetaTwo_zero_add_one_div_two_eq_mul {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaTwo 0 (τ + 1 / 2) =
      2 * cexp (π * I / 4) * (cexp (-(π * I / 8)) * (η τ * η (4 * τ) / η (2 * τ))) := by
  have he : cexp (π * I / 4) * cexp (-(π * I / 8)) = cexp (π * I / 8) := by
    rw [← exp_add]
    congr 1
    ring
  rw [jacobiThetaTwo_zero_add_one_div_two_eq_eta hτ, ← he]
  ring

/-- **The eta form** of Landen's transformation (a corrected form of DLMF 20.7.34):
`θ₁(z|2τ) θ₃(z|2τ)/θ₁(z|τ + ½) = e^{−iπ/8} η(τ) η(4τ)/η(2τ)` where the denominator does not
vanish, with Mathlib's Dedekind eta function. The square of the right side is
`e^{−iπ/4} θ₂(0|2τ) θ₄(0|2τ)/2` (`TauCeti.jacobiThetaTwo_zero_mul_jacobiThetaFour_zero_eq_eta`);
DLMF prints the principal square root of the latter, which is not the eta quotient on all of the
upper half-plane. -/
theorem jacobiThetaOne_mul_jacobiThetaThree_div_eq_eta {z τ : ℂ}
    (hz : jacobiThetaOne z (τ + 1 / 2) ≠ 0) :
    jacobiThetaOne z (2 * τ) * jacobiThetaThree z (2 * τ) / jacobiThetaOne z (τ + 1 / 2) =
      cexp (-(π * I / 8)) * (η τ * η (4 * τ) / η (2 * τ)) := by
  have hτ : 0 < τ.im := by
    by_contra! h
    exact hz (jacobiThetaOne_undef _ (by simpa using h))
  -- `2 e^{iπ/4} θ₁(z|2τ) θ₃(z|2τ) = θ₂(0|τ + ½) θ₁(z|τ + ½)`
  have h := two_mul_jacobiThetaOne_mul_jacobiThetaFour z (τ + 1 / 2)
  rw [show 2 * (τ + 1 / 2) = 2 * τ + 1 by ring, jacobiThetaOne_add_one, jacobiThetaFour_add_one,
    jacobiThetaTwo_zero_add_one_div_two_eq_mul hτ] at h
  rw [div_eq_iff hz]
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero (exp_ne_zero (π * I / 4))) ?_
  linear_combination h

/-- The companion of `TauCeti.jacobiThetaOne_mul_jacobiThetaThree_div_eq_eta`:
`θ₂(z|2τ) θ₄(z|2τ)/θ₂(z|τ + ½) = e^{−iπ/8} η(τ) η(4τ)/η(2τ)` where the denominator does not
vanish. -/
theorem jacobiThetaTwo_mul_jacobiThetaFour_div_eq_eta {z τ : ℂ}
    (hz : jacobiThetaTwo z (τ + 1 / 2) ≠ 0) :
    jacobiThetaTwo z (2 * τ) * jacobiThetaFour z (2 * τ) / jacobiThetaTwo z (τ + 1 / 2) =
      cexp (-(π * I / 8)) * (η τ * η (4 * τ) / η (2 * τ)) := by
  have hτ : 0 < τ.im := by
    by_contra! h
    exact hz (jacobiThetaTwo_undef _ (by simpa using h))
  -- `2 e^{iπ/4} θ₂(z|2τ) θ₄(z|2τ) = θ₂(0|τ + ½) θ₂(z|τ + ½)`
  have h := two_mul_jacobiThetaTwo_mul_jacobiThetaThree z (τ + 1 / 2)
  rw [show 2 * (τ + 1 / 2) = 2 * τ + 1 by ring, jacobiThetaTwo_add_one, jacobiThetaThree_add_one,
    jacobiThetaTwo_zero_add_one_div_two_eq_mul hτ] at h
  rw [div_eq_iff hz]
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero (exp_ne_zero (π * I / 4))) ?_
  linear_combination h

/-- `θ₂(0|τ) θ₄(0|τ) = 2 (η(τ/2) η(2τ)/η(τ))²` for `0 < τ.im`. At `2τ` this is the square of the
eta form: `(e^{−iπ/8} η(τ) η(4τ)/η(2τ))² = e^{−iπ/4} θ₂(0|2τ) θ₄(0|2τ)/2`. -/
theorem jacobiThetaTwo_zero_mul_jacobiThetaFour_zero_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaTwo 0 τ * jacobiThetaFour 0 τ = 2 * (η (τ / 2) * η (2 * τ) / η τ) ^ 2 := by
  -- `2 θ₂(0|2σ) θ₃(0|2σ) = θ₂(0|σ)²` at `σ = τ/2 + ½`, where `2σ = τ + 1`
  have h := two_mul_jacobiThetaTwo_mul_jacobiThetaThree 0 (τ / 2 + 1 / 2)
  rw [show 2 * (τ / 2 + 1 / 2) = τ + 1 by ring, jacobiThetaTwo_add_one, jacobiThetaThree_add_one,
    jacobiThetaTwo_zero_add_one_div_two_eq_eta (by simpa using hτ),
    show 4 * (τ / 2) = 2 * τ by ring, show 2 * (τ / 2) = τ by ring,
    show cexp (π * I / 4) = cexp (π * I / 8) ^ 2 by
      rw [← exp_natCast_mul]; congr 1; push_cast; ring] at h
  refine mul_left_cancel₀ (pow_ne_zero 2 (exp_ne_zero (π * I / 8))) ?_
  linear_combination h / 2

end TauCeti
