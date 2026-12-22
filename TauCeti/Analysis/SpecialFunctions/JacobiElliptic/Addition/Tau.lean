/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Addition
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product

/-!
# The addition theorems of the Jacobian elliptic functions of a complex variable

For `0 < τ.im`, with `k = thetaModulus τ` and `D = 1 - k² sn²u sn²v`, the Jacobian elliptic
functions `sn`, `cn`, `dn` of `TauCeti.jacobiSnTau` satisfy the addition theorems
(DLMF 22.8.1–22.8.3, Whittaker–Watson §§22.2, 22.21)

  `sn(u + v) = (sn u cn v dn v + sn v cn u dn u)/D`,
  `cn(u + v) = (cn u cn v - sn u dn u sn v dn v)/D`,
  `dn(u + v) = (dn u dn v - k² sn u cn u sn v cn v)/D`,

wherever `θ_n(u|τ)`, `θ_n(v|τ)` and `D` do not vanish, and the product formulas
(Lawden (2.4.16)–(2.4.18))

  `sn(u + v) sn(u - v) = (sn²u - sn²v)/D`,
  `cn(u + v) cn(u - v) = (cn²u - sn²v dn²u)/D`,
  `dn(u + v) dn(u - v) = (dn²u - k² sn²v cn²u)/D`

wherever `θ_n(u|τ)` and `θ_n(v|τ)` do not vanish; where `D = 0` both sides of a product formula
are the junk value `0`.

They are quotients of identities between Neville's theta functions, valid for all `u`, `v` and
`τ`:

  `θ_s(u + v) θ_n(u - v) = θ_s(u) θ_n(u) θ_c(v) θ_d(v) + θ_c(u) θ_d(u) θ_s(v) θ_n(v)`,
  `θ_c(u + v) θ_n(u - v) = θ_c(u) θ_n(u) θ_c(v) θ_n(v) - θ_s(u) θ_d(u) θ_s(v) θ_d(v)`,
  `θ_d(u + v) θ_n(u - v) = θ_d(u) θ_n(u) θ_d(v) θ_n(v) - k² θ_s(u) θ_c(u) θ_s(v) θ_c(v)`,
  `θ_n(u + v) θ_n(u - v) = θ_n²(u) θ_n²(v) - k² θ_s²(u) θ_s²(v)`,

and `θ_p(u + v) θ_p(u - v)` for `p = s, c, d`, which are the addition formulas of Jacobi's theta
functions (`JacobiTheta/Addition.lean`) at `ζ = u/θ₃²(0|τ)` and `η = v/θ₃²(0|τ)`, divided by
theta constants, with Jacobi's identity `θ₁′(0|τ) = θ₂(0|τ) θ₃(0|τ) θ₄(0|τ)`. The last one shows
`θ_n(u + v) θ_n(u - v) = θ_n²(u) θ_n²(v) D`, so `D ≠ 0` keeps `u ± v` off the poles.

## Main results

* `TauCeti.nevilleTheta_s_add_mul_nevilleTheta_n_sub`,
  `TauCeti.nevilleTheta_c_add_mul_nevilleTheta_n_sub`,
  `TauCeti.nevilleTheta_d_add_mul_nevilleTheta_n_sub`,
  `TauCeti.nevilleTheta_n_add_mul_nevilleTheta_n_sub`: the four products `θ_p(u + v) θ_n(u - v)`.
* `TauCeti.nevilleTheta_s_add_mul_nevilleTheta_s_sub`,
  `TauCeti.nevilleTheta_c_add_mul_nevilleTheta_c_sub`,
  `TauCeti.nevilleTheta_d_add_mul_nevilleTheta_d_sub`: the products `θ_p(u + v) θ_p(u - v)` for
  `p = s, c, d`.
* `TauCeti.jacobiSnTau_add`, `TauCeti.jacobiCnTau_add`, `TauCeti.jacobiDnTau_add`: the addition
  theorems.
* `TauCeti.jacobiSnTau_add_mul_jacobiSnTau_sub`, `TauCeti.jacobiCnTau_add_mul_jacobiCnTau_sub`,
  `TauCeti.jacobiDnTau_add_mul_jacobiDnTau_sub`: the product formulas.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §22.2, pp. 494–496, and §22.21, p. 497.
* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, (2.4.1)–(2.4.3),
  pp. 33–34, and (2.4.16)–(2.4.18), p. 35.
* NIST *Digital Library of Mathematical Functions*, 22.8.1–22.8.3.

The route through the mixed theta products follows `jacobiSn_add`, `jacobiCn_add` and
`jacobiDn_add` in `DLMF/JacobiElliptic/Addition/ThetaAndQuotients.lean` of B. Braams,
`lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), which are stated for a modulus `k`.
-/

public section

open Complex

namespace TauCeti

/-! ### Products of Neville's theta functions -/

/-- The four products `θ_p(u + v) θ_n(u - v)`, proved together because they share the reduction
to the mixed theta addition formulas at `ζ = u/θ₃²(0|τ)` and `η = v/θ₃²(0|τ)`; the public
statements are the per-letter theorems below. -/
private theorem nevilleTheta_add_mul_nevilleTheta_n_sub (τ u v : ℂ) :
    nevilleTheta .s τ (u + v) * nevilleTheta .n τ (u - v) =
        nevilleTheta .s τ u * nevilleTheta .n τ u * nevilleTheta .c τ v * nevilleTheta .d τ v +
          nevilleTheta .c τ u * nevilleTheta .d τ u * nevilleTheta .s τ v *
            nevilleTheta .n τ v ∧
      nevilleTheta .c τ (u + v) * nevilleTheta .n τ (u - v) =
        nevilleTheta .c τ u * nevilleTheta .n τ u * nevilleTheta .c τ v * nevilleTheta .n τ v -
          nevilleTheta .s τ u * nevilleTheta .d τ u * nevilleTheta .s τ v *
            nevilleTheta .d τ v ∧
      nevilleTheta .d τ (u + v) * nevilleTheta .n τ (u - v) =
        nevilleTheta .d τ u * nevilleTheta .n τ u * nevilleTheta .d τ v * nevilleTheta .n τ v -
          thetaModulus τ ^ 2 * nevilleTheta .s τ u * nevilleTheta .c τ u * nevilleTheta .s τ v *
            nevilleTheta .c τ v ∧
      nevilleTheta .n τ (u + v) * nevilleTheta .n τ (u - v) =
        nevilleTheta .n τ u ^ 2 * nevilleTheta .n τ v ^ 2 -
          thetaModulus τ ^ 2 * nevilleTheta .s τ u ^ 2 * nevilleTheta .s τ v ^ 2 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h2 := jacobiThetaTwo_zero_ne_zero hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  set ζ := u / jacobiThetaThree 0 τ ^ 2
  set η := v / jacobiThetaThree 0 τ ^ 2
  have hζη : (u + v) / jacobiThetaThree 0 τ ^ 2 = ζ + η := add_div u v _
  have hζη' : (u - v) / jacobiThetaThree 0 τ ^ 2 = ζ - η := sub_div u v _
  simp only [nevilleTheta_s, nevilleTheta_c, nevilleTheta_d, nevilleTheta_n, thetaModulus_def,
    deriv_jacobiThetaOne_zero, hζη, hζη']
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp
  · linear_combination jacobiThetaOne_add_mul_jacobiThetaFour_sub ζ η τ
  · linear_combination jacobiThetaTwo_add_mul_jacobiThetaFour_sub ζ η τ
  · linear_combination jacobiThetaThree_add_mul_jacobiThetaFour_sub ζ η τ
  · linear_combination jacobiThetaFour_add_mul_jacobiThetaFour_sub' ζ η τ

/-- The three products `θ_p(u + v) θ_p(u - v)` for `p = s, c, d`, proved together because they
share the reduction to the theta addition formulas at `ζ = u/θ₃²(0|τ)` and `η = v/θ₃²(0|τ)`;
the public statements are the per-letter theorems below. -/
private theorem nevilleTheta_add_mul_nevilleTheta_sub (τ u v : ℂ) :
    nevilleTheta .s τ (u + v) * nevilleTheta .s τ (u - v) =
        nevilleTheta .s τ u ^ 2 * nevilleTheta .n τ v ^ 2 -
          nevilleTheta .n τ u ^ 2 * nevilleTheta .s τ v ^ 2 ∧
      nevilleTheta .c τ (u + v) * nevilleTheta .c τ (u - v) =
        nevilleTheta .c τ u ^ 2 * nevilleTheta .n τ v ^ 2 -
          nevilleTheta .d τ u ^ 2 * nevilleTheta .s τ v ^ 2 ∧
      nevilleTheta .d τ (u + v) * nevilleTheta .d τ (u - v) =
        nevilleTheta .d τ u ^ 2 * nevilleTheta .n τ v ^ 2 -
          thetaModulus τ ^ 2 * nevilleTheta .c τ u ^ 2 * nevilleTheta .s τ v ^ 2 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h2 := jacobiThetaTwo_zero_ne_zero hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  set ζ := u / jacobiThetaThree 0 τ ^ 2
  set η := v / jacobiThetaThree 0 τ ^ 2
  have hζη : (u + v) / jacobiThetaThree 0 τ ^ 2 = ζ + η := add_div u v _
  have hζη' : (u - v) / jacobiThetaThree 0 τ ^ 2 = ζ - η := sub_div u v _
  simp only [nevilleTheta_s, nevilleTheta_c, nevilleTheta_d, nevilleTheta_n, thetaModulus_def,
    deriv_jacobiThetaOne_zero, hζη, hζη']
  refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · linear_combination jacobiThetaOne_add_mul_jacobiThetaOne_sub' ζ η τ
  · linear_combination jacobiThetaTwo_add_mul_jacobiThetaTwo_sub' ζ η τ
  · linear_combination jacobiThetaThree_add_mul_jacobiThetaThree_sub' ζ η τ

/-- **A mixed product of Neville's theta functions**: for all `u`, `v` and `τ`,
`θ_s(u + v) θ_n(u - v) = θ_s(u) θ_n(u) θ_c(v) θ_d(v) + θ_c(u) θ_d(u) θ_s(v) θ_n(v)`. For
`τ.im ≤ 0` both sides are `0`. -/
theorem nevilleTheta_s_add_mul_nevilleTheta_n_sub (τ u v : ℂ) :
    nevilleTheta .s τ (u + v) * nevilleTheta .n τ (u - v) =
      nevilleTheta .s τ u * nevilleTheta .n τ u * nevilleTheta .c τ v * nevilleTheta .d τ v +
        nevilleTheta .c τ u * nevilleTheta .d τ u * nevilleTheta .s τ v * nevilleTheta .n τ v :=
  (nevilleTheta_add_mul_nevilleTheta_n_sub τ u v).1

/-- **A mixed product of Neville's theta functions**: for all `u`, `v` and `τ`,
`θ_c(u + v) θ_n(u - v) = θ_c(u) θ_n(u) θ_c(v) θ_n(v) - θ_s(u) θ_d(u) θ_s(v) θ_d(v)`. For
`τ.im ≤ 0` both sides are `0`. -/
theorem nevilleTheta_c_add_mul_nevilleTheta_n_sub (τ u v : ℂ) :
    nevilleTheta .c τ (u + v) * nevilleTheta .n τ (u - v) =
      nevilleTheta .c τ u * nevilleTheta .n τ u * nevilleTheta .c τ v * nevilleTheta .n τ v -
        nevilleTheta .s τ u * nevilleTheta .d τ u * nevilleTheta .s τ v * nevilleTheta .d τ v :=
  (nevilleTheta_add_mul_nevilleTheta_n_sub τ u v).2.1

/-- **A mixed product of Neville's theta functions**: for all `u`, `v` and `τ`, with
`k = thetaModulus τ`,
`θ_d(u + v) θ_n(u - v) = θ_d(u) θ_n(u) θ_d(v) θ_n(v) - k² θ_s(u) θ_c(u) θ_s(v) θ_c(v)`. For
`τ.im ≤ 0` both sides are `0`. -/
theorem nevilleTheta_d_add_mul_nevilleTheta_n_sub (τ u v : ℂ) :
    nevilleTheta .d τ (u + v) * nevilleTheta .n τ (u - v) =
      nevilleTheta .d τ u * nevilleTheta .n τ u * nevilleTheta .d τ v * nevilleTheta .n τ v -
        thetaModulus τ ^ 2 * nevilleTheta .s τ u * nevilleTheta .c τ u * nevilleTheta .s τ v *
          nevilleTheta .c τ v :=
  (nevilleTheta_add_mul_nevilleTheta_n_sub τ u v).2.2.1

/-- **The product `θ_n(u + v) θ_n(u - v)` of Neville's theta functions**: for all `u`, `v` and
`τ`, with `k = thetaModulus τ`, `θ_n(u + v) θ_n(u - v) = θ_n²(u) θ_n²(v) - k² θ_s²(u) θ_s²(v)`.
For `τ.im ≤ 0` both sides are `0`. -/
theorem nevilleTheta_n_add_mul_nevilleTheta_n_sub (τ u v : ℂ) :
    nevilleTheta .n τ (u + v) * nevilleTheta .n τ (u - v) =
      nevilleTheta .n τ u ^ 2 * nevilleTheta .n τ v ^ 2 -
        thetaModulus τ ^ 2 * nevilleTheta .s τ u ^ 2 * nevilleTheta .s τ v ^ 2 :=
  (nevilleTheta_add_mul_nevilleTheta_n_sub τ u v).2.2.2

/-- **The product `θ_s(u + v) θ_s(u - v)` of Neville's theta functions**: for all `u`, `v` and
`τ`, `θ_s(u + v) θ_s(u - v) = θ_s²(u) θ_n²(v) - θ_n²(u) θ_s²(v)`. For `τ.im ≤ 0` both sides
are `0`. -/
theorem nevilleTheta_s_add_mul_nevilleTheta_s_sub (τ u v : ℂ) :
    nevilleTheta .s τ (u + v) * nevilleTheta .s τ (u - v) =
      nevilleTheta .s τ u ^ 2 * nevilleTheta .n τ v ^ 2 -
        nevilleTheta .n τ u ^ 2 * nevilleTheta .s τ v ^ 2 :=
  (nevilleTheta_add_mul_nevilleTheta_sub τ u v).1

/-- **The product `θ_c(u + v) θ_c(u - v)` of Neville's theta functions**: for all `u`, `v` and
`τ`, `θ_c(u + v) θ_c(u - v) = θ_c²(u) θ_n²(v) - θ_d²(u) θ_s²(v)`. For `τ.im ≤ 0` both sides
are `0`. -/
theorem nevilleTheta_c_add_mul_nevilleTheta_c_sub (τ u v : ℂ) :
    nevilleTheta .c τ (u + v) * nevilleTheta .c τ (u - v) =
      nevilleTheta .c τ u ^ 2 * nevilleTheta .n τ v ^ 2 -
        nevilleTheta .d τ u ^ 2 * nevilleTheta .s τ v ^ 2 :=
  (nevilleTheta_add_mul_nevilleTheta_sub τ u v).2.1

/-- **The product `θ_d(u + v) θ_d(u - v)` of Neville's theta functions**: for all `u`, `v` and
`τ`, with `k = thetaModulus τ`, `θ_d(u + v) θ_d(u - v) = θ_d²(u) θ_n²(v) - k² θ_c²(u) θ_s²(v)`.
For `τ.im ≤ 0` both sides are `0`. -/
theorem nevilleTheta_d_add_mul_nevilleTheta_d_sub (τ u v : ℂ) :
    nevilleTheta .d τ (u + v) * nevilleTheta .d τ (u - v) =
      nevilleTheta .d τ u ^ 2 * nevilleTheta .n τ v ^ 2 -
        thetaModulus τ ^ 2 * nevilleTheta .c τ u ^ 2 * nevilleTheta .s τ v ^ 2 :=
  (nevilleTheta_add_mul_nevilleTheta_sub τ u v).2.2

/-- Where `θ_n(u)`, `θ_n(v)` and `D = 1 - k² sn²u sn²v` do not vanish, `θ_n(u + v)` and
`θ_n(u - v)` do not vanish either, since their product is `θ_n²(u) θ_n²(v) D`. -/
private theorem nevilleTheta_n_add_mul_sub_ne_zero {τ u v : ℂ} (hu : nevilleTheta .n τ u ≠ 0)
    (hv : nevilleTheta .n τ v ≠ 0)
    (hD : 1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2 * jacobiSnTau τ v ^ 2 ≠ 0) :
    nevilleTheta .n τ (u + v) * nevilleTheta .n τ (u - v) ≠ 0 := by
  rw [nevilleTheta_n_add_mul_nevilleTheta_n_sub]
  convert mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hv)) hD using 1
  simp only [jacobiGlaisherTau_def]
  field_simp

/-! ### The addition theorems -/

/-- **The addition theorem for `sn`** (DLMF 22.8.1): with `k = thetaModulus τ` and
`D = 1 - k² sn²u sn²v`, `sn(u + v) = (sn u cn v dn v + sn v cn u dn u)/D` wherever `θ_n(u|τ)`,
`θ_n(v|τ)` and `D` do not vanish. -/
theorem jacobiSnTau_add {τ u v : ℂ} (hu : nevilleTheta .n τ u ≠ 0)
    (hv : nevilleTheta .n τ v ≠ 0)
    (hD : 1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2 * jacobiSnTau τ v ^ 2 ≠ 0) :
    jacobiSnTau τ (u + v) = (jacobiSnTau τ u * jacobiCnTau τ v * jacobiDnTau τ v +
        jacobiSnTau τ v * jacobiCnTau τ u * jacobiDnTau τ u) /
      (1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2 * jacobiSnTau τ v ^ 2) := by
  have hne := nevilleTheta_n_add_mul_sub_ne_zero hu hv hD
  simp only [jacobiGlaisherTau_def] at hD ⊢
  rw [← mul_div_mul_right _ _ (right_ne_zero_of_mul hne), nevilleTheta_s_add_mul_nevilleTheta_n_sub,
    nevilleTheta_n_add_mul_nevilleTheta_n_sub]
  field_simp

/-- **The addition theorem for `cn`** (DLMF 22.8.2): with `k = thetaModulus τ` and
`D = 1 - k² sn²u sn²v`, `cn(u + v) = (cn u cn v - sn u dn u sn v dn v)/D` wherever `θ_n(u|τ)`,
`θ_n(v|τ)` and `D` do not vanish. -/
theorem jacobiCnTau_add {τ u v : ℂ} (hu : nevilleTheta .n τ u ≠ 0)
    (hv : nevilleTheta .n τ v ≠ 0)
    (hD : 1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2 * jacobiSnTau τ v ^ 2 ≠ 0) :
    jacobiCnTau τ (u + v) = (jacobiCnTau τ u * jacobiCnTau τ v -
        jacobiSnTau τ u * jacobiDnTau τ u * jacobiSnTau τ v * jacobiDnTau τ v) /
      (1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2 * jacobiSnTau τ v ^ 2) := by
  have hne := nevilleTheta_n_add_mul_sub_ne_zero hu hv hD
  simp only [jacobiGlaisherTau_def] at hD ⊢
  rw [← mul_div_mul_right _ _ (right_ne_zero_of_mul hne), nevilleTheta_c_add_mul_nevilleTheta_n_sub,
    nevilleTheta_n_add_mul_nevilleTheta_n_sub]
  field_simp

/-- **The addition theorem for `dn`** (DLMF 22.8.3): with `k = thetaModulus τ` and
`D = 1 - k² sn²u sn²v`, `dn(u + v) = (dn u dn v - k² sn u cn u sn v cn v)/D` wherever
`θ_n(u|τ)`, `θ_n(v|τ)` and `D` do not vanish. -/
theorem jacobiDnTau_add {τ u v : ℂ} (hu : nevilleTheta .n τ u ≠ 0)
    (hv : nevilleTheta .n τ v ≠ 0)
    (hD : 1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2 * jacobiSnTau τ v ^ 2 ≠ 0) :
    jacobiDnTau τ (u + v) = (jacobiDnTau τ u * jacobiDnTau τ v - thetaModulus τ ^ 2 *
        jacobiSnTau τ u * jacobiCnTau τ u * jacobiSnTau τ v * jacobiCnTau τ v) /
      (1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2 * jacobiSnTau τ v ^ 2) := by
  have hne := nevilleTheta_n_add_mul_sub_ne_zero hu hv hD
  simp only [jacobiGlaisherTau_def] at hD ⊢
  rw [← mul_div_mul_right _ _ (right_ne_zero_of_mul hne), nevilleTheta_d_add_mul_nevilleTheta_n_sub,
    nevilleTheta_n_add_mul_nevilleTheta_n_sub]
  field_simp

/-! ### The product formulas -/

/-- **The product formula for `sn`** (Lawden (2.4.16)): with `k = thetaModulus τ`,
`sn(u + v) sn(u - v) = (sn²u - sn²v)/(1 - k² sn²u sn²v)` wherever `θ_n(u|τ)` and `θ_n(v|τ)` do
not vanish; where the denominator vanishes, both sides are `0`. -/
theorem jacobiSnTau_add_mul_jacobiSnTau_sub {τ u v : ℂ} (hu : nevilleTheta .n τ u ≠ 0)
    (hv : nevilleTheta .n τ v ≠ 0) :
    jacobiSnTau τ (u + v) * jacobiSnTau τ (u - v) =
      (jacobiSnTau τ u ^ 2 - jacobiSnTau τ v ^ 2) /
        (1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2 * jacobiSnTau τ v ^ 2) := by
  have hN := mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hv)
  simp only [jacobiGlaisherTau_def]
  rw [div_mul_div_comm, nevilleTheta_s_add_mul_nevilleTheta_s_sub,
    nevilleTheta_n_add_mul_nevilleTheta_n_sub]
  conv_rhs => rw [← mul_div_mul_right _ _ hN]
  congr 1 <;> field_simp

/-- **The product formula for `cn`** (Lawden (2.4.17)): with `k = thetaModulus τ`,
`cn(u + v) cn(u - v) = (cn²u - sn²v dn²u)/(1 - k² sn²u sn²v)` wherever `θ_n(u|τ)` and
`θ_n(v|τ)` do not vanish; where the denominator vanishes, both sides are `0`. -/
theorem jacobiCnTau_add_mul_jacobiCnTau_sub {τ u v : ℂ} (hu : nevilleTheta .n τ u ≠ 0)
    (hv : nevilleTheta .n τ v ≠ 0) :
    jacobiCnTau τ (u + v) * jacobiCnTau τ (u - v) =
      (jacobiCnTau τ u ^ 2 - jacobiSnTau τ v ^ 2 * jacobiDnTau τ u ^ 2) /
        (1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2 * jacobiSnTau τ v ^ 2) := by
  have hN := mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hv)
  simp only [jacobiGlaisherTau_def]
  rw [div_mul_div_comm, nevilleTheta_c_add_mul_nevilleTheta_c_sub,
    nevilleTheta_n_add_mul_nevilleTheta_n_sub]
  conv_rhs => rw [← mul_div_mul_right _ _ hN]
  congr 1 <;> field_simp

/-- **The product formula for `dn`** (Lawden (2.4.18)): with `k = thetaModulus τ`,
`dn(u + v) dn(u - v) = (dn²u - k² sn²v cn²u)/(1 - k² sn²u sn²v)` wherever `θ_n(u|τ)` and
`θ_n(v|τ)` do not vanish; where the denominator vanishes, both sides are `0`. -/
theorem jacobiDnTau_add_mul_jacobiDnTau_sub {τ u v : ℂ} (hu : nevilleTheta .n τ u ≠ 0)
    (hv : nevilleTheta .n τ v ≠ 0) :
    jacobiDnTau τ (u + v) * jacobiDnTau τ (u - v) =
      (jacobiDnTau τ u ^ 2 - thetaModulus τ ^ 2 * jacobiSnTau τ v ^ 2 * jacobiCnTau τ u ^ 2) /
        (1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2 * jacobiSnTau τ v ^ 2) := by
  have hN := mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hv)
  simp only [jacobiGlaisherTau_def]
  rw [div_mul_div_comm, nevilleTheta_d_add_mul_nevilleTheta_d_sub,
    nevilleTheta_n_add_mul_nevilleTheta_n_sub]
  conv_rhs => rw [← mul_div_mul_right _ _ hN]
  congr 1 <;> field_simp

end TauCeti
