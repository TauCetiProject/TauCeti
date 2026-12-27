/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Quadratic
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.QuarterPeriods
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Addition
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product

/-!
# Derivatives and differential equations of the Jacobian elliptic functions

With `k = thetaModulus τ` and `k' = thetaComplModulus τ`, at every `u` with `θ_n(u|τ) ≠ 0`
(DLMF Table 22.13.1, Whittaker–Watson §22.11)

  `sn' = cn dn`,  `cn' = -sn dn`,  `dn' = -k² sn cn`,

and hence (DLMF 22.13.1–22.13.3, 22.13.13)

  `(sn')² = (1 - sn²)(1 - k² sn²)`,  `(cn')² = (1 - cn²)(k'² + k² cn²)`,
  `(dn')² = (1 - dn²)(dn² - k'²)`,  `sn'' = -(1 + k²) sn + 2 k² sn³`.

The second-order equation holds at every `u`: at a zero of `θ_n` both sides take Lean's junk
value `0`, since `sn'` is not differentiable there.

The other nine Glaisher functions `pq = θ_p/θ_q` are differentiated where their own denominator
does not vanish (DLMF Table 22.13.1):

* where `θ_s(u|τ) ≠ 0`: `ns' = -cs ds`, `ds' = -cs ns`, `cs' = -ns ds`;
* where `θ_c(u|τ) ≠ 0`: `nc' = sc dc`, `sc' = dc nc`, `dc' = k'² sc nc`;
* where `θ_d(u|τ) ≠ 0`: `nd' = k² sd cd`, `sd' = cd nd`, `cd' = -k'² sd nd`.

The derivatives are quotient-rule consequences of six identities between Neville's theta
functions, one for each pair of letters, that hold at every `u`, zeros included:

  `θ_c' θ_n - θ_c θ_n' = -θ_s θ_d`,  `θ_s' θ_n - θ_s θ_n' = θ_c θ_d`,
  `θ_d' θ_n - θ_d θ_n' = -k² θ_s θ_c`,  `θ_s' θ_d - θ_s θ_d' = θ_c θ_n`,
  `θ_d' θ_c - θ_d θ_c' = k'² θ_s θ_n`,  `θ_s' θ_c - θ_s θ_c' = θ_d θ_n`.

The first is `TauCeti.deriv_jacobiThetaTwo_mul_jacobiThetaFour_sub` at `ζ = u/θ₃²(0|τ)`. Its
translate by the quarter period `K` is the fourth. The second and third follow from these and the
derivatives of the quadratic relations `θ_s² + θ_c² = θ_n²` and `θ_d² + k² θ_s² = θ_n²`: these
determine the second identity after multiplication by `θ_s` and the third after multiplication by
`θ_d`, and `θ_s` and `θ_d` have no common zero. The fifth is the translate of the second by `K`.
The sixth follows from the other identities and `θ_s² + θ_c² = θ_n²` after multiplication by `θ_n`
and, at a zero of `θ_n`, after multiplication by `θ_d`.

## Main results

* `TauCeti.hasDerivAt_jacobiSnTau`, `TauCeti.hasDerivAt_jacobiCnTau`,
  `TauCeti.hasDerivAt_jacobiDnTau`: the derivatives of `sn`, `cn`, `dn`.
* `TauCeti.sq_deriv_jacobiSnTau`, `TauCeti.sq_deriv_jacobiCnTau`, `TauCeti.sq_deriv_jacobiDnTau`:
  the first-order differential equations.
* `TauCeti.deriv_deriv_jacobiSnTau`: the second-order differential equation of `sn`.
* `TauCeti.deriv_nevilleTheta_s_mul_nevilleTheta_n_sub`,
  `TauCeti.deriv_nevilleTheta_c_mul_nevilleTheta_n_sub`,
  `TauCeti.deriv_nevilleTheta_d_mul_nevilleTheta_n_sub`,
  `TauCeti.deriv_nevilleTheta_s_mul_nevilleTheta_d_sub`,
  `TauCeti.deriv_nevilleTheta_s_mul_nevilleTheta_c_sub`,
  `TauCeti.deriv_nevilleTheta_d_mul_nevilleTheta_c_sub`: the six identities between
  Neville's theta functions and their derivatives.
* `TauCeti.hasDerivAt_jacobiGlaisherTau_n_s`, …, `TauCeti.hasDerivAt_jacobiGlaisherTau_c_s`:
  the derivatives of the other nine Glaisher functions, `pq'` being given where `θ_q(u|τ) ≠ 0`.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §22.11.
* D. F. Lawden, *Elliptic Functions and Applications*, (2.5.2)–(2.5.4).
* NIST *Digital Library of Mathematical Functions*, Table 22.13.1, 22.13.1–22.13.3, 22.13.13.
-/

public section

open Complex

namespace TauCeti

/-! ### Identities between Neville's theta functions and their derivatives -/

/-- For all `u` and `τ`, `θ_c'(u|τ) θ_n(u|τ) - θ_c(u|τ) θ_n'(u|τ) = -θ_s(u|τ) θ_d(u|τ)`, the primes
being derivatives in `u`. For `τ.im ≤ 0` both sides are `0`. -/
theorem deriv_nevilleTheta_c_mul_nevilleTheta_n_sub (τ u : ℂ) :
    deriv (nevilleTheta .c τ) u * nevilleTheta .n τ u -
        nevilleTheta .c τ u * deriv (nevilleTheta .n τ) u =
      -(nevilleTheta .s τ u * nevilleTheta .d τ u) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h0 : ∀ p, nevilleTheta p τ = fun _ ↦ 0 := fun p ↦ funext (nevilleTheta_undef p hτ)
    simp [h0]
  have h2 := jacobiThetaTwo_zero_ne_zero hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  have hζ : HasDerivAt (fun v : ℂ ↦ v / jacobiThetaThree 0 τ ^ 2)
      (1 / jacobiThetaThree 0 τ ^ 2) u := (hasDerivAt_id' u).div_const _
  have hc : deriv (nevilleTheta .c τ) u =
      deriv (jacobiThetaTwo · τ) (u / jacobiThetaThree 0 τ ^ 2) *
        (1 / jacobiThetaThree 0 τ ^ 2) / jacobiThetaTwo 0 τ := by
    rw [funext (nevilleTheta_c τ)]
    exact (((differentiable_jacobiThetaTwo hτ _).hasDerivAt.comp u hζ).div_const _).deriv
  have hn : deriv (nevilleTheta .n τ) u =
      deriv (jacobiThetaFour · τ) (u / jacobiThetaThree 0 τ ^ 2) *
        (1 / jacobiThetaThree 0 τ ^ 2) / jacobiThetaFour 0 τ := by
    rw [funext (nevilleTheta_n τ)]
    exact (((differentiable_jacobiThetaFour hτ _).hasDerivAt.comp u hζ).div_const _).deriv
  have key := deriv_jacobiThetaTwo_mul_jacobiThetaFour_sub (u / jacobiThetaThree 0 τ ^ 2) τ
  rw [hc, hn, nevilleTheta_c, nevilleTheta_n, nevilleTheta_s, nevilleTheta_d,
    deriv_jacobiThetaOne_zero]
  field_simp
  linear_combination key

/-- For all `u` and `τ`, `θ_s'(u|τ) θ_d(u|τ) - θ_s(u|τ) θ_d'(u|τ) = θ_c(u|τ) θ_n(u|τ)`, the primes
being derivatives in `u`: the translate of
`TauCeti.deriv_nevilleTheta_c_mul_nevilleTheta_n_sub` by the quarter period `K`. For `τ.im ≤ 0`
both sides are `0`. -/
theorem deriv_nevilleTheta_s_mul_nevilleTheta_d_sub (τ u : ℂ) :
    deriv (nevilleTheta .s τ) u * nevilleTheta .d τ u -
        nevilleTheta .s τ u * deriv (nevilleTheta .d τ) u =
      nevilleTheta .c τ u * nevilleTheta .n τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h0 : ∀ p, nevilleTheta p τ = fun _ ↦ 0 := fun p ↦ funext (nevilleTheta_undef p hτ)
    simp [h0]
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  have hc : deriv (nevilleTheta .c τ) (u + jacobiK τ) =
      -(jacobiThetaFour 0 τ / jacobiThetaThree 0 τ) * deriv (nevilleTheta .s τ) u := by
    rw [← deriv_comp_add_const, funext (nevilleTheta_c_add_jacobiK τ), deriv_const_mul_field]
  have hn : deriv (nevilleTheta .n τ) (u + jacobiK τ) =
      jacobiThetaThree 0 τ / jacobiThetaFour 0 τ * deriv (nevilleTheta .d τ) u := by
    rw [← deriv_comp_add_const, funext (nevilleTheta_n_add_jacobiK τ), deriv_const_mul_field]
  have key := deriv_nevilleTheta_c_mul_nevilleTheta_n_sub τ (u + jacobiK τ)
  rw [hc, hn, nevilleTheta_c_add_jacobiK, nevilleTheta_n_add_jacobiK, nevilleTheta_s_add_jacobiK,
    nevilleTheta_d_add_jacobiK] at key
  field_simp at key
  linear_combination -key

/-- For all `u` and `τ`, `θ_s'(u|τ) θ_n(u|τ) - θ_s(u|τ) θ_n'(u|τ) = θ_c(u|τ) θ_d(u|τ)`, the primes
being derivatives in `u`. For `τ.im ≤ 0` both sides are `0`. -/
theorem deriv_nevilleTheta_s_mul_nevilleTheta_n_sub (τ u : ℂ) :
    deriv (nevilleTheta .s τ) u * nevilleTheta .n τ u -
        nevilleTheta .s τ u * deriv (nevilleTheta .n τ) u =
      nevilleTheta .c τ u * nevilleTheta .d τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h0 : ∀ p, nevilleTheta p τ = fun _ ↦ 0 := fun p ↦ funext (nevilleTheta_undef p hτ)
    simp [h0]
  have hs := (differentiable_nevilleTheta .s τ u).hasDerivAt
  have hc := (differentiable_nevilleTheta .c τ u).hasDerivAt
  have hn := (differentiable_nevilleTheta .n τ u).hasDerivAt
  -- the derivative of `θ_s² + θ_c² = θ_n²`
  have q := ((hs.mul hs).add (hc.mul hc)).unique
    ((hn.mul hn).congr_of_eventuallyEq (.of_forall fun v ↦ by
      simp only [Pi.add_apply, Pi.mul_apply]
      linear_combination (nevilleTheta_sq_add_sq τ v).1))
  have r := nevilleTheta_sq_add_sq τ u
  have f₁ := deriv_nevilleTheta_c_mul_nevilleTheta_n_sub τ u
  have f₂ := deriv_nevilleTheta_s_mul_nevilleTheta_d_sub τ u
  rw [← sub_eq_zero]
  -- the difference vanishes after multiplication by `θ_s`, and by `θ_d` at a zero of `θ_s`
  rcases eq_or_ne (nevilleTheta .s τ u) 0 with h | h
  · refine (mul_eq_zero.1 ?_).resolve_left
      (nevilleTheta_ne_zero_of_eq_zero hτ (q := .d) (by decide) h)
    linear_combination
      (deriv (nevilleTheta .d τ) u * nevilleTheta .n τ u -
        nevilleTheta .d τ u * deriv (nevilleTheta .n τ) u +
        thetaModulus τ ^ 2 * nevilleTheta .s τ u * nevilleTheta .c τ u) * h +
      nevilleTheta .n τ u * f₂ - nevilleTheta .c τ u * r.2.1
  · refine (mul_eq_zero.1 ?_).resolve_left h
    linear_combination (nevilleTheta .n τ u / 2) * q - nevilleTheta .c τ u * f₁ -
      deriv (nevilleTheta .n τ) u * r.1

/-- For all `u` and `τ`, with `k = thetaModulus τ`,
`θ_d'(u|τ) θ_n(u|τ) - θ_d(u|τ) θ_n'(u|τ) = -k² θ_s(u|τ) θ_c(u|τ)`, the primes being derivatives
in `u`. For `τ.im ≤ 0` both sides are `0`. -/
theorem deriv_nevilleTheta_d_mul_nevilleTheta_n_sub (τ u : ℂ) :
    deriv (nevilleTheta .d τ) u * nevilleTheta .n τ u -
        nevilleTheta .d τ u * deriv (nevilleTheta .n τ) u =
      -(thetaModulus τ ^ 2 * nevilleTheta .s τ u * nevilleTheta .c τ u) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h0 : ∀ p, nevilleTheta p τ = fun _ ↦ 0 := fun p ↦ funext (nevilleTheta_undef p hτ)
    simp [h0]
  have hs := (differentiable_nevilleTheta .s τ u).hasDerivAt
  have hd := (differentiable_nevilleTheta .d τ u).hasDerivAt
  have hn := (differentiable_nevilleTheta .n τ u).hasDerivAt
  -- the derivative of `θ_d² + k² θ_s² = θ_n²`
  have q := ((hd.mul hd).add ((hs.mul hs).const_mul (thetaModulus τ ^ 2))).unique
    ((hn.mul hn).congr_of_eventuallyEq (.of_forall fun v ↦ by
      simp only [Pi.add_apply, Pi.mul_apply]
      linear_combination (nevilleTheta_sq_add_sq τ v).2.1))
  have r := (nevilleTheta_sq_add_sq τ u).2.1
  have f₂ := deriv_nevilleTheta_s_mul_nevilleTheta_d_sub τ u
  have f₃ := deriv_nevilleTheta_s_mul_nevilleTheta_n_sub τ u
  rw [← sub_eq_zero]
  -- the difference vanishes after multiplication by `θ_d` and by `θ_s`
  rcases eq_or_ne (nevilleTheta .s τ u) 0 with h | h
  · refine (mul_eq_zero.1 ?_).resolve_left
      (nevilleTheta_ne_zero_of_eq_zero hτ (q := .d) (by decide) h)
    linear_combination (nevilleTheta .n τ u / 2) * q -
      thetaModulus τ ^ 2 * nevilleTheta .s τ u * f₃ - deriv (nevilleTheta .n τ) u * r
  · refine (mul_eq_zero.1 ?_).resolve_left h
    linear_combination nevilleTheta .d τ u * f₃ - nevilleTheta .n τ u * f₂ +
      nevilleTheta .c τ u * r

/-- For all `u` and `τ`, with `k' = thetaComplModulus τ`,
`θ_d'(u|τ) θ_c(u|τ) - θ_d(u|τ) θ_c'(u|τ) = k'² θ_s(u|τ) θ_n(u|τ)`, the primes being derivatives
in `u`: the translate of `TauCeti.deriv_nevilleTheta_s_mul_nevilleTheta_n_sub` by the quarter
period `K`. For `τ.im ≤ 0` both sides are `0`. -/
theorem deriv_nevilleTheta_d_mul_nevilleTheta_c_sub (τ u : ℂ) :
    deriv (nevilleTheta .d τ) u * nevilleTheta .c τ u -
        nevilleTheta .d τ u * deriv (nevilleTheta .c τ) u =
      thetaComplModulus τ ^ 2 * nevilleTheta .s τ u * nevilleTheta .n τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h0 : ∀ p, nevilleTheta p τ = fun _ ↦ 0 := fun p ↦ funext (nevilleTheta_undef p hτ)
    simp [h0]
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  have key := deriv_nevilleTheta_s_mul_nevilleTheta_n_sub τ (u + jacobiK τ)
  rw [← deriv_comp_add_const, ← deriv_comp_add_const, funext (nevilleTheta_s_add_jacobiK τ),
    funext (nevilleTheta_n_add_jacobiK τ), deriv_const_mul_field, deriv_const_mul_field,
    nevilleTheta_c_add_jacobiK, nevilleTheta_n_add_jacobiK, nevilleTheta_s_add_jacobiK,
    nevilleTheta_d_add_jacobiK] at key
  rw [thetaComplModulus_def]
  field_simp at key ⊢
  linear_combination -key

/-- For all `u` and `τ`, `θ_s'(u|τ) θ_c(u|τ) - θ_s(u|τ) θ_c'(u|τ) = θ_d(u|τ) θ_n(u|τ)`, the
primes being derivatives in `u`. For `τ.im ≤ 0` both sides are `0`. -/
theorem deriv_nevilleTheta_s_mul_nevilleTheta_c_sub (τ u : ℂ) :
    deriv (nevilleTheta .s τ) u * nevilleTheta .c τ u -
        nevilleTheta .s τ u * deriv (nevilleTheta .c τ) u =
      nevilleTheta .d τ u * nevilleTheta .n τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h0 : ∀ p, nevilleTheta p τ = fun _ ↦ 0 := fun p ↦ funext (nevilleTheta_undef p hτ)
    simp [h0]
  have r := nevilleTheta_sq_add_sq τ u
  rw [← sub_eq_zero]
  -- the difference vanishes after multiplication by `θ_n`, and by `θ_d` at a zero of `θ_n`
  rcases eq_or_ne (nevilleTheta .n τ u) 0 with h | h
  · refine (mul_eq_zero.1 ?_).resolve_left
      (nevilleTheta_ne_zero_of_eq_zero hτ (q := .d) (by decide) h)
    linear_combination
      nevilleTheta .c τ u * deriv_nevilleTheta_s_mul_nevilleTheta_d_sub τ u +
      nevilleTheta .s τ u * deriv_nevilleTheta_d_mul_nevilleTheta_c_sub τ u +
      (nevilleTheta .c τ u ^ 2 + thetaComplModulus τ ^ 2 * nevilleTheta .s τ u ^ 2 -
        nevilleTheta .d τ u ^ 2) * h
  · refine (mul_eq_zero.1 ?_).resolve_left h
    linear_combination
      nevilleTheta .c τ u * deriv_nevilleTheta_s_mul_nevilleTheta_n_sub τ u -
      nevilleTheta .s τ u * deriv_nevilleTheta_c_mul_nevilleTheta_n_sub τ u +
      nevilleTheta .d τ u * r.1

/-- Exchanging the two letters changes the sign of `θ_p' θ_q - θ_p θ_q'`. -/
private theorem deriv_nevilleTheta_mul_sub_swap (p q : JacobiLetter) (τ u : ℂ) :
    deriv (nevilleTheta q τ) u * nevilleTheta p τ u -
        nevilleTheta q τ u * deriv (nevilleTheta p τ) u =
      -(deriv (nevilleTheta p τ) u * nevilleTheta q τ u -
        nevilleTheta p τ u * deriv (nevilleTheta q τ) u) := by
  ring

/-! ### The derivatives of `sn`, `cn`, `dn` -/

/-- `sn' = cn dn` where `θ_n(u|τ) ≠ 0` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiSnTau {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    HasDerivAt (jacobiSnTau τ) (jacobiCnTau τ u * jacobiDnTau τ u) u := by
  refine (hasDerivAt_jacobiGlaisherTau .s .n hu).congr_deriv ?_
  rw [deriv_nevilleTheta_s_mul_nevilleTheta_n_sub]
  simp only [jacobiGlaisherTau_def]
  field_simp

/-- `cn' = -sn dn` where `θ_n(u|τ) ≠ 0` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiCnTau {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    HasDerivAt (jacobiCnTau τ) (-(jacobiSnTau τ u * jacobiDnTau τ u)) u := by
  refine (hasDerivAt_jacobiGlaisherTau .c .n hu).congr_deriv ?_
  rw [deriv_nevilleTheta_c_mul_nevilleTheta_n_sub]
  simp only [jacobiGlaisherTau_def]
  field_simp

/-- `dn' = -k² sn cn` where `θ_n(u|τ) ≠ 0`, with `k = thetaModulus τ` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiDnTau {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    HasDerivAt (jacobiDnTau τ)
      (-(thetaModulus τ ^ 2 * jacobiSnTau τ u * jacobiCnTau τ u)) u := by
  refine (hasDerivAt_jacobiGlaisherTau .d .n hu).congr_deriv ?_
  rw [deriv_nevilleTheta_d_mul_nevilleTheta_n_sub]
  simp only [jacobiGlaisherTau_def]
  field_simp

/-- `ns' = -cs ds` where `θ_s(u|τ) ≠ 0` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiGlaisherTau_n_s {τ u : ℂ} (hu : nevilleTheta .s τ u ≠ 0) :
    HasDerivAt (jacobiGlaisherTau .n .s τ)
      (-(jacobiGlaisherTau .c .s τ u * jacobiGlaisherTau .d .s τ u)) u := by
  refine (hasDerivAt_jacobiGlaisherTau .n .s hu).congr_deriv ?_
  rw [deriv_nevilleTheta_mul_sub_swap .s .n, deriv_nevilleTheta_s_mul_nevilleTheta_n_sub]
  simp only [jacobiGlaisherTau_def]
  field_simp

/-- `nc' = sc dc` where `θ_c(u|τ) ≠ 0` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiGlaisherTau_n_c {τ u : ℂ} (hu : nevilleTheta .c τ u ≠ 0) :
    HasDerivAt (jacobiGlaisherTau .n .c τ)
      (jacobiGlaisherTau .s .c τ u * jacobiGlaisherTau .d .c τ u) u := by
  refine (hasDerivAt_jacobiGlaisherTau .n .c hu).congr_deriv ?_
  rw [deriv_nevilleTheta_mul_sub_swap .c .n, deriv_nevilleTheta_c_mul_nevilleTheta_n_sub,
    neg_neg]
  simp only [jacobiGlaisherTau_def]
  field_simp

/-- `nd' = k² sd cd` where `θ_d(u|τ) ≠ 0`, with `k = thetaModulus τ` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiGlaisherTau_n_d {τ u : ℂ} (hu : nevilleTheta .d τ u ≠ 0) :
    HasDerivAt (jacobiGlaisherTau .n .d τ)
      (thetaModulus τ ^ 2 * jacobiGlaisherTau .s .d τ u * jacobiGlaisherTau .c .d τ u) u := by
  refine (hasDerivAt_jacobiGlaisherTau .n .d hu).congr_deriv ?_
  rw [deriv_nevilleTheta_mul_sub_swap .d .n, deriv_nevilleTheta_d_mul_nevilleTheta_n_sub,
    neg_neg]
  simp only [jacobiGlaisherTau_def]
  field_simp

/-- `cd' = -k'² sd nd` where `θ_d(u|τ) ≠ 0`, with `k' = thetaComplModulus τ`
(DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiGlaisherTau_c_d {τ u : ℂ} (hu : nevilleTheta .d τ u ≠ 0) :
    HasDerivAt (jacobiGlaisherTau .c .d τ)
      (-(thetaComplModulus τ ^ 2 * jacobiGlaisherTau .s .d τ u *
        jacobiGlaisherTau .n .d τ u)) u := by
  refine (hasDerivAt_jacobiGlaisherTau .c .d hu).congr_deriv ?_
  rw [deriv_nevilleTheta_mul_sub_swap .d .c, deriv_nevilleTheta_d_mul_nevilleTheta_c_sub]
  simp only [jacobiGlaisherTau_def]
  field_simp

/-- `sd' = cd nd` where `θ_d(u|τ) ≠ 0` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiGlaisherTau_s_d {τ u : ℂ} (hu : nevilleTheta .d τ u ≠ 0) :
    HasDerivAt (jacobiGlaisherTau .s .d τ)
      (jacobiGlaisherTau .c .d τ u * jacobiGlaisherTau .n .d τ u) u := by
  refine (hasDerivAt_jacobiGlaisherTau .s .d hu).congr_deriv ?_
  rw [deriv_nevilleTheta_s_mul_nevilleTheta_d_sub]
  simp only [jacobiGlaisherTau_def]
  field_simp

/-- `sc' = dc nc` where `θ_c(u|τ) ≠ 0` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiGlaisherTau_s_c {τ u : ℂ} (hu : nevilleTheta .c τ u ≠ 0) :
    HasDerivAt (jacobiGlaisherTau .s .c τ)
      (jacobiGlaisherTau .d .c τ u * jacobiGlaisherTau .n .c τ u) u := by
  refine (hasDerivAt_jacobiGlaisherTau .s .c hu).congr_deriv ?_
  rw [deriv_nevilleTheta_s_mul_nevilleTheta_c_sub]
  simp only [jacobiGlaisherTau_def]
  field_simp

/-- `dc' = k'² sc nc` where `θ_c(u|τ) ≠ 0`, with `k' = thetaComplModulus τ`
(DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiGlaisherTau_d_c {τ u : ℂ} (hu : nevilleTheta .c τ u ≠ 0) :
    HasDerivAt (jacobiGlaisherTau .d .c τ)
      (thetaComplModulus τ ^ 2 * jacobiGlaisherTau .s .c τ u *
        jacobiGlaisherTau .n .c τ u) u := by
  refine (hasDerivAt_jacobiGlaisherTau .d .c hu).congr_deriv ?_
  rw [deriv_nevilleTheta_d_mul_nevilleTheta_c_sub]
  simp only [jacobiGlaisherTau_def]
  field_simp

/-- `ds' = -cs ns` where `θ_s(u|τ) ≠ 0` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiGlaisherTau_d_s {τ u : ℂ} (hu : nevilleTheta .s τ u ≠ 0) :
    HasDerivAt (jacobiGlaisherTau .d .s τ)
      (-(jacobiGlaisherTau .c .s τ u * jacobiGlaisherTau .n .s τ u)) u := by
  refine (hasDerivAt_jacobiGlaisherTau .d .s hu).congr_deriv ?_
  rw [deriv_nevilleTheta_mul_sub_swap .s .d, deriv_nevilleTheta_s_mul_nevilleTheta_d_sub]
  simp only [jacobiGlaisherTau_def]
  field_simp

/-- `cs' = -ns ds` where `θ_s(u|τ) ≠ 0` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiGlaisherTau_c_s {τ u : ℂ} (hu : nevilleTheta .s τ u ≠ 0) :
    HasDerivAt (jacobiGlaisherTau .c .s τ)
      (-(jacobiGlaisherTau .n .s τ u * jacobiGlaisherTau .d .s τ u)) u := by
  refine (hasDerivAt_jacobiGlaisherTau .c .s hu).congr_deriv ?_
  rw [deriv_nevilleTheta_mul_sub_swap .s .c, deriv_nevilleTheta_s_mul_nevilleTheta_c_sub]
  simp only [jacobiGlaisherTau_def]
  field_simp

/-! ### The differential equations -/

/-- `(sn')² = (1 - sn²)(1 - k² sn²)` where `θ_n(u|τ) ≠ 0`, with `k = thetaModulus τ`
(DLMF 22.13.1). -/
theorem sq_deriv_jacobiSnTau {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    deriv (jacobiSnTau τ) u ^ 2 =
      (1 - jacobiSnTau τ u ^ 2) * (1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2) := by
  rw [(hasDerivAt_jacobiSnTau hu).deriv]
  linear_combination jacobiDnTau τ u ^ 2 * jacobiSnTau_sq_add_jacobiCnTau_sq hu +
    (1 - jacobiSnTau τ u ^ 2) * jacobiDnTau_sq_add_thetaModulus_sq_mul_jacobiSnTau_sq hu

/-- `(cn')² = (1 - cn²)(k'² + k² cn²)` where `θ_n(u|τ) ≠ 0`, with `k = thetaModulus τ` and
`k' = thetaComplModulus τ` (DLMF 22.13.2). -/
theorem sq_deriv_jacobiCnTau {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    deriv (jacobiCnTau τ) u ^ 2 =
      (1 - jacobiCnTau τ u ^ 2) *
        (thetaComplModulus τ ^ 2 + thetaModulus τ ^ 2 * jacobiCnTau τ u ^ 2) := by
  rw [(hasDerivAt_jacobiCnTau hu).deriv]
  linear_combination jacobiDnTau τ u ^ 2 * jacobiSnTau_sq_add_jacobiCnTau_sq hu +
    (1 - jacobiCnTau τ u ^ 2) * jacobiDnTau_sq_sub_thetaModulus_sq_mul_jacobiCnTau_sq hu

/-- `(dn')² = (1 - dn²)(dn² - k'²)` where `θ_n(u|τ) ≠ 0`, with `k' = thetaComplModulus τ`
(DLMF 22.13.3). -/
theorem sq_deriv_jacobiDnTau {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    deriv (jacobiDnTau τ) u ^ 2 =
      (1 - jacobiDnTau τ u ^ 2) * (jacobiDnTau τ u ^ 2 - thetaComplModulus τ ^ 2) := by
  rw [(hasDerivAt_jacobiDnTau hu).deriv]
  linear_combination
    thetaModulus τ ^ 2 * jacobiCnTau τ u ^ 2 *
      jacobiDnTau_sq_add_thetaModulus_sq_mul_jacobiSnTau_sq hu -
    (1 - jacobiDnTau τ u ^ 2) * jacobiDnTau_sq_sub_thetaModulus_sq_mul_jacobiCnTau_sq hu

/-- For `0 < τ.im`, the derivative `sn'`, with Lean's junk value at the poles of `sn`, is not
differentiable at a zero of `θ_n`: nearby `sn' θ_n² = θ_c θ_d`, which does not vanish there. -/
theorem not_differentiableAt_deriv_jacobiSnTau {τ : ℂ} (hτ : 0 < τ.im) {u : ℂ}
    (hu : nevilleTheta .n τ u = 0) : ¬DifferentiableAt ℂ (deriv (jacobiSnTau τ)) u := by
  intro hdiff
  have hcont (p : JacobiLetter) : ContinuousAt (nevilleTheta p τ) u :=
    (differentiable_nevilleTheta p τ).continuous.continuousAt
  have hF : ContinuousAt (fun v ↦ deriv (jacobiSnTau τ) v * nevilleTheta .n τ v ^ 2 -
      nevilleTheta .c τ v * nevilleTheta .d τ v) u :=
    (hdiff.continuousAt.mul ((hcont .n).pow 2)).sub ((hcont .c).mul (hcont .d))
  have hne : deriv (jacobiSnTau τ) u * nevilleTheta .n τ u ^ 2 -
      nevilleTheta .c τ u * nevilleTheta .d τ u ≠ 0 := by
    simpa [hu] using And.intro (nevilleTheta_ne_zero_of_eq_zero hτ (q := .c) (by decide) hu)
      (nevilleTheta_ne_zero_of_eq_zero hτ (q := .d) (by decide) hu)
  -- this function vanishes wherever `θ_n` does not, so `θ_n` vanishes near `u`, hence everywhere
  have hzero : nevilleTheta .n τ =ᶠ[nhds u] 0 := by
    filter_upwards [hF.eventually_ne hne] with v hv
    by_contra hnv
    replace hnv : nevilleTheta .n τ v ≠ 0 := hnv
    refine hv ?_
    rw [(hasDerivAt_jacobiSnTau hnv).deriv]
    simp only [jacobiGlaisherTau_def]
    rw [div_mul_div_comm, ← sq, div_mul_cancel₀ _ (pow_ne_zero 2 hnv), sub_self]
  have h0 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun z _ ↦ (differentiable_nevilleTheta .n τ).analyticAt z) isPreconnected_univ
    (Set.mem_univ u) hzero (Set.mem_univ 0)
  simp [nevilleTheta_n_zero hτ] at h0

/-- `sn'' = -(1 + k²) sn + 2 k² sn³` for all `u` and `τ`, with `k = thetaModulus τ`
(DLMF 22.13.13). At a zero of `θ_n`, and for `τ.im ≤ 0`, both sides are `0`. -/
theorem deriv_deriv_jacobiSnTau (τ u : ℂ) :
    deriv (deriv (jacobiSnTau τ)) u =
      -(1 + thetaModulus τ ^ 2) * jacobiSnTau τ u +
        2 * thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 3 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h0 : jacobiSnTau τ = fun _ ↦ 0 :=
      funext fun v ↦ by simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
    rw [h0]
    simp
  by_cases hu : nevilleTheta .n τ u = 0
  · rw [deriv_zero_of_not_differentiableAt (not_differentiableAt_deriv_jacobiSnTau hτ hu)]
    simp [jacobiGlaisherTau_def, hu]
  -- `sn' = cn dn` on the open set where `θ_n` does not vanish
  have hev : deriv (jacobiSnTau τ) =ᶠ[nhds u] fun v ↦ jacobiCnTau τ v * jacobiDnTau τ v := by
    filter_upwards [(differentiable_nevilleTheta .n τ).continuous.continuousAt.eventually_ne hu]
      with v hv using (hasDerivAt_jacobiSnTau hv).deriv
  rw [(((hasDerivAt_jacobiCnTau hu).mul (hasDerivAt_jacobiDnTau hu)).congr_of_eventuallyEq
    hev).deriv]
  linear_combination
    -jacobiSnTau τ u * jacobiDnTau_sq_add_thetaModulus_sq_mul_jacobiSnTau_sq hu -
    thetaModulus τ ^ 2 * jacobiSnTau τ u * jacobiSnTau_sq_add_jacobiCnTau_sq hu

end TauCeti
