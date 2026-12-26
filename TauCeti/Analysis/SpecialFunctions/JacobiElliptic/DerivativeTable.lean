/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Derivative

/-!
# The derivatives of the twelve Jacobian elliptic functions

With `k = thetaModulus τ`, `k' = thetaComplModulus τ` and `pq = jacobiGlaisherTau p q τ`, the
derivatives of the nine Glaisher functions other than `sn`, `cn`, `dn` are (DLMF Table 22.13.1,
Lawden (2.5.5)–(2.5.13))

  `ns' = -cs ds`,  `nc' = sc dc`,  `nd' = k² sd cd`,
  `sc' = dc nc`,  `sd' = cd nd`,  `cs' = -ns ds`,
  `cd' = -k'² sd nd`,  `dc' = k'² sc nc`,  `ds' = -cs ns`,

each at every `u` where the denominator `θ_q(u|τ)` of `pq` does not vanish. Each is a constant
times the product of the two copolar functions `rq`, `r'q`, where `{p, q, r, r'}` are the four
letters.

Every Wronskian `θ_p' θ_q - θ_p θ_q'` of two Neville theta functions is a constant times the
product of the other two thetas, for every `u`, zeros included. Besides the four of
`TauCeti.deriv_nevilleTheta_s_mul_nevilleTheta_n_sub` and its companions, this file proves

  `θ_s' θ_c - θ_s θ_c' = θ_d θ_n`,  `θ_c' θ_d - θ_c θ_d' = -k'² θ_s θ_n`.

## Main results

* `TauCeti.deriv_nevilleTheta_s_mul_nevilleTheta_c_sub`,
  `TauCeti.deriv_nevilleTheta_c_mul_nevilleTheta_d_sub`: the two remaining Wronskians.
* `TauCeti.hasDerivAt_jacobiGlaisherTau_of_deriv_mul_sub`: the derivative of `pq` when the
  Wronskian of `θ_p` and `θ_q` is a multiple of `θ_a θ_b`.
* `TauCeti.hasDerivAt_jacobiGlaisherTau_n_s`, `TauCeti.hasDerivAt_jacobiGlaisherTau_n_c`,
  `TauCeti.hasDerivAt_jacobiGlaisherTau_n_d`, `TauCeti.hasDerivAt_jacobiGlaisherTau_s_c`,
  `TauCeti.hasDerivAt_jacobiGlaisherTau_s_d`, `TauCeti.hasDerivAt_jacobiGlaisherTau_c_s`,
  `TauCeti.hasDerivAt_jacobiGlaisherTau_c_d`, `TauCeti.hasDerivAt_jacobiGlaisherTau_d_c`,
  `TauCeti.hasDerivAt_jacobiGlaisherTau_d_s`: the nine derivatives.

## References

* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, (2.5.5)–(2.5.13),
  pp. 36–37.
* NIST *Digital Library of Mathematical Functions*, Table 22.13.1.
-/

public section

namespace TauCeti

/-! ### The two remaining Wronskians of Neville's theta functions -/

/-- For all `u` and `τ`, `θ_s'(u|τ) θ_c(u|τ) - θ_s(u|τ) θ_c'(u|τ) = θ_d(u|τ) θ_n(u|τ)`, the primes
being derivatives in `u`. For `τ.im ≤ 0` both sides are `0`. -/
theorem deriv_nevilleTheta_s_mul_nevilleTheta_c_sub (τ u : ℂ) :
    deriv (nevilleTheta .s τ) u * nevilleTheta .c τ u -
        nevilleTheta .s τ u * deriv (nevilleTheta .c τ) u =
      nevilleTheta .d τ u * nevilleTheta .n τ u := by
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
  have r := (nevilleTheta_sq_add_sq τ u).1
  have f₁ := deriv_nevilleTheta_c_mul_nevilleTheta_n_sub τ u
  have f₃ := deriv_nevilleTheta_s_mul_nevilleTheta_n_sub τ u
  rw [← sub_eq_zero]
  -- the difference vanishes after multiplication by `θ_n`, and by `θ_s` at a zero of `θ_n`
  rcases eq_or_ne (nevilleTheta .n τ u) 0 with h | h
  · refine (mul_eq_zero.1 ?_).resolve_left
      (nevilleTheta_ne_zero_of_eq_zero hτ (q := .s) (by decide) h)
    linear_combination (nevilleTheta .c τ u / 2) * q - nevilleTheta .n τ u * f₁ -
      deriv (nevilleTheta .c τ) u * r
  · refine (mul_eq_zero.1 ?_).resolve_left h
    linear_combination nevilleTheta .c τ u * f₃ - nevilleTheta .s τ u * f₁ +
      nevilleTheta .d τ u * r

/-- For all `u` and `τ`, with `k' = thetaComplModulus τ`,
`θ_c'(u|τ) θ_d(u|τ) - θ_c(u|τ) θ_d'(u|τ) = -k'² θ_s(u|τ) θ_n(u|τ)`, the primes being derivatives
in `u`. For `τ.im ≤ 0` both sides are `0`. -/
theorem deriv_nevilleTheta_c_mul_nevilleTheta_d_sub (τ u : ℂ) :
    deriv (nevilleTheta .c τ) u * nevilleTheta .d τ u -
        nevilleTheta .c τ u * deriv (nevilleTheta .d τ) u =
      -(thetaComplModulus τ ^ 2 * nevilleTheta .s τ u * nevilleTheta .n τ u) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have h0 : ∀ p, nevilleTheta p τ = fun _ ↦ 0 := fun p ↦ funext (nevilleTheta_undef p hτ)
    simp [h0]
  have r := nevilleTheta_sq_add_sq τ u
  have f₁ := deriv_nevilleTheta_c_mul_nevilleTheta_n_sub τ u
  have f₂ := deriv_nevilleTheta_s_mul_nevilleTheta_d_sub τ u
  have f₄ := deriv_nevilleTheta_d_mul_nevilleTheta_n_sub τ u
  have f₅ := deriv_nevilleTheta_s_mul_nevilleTheta_c_sub τ u
  rw [← sub_eq_zero]
  -- the difference vanishes after multiplication by `θ_n`, and by `θ_s` at a zero of `θ_n`
  rcases eq_or_ne (nevilleTheta .n τ u) 0 with h | h
  · refine (mul_eq_zero.1 ?_).resolve_left
      (nevilleTheta_ne_zero_of_eq_zero hτ (q := .s) (by decide) h)
    linear_combination nevilleTheta .c τ u * f₂ - nevilleTheta .d τ u * f₅ +
      (thetaComplModulus τ ^ 2 * nevilleTheta .s τ u ^ 2 + nevilleTheta .c τ u ^ 2 -
        nevilleTheta .d τ u ^ 2) * h
  · refine (mul_eq_zero.1 ?_).resolve_left h
    linear_combination nevilleTheta .d τ u * f₁ - nevilleTheta .c τ u * f₄ -
      nevilleTheta .s τ u * r.2.2

/-! ### The derivatives of the nine other Glaisher functions -/

/-- If the Wronskian `θ_p' θ_q - θ_p θ_q'` of two Neville theta functions equals `c θ_a θ_b` at `u`,
and `θ_q(u|τ) ≠ 0`, then `pq' = c aq bq` at `u`. -/
theorem hasDerivAt_jacobiGlaisherTau_of_deriv_mul_sub {p q a b : JacobiLetter} {τ u : ℂ} (c : ℂ)
    (hu : nevilleTheta q τ u ≠ 0)
    (h : deriv (nevilleTheta p τ) u * nevilleTheta q τ u -
        nevilleTheta p τ u * deriv (nevilleTheta q τ) u =
      c * nevilleTheta a τ u * nevilleTheta b τ u) :
    HasDerivAt (jacobiGlaisherTau p q τ)
      (c * jacobiGlaisherTau a q τ u * jacobiGlaisherTau b q τ u) u := by
  refine (hasDerivAt_jacobiGlaisherTau p q hu).congr_deriv ?_
  rw [h, jacobiGlaisherTau_def, jacobiGlaisherTau_def]
  ring

/-- `ns' = -cs ds` where `θ_s(u|τ) ≠ 0` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiGlaisherTau_n_s {τ u : ℂ} (hu : nevilleTheta .s τ u ≠ 0) :
    HasDerivAt (jacobiGlaisherTau .n .s τ)
      (-(jacobiGlaisherTau .c .s τ u * jacobiGlaisherTau .d .s τ u)) u :=
  (hasDerivAt_jacobiGlaisherTau_of_deriv_mul_sub (-1) (a := .c) (b := .d) hu
    (by linear_combination -deriv_nevilleTheta_s_mul_nevilleTheta_n_sub τ u)).congr_deriv
    (by ring)

/-- `nc' = sc dc` where `θ_c(u|τ) ≠ 0` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiGlaisherTau_n_c {τ u : ℂ} (hu : nevilleTheta .c τ u ≠ 0) :
    HasDerivAt (jacobiGlaisherTau .n .c τ)
      (jacobiGlaisherTau .s .c τ u * jacobiGlaisherTau .d .c τ u) u :=
  (hasDerivAt_jacobiGlaisherTau_of_deriv_mul_sub 1 (a := .s) (b := .d) hu
    (by linear_combination -deriv_nevilleTheta_c_mul_nevilleTheta_n_sub τ u)).congr_deriv
    (by ring)

/-- `nd' = k² sd cd` where `θ_d(u|τ) ≠ 0`, with `k = thetaModulus τ` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiGlaisherTau_n_d {τ u : ℂ} (hu : nevilleTheta .d τ u ≠ 0) :
    HasDerivAt (jacobiGlaisherTau .n .d τ)
      (thetaModulus τ ^ 2 * jacobiGlaisherTau .s .d τ u * jacobiGlaisherTau .c .d τ u) u :=
  hasDerivAt_jacobiGlaisherTau_of_deriv_mul_sub _ hu
    (by linear_combination -deriv_nevilleTheta_d_mul_nevilleTheta_n_sub τ u)

/-- `sc' = dc nc` where `θ_c(u|τ) ≠ 0` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiGlaisherTau_s_c {τ u : ℂ} (hu : nevilleTheta .c τ u ≠ 0) :
    HasDerivAt (jacobiGlaisherTau .s .c τ)
      (jacobiGlaisherTau .d .c τ u * jacobiGlaisherTau .n .c τ u) u :=
  (hasDerivAt_jacobiGlaisherTau_of_deriv_mul_sub 1 (a := .d) (b := .n) hu
    (by linear_combination deriv_nevilleTheta_s_mul_nevilleTheta_c_sub τ u)).congr_deriv
    (by ring)

/-- `sd' = cd nd` where `θ_d(u|τ) ≠ 0` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiGlaisherTau_s_d {τ u : ℂ} (hu : nevilleTheta .d τ u ≠ 0) :
    HasDerivAt (jacobiGlaisherTau .s .d τ)
      (jacobiGlaisherTau .c .d τ u * jacobiGlaisherTau .n .d τ u) u :=
  (hasDerivAt_jacobiGlaisherTau_of_deriv_mul_sub 1 (a := .c) (b := .n) hu
    (by linear_combination deriv_nevilleTheta_s_mul_nevilleTheta_d_sub τ u)).congr_deriv
    (by ring)

/-- `cs' = -ns ds` where `θ_s(u|τ) ≠ 0` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiGlaisherTau_c_s {τ u : ℂ} (hu : nevilleTheta .s τ u ≠ 0) :
    HasDerivAt (jacobiGlaisherTau .c .s τ)
      (-(jacobiGlaisherTau .n .s τ u * jacobiGlaisherTau .d .s τ u)) u :=
  (hasDerivAt_jacobiGlaisherTau_of_deriv_mul_sub (-1) (a := .n) (b := .d) hu
    (by linear_combination -deriv_nevilleTheta_s_mul_nevilleTheta_c_sub τ u)).congr_deriv
    (by ring)

/-- `cd' = -k'² sd nd` where `θ_d(u|τ) ≠ 0`, with `k' = thetaComplModulus τ`
(DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiGlaisherTau_c_d {τ u : ℂ} (hu : nevilleTheta .d τ u ≠ 0) :
    HasDerivAt (jacobiGlaisherTau .c .d τ)
      (-(thetaComplModulus τ ^ 2 * jacobiGlaisherTau .s .d τ u * jacobiGlaisherTau .n .d τ u)) u :=
  (hasDerivAt_jacobiGlaisherTau_of_deriv_mul_sub (-thetaComplModulus τ ^ 2) (a := .s) (b := .n) hu
    (by linear_combination deriv_nevilleTheta_c_mul_nevilleTheta_d_sub τ u)).congr_deriv
    (by ring)

/-- `dc' = k'² sc nc` where `θ_c(u|τ) ≠ 0`, with `k' = thetaComplModulus τ`
(DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiGlaisherTau_d_c {τ u : ℂ} (hu : nevilleTheta .c τ u ≠ 0) :
    HasDerivAt (jacobiGlaisherTau .d .c τ)
      (thetaComplModulus τ ^ 2 * jacobiGlaisherTau .s .c τ u * jacobiGlaisherTau .n .c τ u) u :=
  hasDerivAt_jacobiGlaisherTau_of_deriv_mul_sub _ hu
    (by linear_combination -deriv_nevilleTheta_c_mul_nevilleTheta_d_sub τ u)

/-- `ds' = -cs ns` where `θ_s(u|τ) ≠ 0` (DLMF Table 22.13.1). -/
theorem hasDerivAt_jacobiGlaisherTau_d_s {τ u : ℂ} (hu : nevilleTheta .s τ u ≠ 0) :
    HasDerivAt (jacobiGlaisherTau .d .s τ)
      (-(jacobiGlaisherTau .c .s τ u * jacobiGlaisherTau .n .s τ u)) u :=
  (hasDerivAt_jacobiGlaisherTau_of_deriv_mul_sub (-1) (a := .c) (b := .n) hu
    (by linear_combination -deriv_nevilleTheta_s_mul_nevilleTheta_d_sub τ u)).congr_deriv
    (by ring)

end TauCeti
