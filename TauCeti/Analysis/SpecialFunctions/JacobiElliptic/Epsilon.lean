/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.LogDeriv
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Derivative
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.ImaginaryTransformation
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Periods
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Addition
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product

/-!
# Jacobi's zeta and epsilon functions

For `0 < τ.im`, with `K = K(τ) = (π/2) θ₃²(0|τ)` and Neville's `θ_n(u|τ) = θ₄(ζ|τ)/θ₄(0|τ)`,
`ζ = u/θ₃²(0|τ)`, **Jacobi's zeta function** is the logarithmic derivative
`Z(u|τ) = θ_n′(u|τ)/θ_n(u|τ)`, **Jacobi's epsilon function** is
`ℰ(u|τ) = Z(u|τ) + (1 - Z′(0|τ)) u`, and the **complete integral of the second kind** is
`E(τ) = ℰ(K|τ)` (DLMF 22.16.17, 22.16.28, 22.16.30, 22.16.32).

Differentiating the addition formula `θ₄(z + w)θ₄(z - w)θ₄²(0) = θ₄²(z)θ₄²(w) - θ₁²(z)θ₁²(w)` twice
in `w` at `w = 0` gives `(log θ₄)′′(z)` as a constant minus a multiple of `θ₁²(z)/θ₄²(z)`; in the
variable `u` this says `Z′(u) = Z′(0) - k² sn²(u)` with `k = θ₂²(0)/θ₃²(0)`, so that
`ℰ′ = 1 - k² sn² = dn²`. Since `θ₄′(π/2) = θ₃′(0) = 0`, `Z(K) = 0` and `E = K(1 - Z′(0))`. The
quasi-periodicity of `θ_n` gives the quasi-periods of `Z` and `ℰ` for the periods `2K` and
`2iK′ = 2τK`.

The logarithmic derivative of `θ_n(iu|τ) = exp(iu²/(πτθ₃⁴(0|τ))) θ_c(u|-1/τ)` is Jacobi's
imaginary transformation of `Z`. Its derivative at `u = 0` gives
`Z′(0|τ) + Z′(0|-1/τ) = 1 - π/(2KK′)`, where `K′ = K(-1/τ)`; with `E = K(1 - Z′(0))` this is
Legendre's relation, and it turns the transformation of `Z` into that of `ℰ`.

At the zeros of `θ_n`, `Z` and `ℰ` take Lean's junk values (`Z = 0` there); for `τ.im ≤ 0`,
`Z = 0`, `ℰ(u) = u` and `E = 0`.

## Main definitions

* `TauCeti.jacobiZetaTau τ u`: Jacobi's zeta function `Z(u|τ)`.
* `TauCeti.jacobiEpsilonTau τ u`: Jacobi's epsilon function `ℰ(u|τ)`.
* `TauCeti.jacobiETau τ`: the complete integral of the second kind `E(τ) = ℰ(K|τ)`.

## Main results

* `TauCeti.jacobiZetaTau_eq`: `Z(u|τ) = θ₄′(ζ)/(θ₃²(0)θ₄(ζ))`, `ζ = u/θ₃²(0|τ)`.
* `TauCeti.deriv_jacobiZetaTau_zero`: `Z′(0) = θ₄′′(0)/(θ₃⁴(0)θ₄(0))`;
  `TauCeti.hasDerivAt_jacobiZetaTau`: `Z′(u) = Z′(0) - k² sn²(u)` where `θ_n(u|τ) ≠ 0`.
* `TauCeti.jacobiZetaTau_zero`, `TauCeti.jacobiEpsilonTau_zero`, `TauCeti.jacobiZetaTau_jacobiK`:
  `Z(0) = ℰ(0) = 0` and `Z(K) = 0`; `TauCeti.jacobiETau_eq_jacobiK_mul`: `E = K(1 - Z′(0))`.
* `TauCeti.jacobiZetaTau_neg`, `TauCeti.jacobiEpsilonTau_neg`: `Z` and `ℰ` are odd.
* `TauCeti.hasDerivAt_jacobiEpsilonTau`: `ℰ′ = dn²` where `θ_n(u|τ) ≠ 0`, and
  `E = K(1 - Z′(0))`.
* `TauCeti.jacobiZetaTau_add_two_mul_jacobiK`: the quasi-periods
  `Z(u + 2K) = Z(u)`, `Z(u + 2τK) = Z(u) - iπ/K`, `ℰ(u + 2K) = ℰ(u) + 2E` and
  `ℰ(u + 2τK) = ℰ(u) + 2τE - iπ/K` where `θ_n(u|τ) ≠ 0`, assembled from
  `TauCeti.jacobiZetaTau_periodic`, `TauCeti.jacobiZetaTau_add_two_mul_mul_jacobiK`,
  `TauCeti.jacobiEpsilonTau_add_two_mul_jacobiK` and
  `TauCeti.jacobiEpsilonTau_add_two_mul_mul_jacobiK` (the first and third for every `u`).
* `TauCeti.jacobiZetaTau_add_lattice`, `TauCeti.jacobiEpsilonTau_add_lattice`: the translations
  of `Z` and `ℰ` by every period `2mK + 2nτK`, where `θ_n(u|τ) ≠ 0`.
* `TauCeti.logDeriv_nevilleTheta_c`: `θ_c′/θ_c = Z - dn sc` where `θ_c` and `θ_n` do not vanish.
* `TauCeti.jacobiZetaTau_I_mul`, `TauCeti.jacobiEpsilonTau_I_mul`: Jacobi's imaginary
  transformation of `Z` and of `ℰ`, where `θ_c(u|-1/τ)` and `θ_n(u|-1/τ)` do not vanish.
* `TauCeti.jacobiETau_legendre`: Legendre's relation `E K′ + E′ K - K K′ = π/2`, with
  `K′ = K(-1/τ)` and `E′ = E(-1/τ)`, for `0 < τ.im`.

## References

* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, (3.5.1)–(3.5.8),
  pp. 63–64, (3.6.12) and (3.6.14), p. 66, and (3.8.29), p. 76.
* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §22.73, p. 517.
* J. V. Armitage, W. F. Eberlein, *Elliptic Functions*, Cambridge University Press, 2006, §5.6,
  pp. 129–131.
* NIST *Digital Library of Mathematical Functions*, 22.16.17, 22.16.29, 22.16.30, 22.16.34.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-! ### Definitions -/

/-- **Jacobi's zeta function** `Z(u|τ) = θ_n′(u|τ)/θ_n(u|τ)`, the logarithmic derivative of
Neville's `θ_n` (DLMF 22.16.30, 22.16.32). It takes the junk value `0` at the zeros of `θ_n`
and for `τ.im ≤ 0`. -/
noncomputable def jacobiZetaTau (τ u : ℂ) : ℂ := logDeriv (nevilleTheta .n τ) u

/-- **Jacobi's epsilon function** `ℰ(u|τ) = Z(u|τ) + (1 - Z′(0|τ)) u`; where `θ_n` does not
vanish its derivative is `dn²(u|τ)` (DLMF 22.16.17, 22.16.30). -/
noncomputable def jacobiEpsilonTau (τ u : ℂ) : ℂ :=
  jacobiZetaTau τ u + (1 - deriv (jacobiZetaTau τ) 0) * u

/-- The **complete integral of the second kind** `E(τ) = ℰ(K(τ)|τ)` (DLMF 22.16.28 at
`x = 0`). -/
noncomputable def jacobiETau (τ : ℂ) : ℂ := jacobiEpsilonTau τ (jacobiK τ)

/-- The defining formula of Jacobi's zeta function. -/
theorem jacobiZetaTau_def (τ u : ℂ) : jacobiZetaTau τ u = logDeriv (nevilleTheta .n τ) u :=
  (rfl)

/-- The defining formula of Jacobi's epsilon function. -/
theorem jacobiEpsilonTau_def (τ u : ℂ) :
    jacobiEpsilonTau τ u = jacobiZetaTau τ u + (1 - deriv (jacobiZetaTau τ) 0) * u :=
  (rfl)

/-- The defining formula of the complete integral of the second kind. -/
theorem jacobiETau_def (τ : ℂ) : jacobiETau τ = jacobiEpsilonTau τ (jacobiK τ) :=
  (rfl)

/-- Jacobi's zeta function vanishes for `τ.im ≤ 0`. -/
theorem jacobiZetaTau_undef {τ : ℂ} (hτ : τ.im ≤ 0) (u : ℂ) : jacobiZetaTau τ u = 0 := by
  rw [jacobiZetaTau_def, logDeriv_apply, nevilleTheta_undef .n hτ, div_zero]

/-- Jacobi's epsilon function is the identity for `τ.im ≤ 0`. -/
theorem jacobiEpsilonTau_undef {τ : ℂ} (hτ : τ.im ≤ 0) (u : ℂ) : jacobiEpsilonTau τ u = u := by
  simp [jacobiEpsilonTau_def, funext (jacobiZetaTau_undef hτ)]

/-- The complete integral of the second kind vanishes for `τ.im ≤ 0`. -/
theorem jacobiETau_undef {τ : ℂ} (hτ : τ.im ≤ 0) : jacobiETau τ = 0 := by
  simp [jacobiETau_def, jacobiEpsilonTau_undef hτ, jacobiK_def, jacobiThetaThree_undef _ hτ]

/-! ### `Z` in terms of `θ₄` -/

/-- `Z(u|τ) = θ₄′(ζ|τ)/(θ₃²(0|τ) θ₄(ζ|τ))` with `ζ = u/θ₃²(0|τ)`, the prime being the
derivative in `ζ`, for all `τ` and `u` (both sides are `0` at the zeros of `θ₄(ζ|τ)` and for
`τ.im ≤ 0`). -/
theorem jacobiZetaTau_eq (τ u : ℂ) :
    jacobiZetaTau τ u = deriv (jacobiThetaFour · τ) (u / jacobiThetaThree 0 τ ^ 2) /
      (jacobiThetaThree 0 τ ^ 2 * jacobiThetaFour (u / jacobiThetaThree 0 τ ^ 2) τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiZetaTau_undef hτ, jacobiThetaThree_undef _ hτ]
  set c := jacobiThetaThree 0 τ ^ 2
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  have hd : HasDerivAt (nevilleTheta .n τ)
      (deriv (jacobiThetaFour · τ) (u / c) * (1 / c) / jacobiThetaFour 0 τ) u := by
    rw [funext (nevilleTheta_n τ)]
    exact ((differentiable_jacobiThetaFour hτ _).hasDerivAt.comp u
      ((hasDerivAt_id u).div_const c)).div_const _
  rw [jacobiZetaTau_def, logDeriv_apply, hd.deriv, nevilleTheta_n,
    div_div_div_cancel_right₀ h4, mul_one_div, div_div, mul_comm c]

/-! ### The derivative of `Z` and of `ℰ` -/

/-- The derivative of Jacobi's zeta function in terms of theta constants: where
`θ_n(u|τ) ≠ 0`, `Z′(u) = θ₄′′(0)/(θ₃⁴(0)θ₄(0)) - k² sn²(u)`, with `k = thetaModulus τ`. -/
private lemma hasDerivAt_jacobiZetaTau_aux {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    HasDerivAt (jacobiZetaTau τ)
      (deriv (deriv (jacobiThetaFour · τ)) 0 /
          (jacobiThetaThree 0 τ ^ 4 * jacobiThetaFour 0 τ) -
        thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2) u := by
  have hτ : 0 < τ.im := not_le.1 fun h ↦ hu (nevilleTheta_undef .n h u)
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  have hF := (nevilleTheta_n_ne_zero_iff τ u).1 hu
  have hf : Differentiable ℂ (jacobiThetaFour · τ) := differentiable_jacobiThetaFour hτ
  have hζ : HasDerivAt (fun v ↦ v / jacobiThetaThree 0 τ ^ 2) (1 / jacobiThetaThree 0 τ ^ 2) u :=
    (hasDerivAt_id u).div_const _
  have hN := (hf.deriv _).hasDerivAt.comp u hζ
  have hD := ((hf _).hasDerivAt.comp u hζ).const_mul (jacobiThetaThree 0 τ ^ 2)
  have hA := jacobiThetaFour_mul_deriv_deriv_sub_deriv_sq (u / jacobiThetaThree 0 τ ^ 2) τ
  rw [deriv_jacobiThetaOne_zero] at hA
  refine ((hN.div hD (mul_ne_zero (pow_ne_zero 2 h3) hF)).congr_of_eventuallyEq
    (.of_forall (jacobiZetaTau_eq τ))).congr_deriv ?_
  simp only [jacobiGlaisherTau_def, nevilleTheta_s, nevilleTheta_n, thetaModulus_def,
    Function.comp_apply, deriv_jacobiThetaOne_zero]
  generalize jacobiThetaFour (u / jacobiThetaThree 0 τ ^ 2) τ = F at *
  generalize deriv (jacobiThetaFour · τ) (u / jacobiThetaThree 0 τ ^ 2) = F₁ at *
  generalize deriv (deriv (jacobiThetaFour · τ)) (u / jacobiThetaThree 0 τ ^ 2) = F₂ at *
  have hA' : jacobiThetaFour 0 τ * (F * F₂ - F₁ ^ 2) =
      F ^ 2 * deriv (deriv (jacobiThetaFour · τ)) 0 -
      jacobiThetaOne (u / jacobiThetaThree 0 τ ^ 2) τ ^ 2 *
        (jacobiThetaTwo 0 τ * jacobiThetaThree 0 τ) ^ 2 * jacobiThetaFour 0 τ :=
    mul_left_cancel₀ h4 (by linear_combination hA)
  field_simp
  linear_combination hA'

/-- `Z′(0|τ) = θ₄′′(0|τ)/(θ₃⁴(0|τ) θ₄(0|τ))`, the prime on `θ₄` being the derivative in the
first argument, for every `τ` (both sides are `0` for `τ.im ≤ 0`). -/
theorem deriv_jacobiZetaTau_zero (τ : ℂ) :
    deriv (jacobiZetaTau τ) 0 =
      deriv (deriv (jacobiThetaFour · τ)) 0 / (jacobiThetaThree 0 τ ^ 4 * jacobiThetaFour 0 τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [funext (jacobiZetaTau_eq τ), jacobiThetaThree_undef _ hτ]
  have h0 := (hasDerivAt_jacobiZetaTau_aux (τ := τ) (u := 0)
    (by simp [nevilleTheta_n_zero hτ])).deriv
  rwa [jacobiSnTau_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at h0

/-- **The derivative of Jacobi's zeta function**: where `θ_n(u|τ) ≠ 0`,
`Z′(u) = Z′(0) - k² sn²(u)`, with `k = thetaModulus τ` (DLMF 22.16.30 with 22.16.17). -/
theorem hasDerivAt_jacobiZetaTau {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    HasDerivAt (jacobiZetaTau τ)
      (deriv (jacobiZetaTau τ) 0 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2) u := by
  rw [deriv_jacobiZetaTau_zero]
  exact hasDerivAt_jacobiZetaTau_aux hu

/-- `Z(0) = 0`, for every `τ`: `θ₄′(0) = 0` since `θ₄` is even. -/
@[simp]
theorem jacobiZetaTau_zero (τ : ℂ) : jacobiZetaTau τ 0 = 0 := by
  rw [jacobiZetaTau_eq, zero_div, Function.Even.deriv_zero fun x ↦ jacobiThetaFour_neg x τ,
    zero_div]

/-- `ℰ(0) = 0`, for every `τ`. -/
@[simp]
theorem jacobiEpsilonTau_zero (τ : ℂ) : jacobiEpsilonTau τ 0 = 0 := by
  simp [jacobiEpsilonTau_def]

/-- `Z(K) = 0`, for every `τ`: `θ₄′(π/2) = θ₃′(0) = 0`. -/
@[simp]
theorem jacobiZetaTau_jacobiK (τ : ℂ) : jacobiZetaTau τ (jacobiK τ) = 0 := by
  rw [jacobiZetaTau_eq, jacobiK_def]
  rcases eq_or_ne (jacobiThetaThree 0 τ ^ 2) 0 with hc | hc
  · simp [hc]
  have h : deriv (jacobiThetaFour · τ) (0 + π / 2) = 0 := by
    rw [← deriv_comp_add_const]
    simp only [jacobiThetaFour_add_pi_div_two]
    exact Function.Even.deriv_zero fun x ↦ jacobiThetaThree_neg x τ
  rw [mul_div_cancel_right₀ _ hc, ← zero_add (π / 2 : ℂ), h, zero_div]

/-- `Z` is odd, for all `τ` and `u`, since `θ_n` is even. -/
@[simp]
theorem jacobiZetaTau_neg (τ u : ℂ) : jacobiZetaTau τ (-u) = -jacobiZetaTau τ u := by
  have h := logDeriv_comp_neg (nevilleTheta .n τ) u
  simp only [nevilleTheta_n_neg] at h
  rw [jacobiZetaTau_def, jacobiZetaTau_def, h, neg_neg]

/-- `ℰ` is odd, for all `τ` and `u`. -/
@[simp]
theorem jacobiEpsilonTau_neg (τ u : ℂ) : jacobiEpsilonTau τ (-u) = -jacobiEpsilonTau τ u := by
  rw [jacobiEpsilonTau_def, jacobiEpsilonTau_def, jacobiZetaTau_neg]
  ring

/-- `E = K(1 - Z′(0))`, for every `τ` (DLMF 22.16.30 at `u = K`, with `Z(K) = 0`). -/
theorem jacobiETau_eq_jacobiK_mul (τ : ℂ) :
    jacobiETau τ = jacobiK τ * (1 - deriv (jacobiZetaTau τ) 0) := by
  rw [jacobiETau_def, jacobiEpsilonTau_def, jacobiZetaTau_jacobiK, zero_add, mul_comm]

/-- **`ℰ′ = dn²`**: where `θ_n(u|τ) ≠ 0`, Jacobi's epsilon function has derivative
`dn²(u|τ)`; and `E = K(1 - Z′(0))`, which holds for every `τ` by
`TauCeti.jacobiETau_eq_jacobiK_mul` (DLMF 22.16.17, 22.16.30). -/
theorem hasDerivAt_jacobiEpsilonTau {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    HasDerivAt (jacobiEpsilonTau τ) (jacobiDnTau τ u ^ 2) u ∧
      jacobiETau τ = jacobiK τ * (1 - deriv (jacobiZetaTau τ) 0) := by
  refine ⟨?_, jacobiETau_eq_jacobiK_mul τ⟩
  refine (((hasDerivAt_jacobiZetaTau hu).add ((hasDerivAt_id u).const_mul _)).congr_of_eventuallyEq
    (.of_forall (jacobiEpsilonTau_def τ))).congr_deriv ?_
  linear_combination -jacobiDnTau_sq_add_thetaModulus_sq_mul_jacobiSnTau_sq hu

/-! ### Quasi-periodicity -/

/-- `Z` has the period `2K`: `Z(u + 2K) = Z(u)`, for all `τ` and `u` (DLMF 22.16.34). -/
theorem jacobiZetaTau_periodic (τ : ℂ) : Function.Periodic (jacobiZetaTau τ) (2 * jacobiK τ) := by
  rw [funext (jacobiZetaTau_def τ)]
  apply Function.Periodic.logDeriv
  intro u
  simpa [JacobiLetter.latticeExponent_n] using nevilleTheta_add_lattice .n τ u 1 0

/-- **The lattice quasi-periods of `Z`**: `Z(u + 2mK + 2nτK) = Z(u) - nπi/K` where
`θ_n(u|τ) ≠ 0`, for all integers `m` and `n` (Lawden (3.6.14) for `m = 0`, `n = 1`). -/
theorem jacobiZetaTau_add_lattice {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) (m n : ℤ) :
    jacobiZetaTau τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      jacobiZetaTau τ u - n * π * I / jacobiK τ := by
  have hτ : 0 < τ.im := not_le.1 fun h ↦ hu (nevilleTheta_undef .n h u)
  set l := 2 * m * jacobiK τ + 2 * n * τ * jacobiK τ
  let L := fun v : ℂ ↦ -(2 * I * n * (v / jacobiThetaThree 0 τ ^ 2))
  have h (v : ℂ) : nevilleTheta .n τ (v + l) =
      (-1) ^ n * cexp (-(π * I * τ * n ^ 2)) * (cexp (L v) * nevilleTheta .n τ v) := by
    rw [nevilleTheta_add_lattice, JacobiLetter.latticeExponent_n]
    ring
  have hL : HasDerivAt L (-(2 * I * n * (1 / jacobiThetaThree 0 τ ^ 2))) u :=
    (((hasDerivAt_id u).div_const _).const_mul (2 * I * n)).neg
  have hshift : jacobiZetaTau τ (u + l) = logDeriv (fun v ↦ nevilleTheta .n τ (v + l)) u := by
    rw [jacobiZetaTau_def, logDeriv_apply, logDeriv_apply, deriv_comp_add_const]
  rw [hshift, funext h, jacobiZetaTau_def,
    logDeriv_const_mul _ _ (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (exp_ne_zero _)),
    logDeriv_cexp_mul hu (differentiable_nevilleTheta .n τ u) hL.differentiableAt, hL.deriv,
    jacobiK_def]
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  field_simp
  ring

/-- `Z(u + 2τK) = Z(u) - iπ/K` where `θ_n(u|τ) ≠ 0` (Lawden (3.6.14)). DLMF 22.16.34 gives only the
period `2K`. -/
theorem jacobiZetaTau_add_two_mul_mul_jacobiK {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    jacobiZetaTau τ (u + 2 * τ * jacobiK τ) = jacobiZetaTau τ u - π * I / jacobiK τ := by
  simpa using jacobiZetaTau_add_lattice hu 0 1

/-- `ℰ(u + 2K) = ℰ(u) + 2E`, for all `τ` and `u` (DLMF 22.16.29). -/
theorem jacobiEpsilonTau_add_two_mul_jacobiK (τ u : ℂ) :
    jacobiEpsilonTau τ (u + 2 * jacobiK τ) = jacobiEpsilonTau τ u + 2 * jacobiETau τ := by
  rw [jacobiEpsilonTau_def, jacobiEpsilonTau_def, jacobiZetaTau_periodic,
    jacobiETau_eq_jacobiK_mul]
  ring

/-- `ℰ(u + 2τK) = ℰ(u) + 2τE - iπ/K` where `θ_n(u|τ) ≠ 0`, from the corresponding shift of `Z`. DLMF
22.16.29 gives only the shift by `2K`. -/
theorem jacobiEpsilonTau_add_two_mul_mul_jacobiK {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    jacobiEpsilonTau τ (u + 2 * τ * jacobiK τ) =
      jacobiEpsilonTau τ u + 2 * τ * jacobiETau τ - π * I / jacobiK τ := by
  rw [jacobiEpsilonTau_def, jacobiEpsilonTau_def, jacobiZetaTau_add_two_mul_mul_jacobiK hu,
    jacobiETau_eq_jacobiK_mul]
  ring

/-- **The lattice quasi-periods of `ℰ`**: `ℰ(u + 2mK + 2nτK) = ℰ(u) + 2mE + n(2τE - iπ/K)` where
`θ_n(u|τ) ≠ 0`, for all integers `m` and `n`. -/
theorem jacobiEpsilonTau_add_lattice {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) (m n : ℤ) :
    jacobiEpsilonTau τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      jacobiEpsilonTau τ u + 2 * m * jacobiETau τ +
        n * (2 * τ * jacobiETau τ - π * I / jacobiK τ) := by
  rw [jacobiEpsilonTau_def, jacobiEpsilonTau_def, jacobiZetaTau_add_lattice hu,
    jacobiETau_eq_jacobiK_mul]
  ring

/-- **The quasi-periods of `Z` and `ℰ`**: where `θ_n(u|τ) ≠ 0`, `Z(u + 2K) = Z(u)`,
`Z(u + 2τK) = Z(u) - iπ/K`, `ℰ(u + 2K) = ℰ(u) + 2E` and `ℰ(u + 2τK) = ℰ(u) + 2τE - iπ/K` (DLMF
22.16.29 and 22.16.34 for the shifts by `2K`; Lawden (3.5.8), (3.6.14)). -/
theorem jacobiZetaTau_add_two_mul_jacobiK {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    let K := jacobiK τ
    jacobiZetaTau τ (u + 2 * K) = jacobiZetaTau τ u ∧
      jacobiZetaTau τ (u + 2 * τ * K) = jacobiZetaTau τ u - π * I / K ∧
      jacobiEpsilonTau τ (u + 2 * K) = jacobiEpsilonTau τ u + 2 * jacobiETau τ ∧
      jacobiEpsilonTau τ (u + 2 * τ * K) =
        jacobiEpsilonTau τ u + 2 * τ * jacobiETau τ - π * I / K :=
  ⟨jacobiZetaTau_periodic τ u, jacobiZetaTau_add_two_mul_mul_jacobiK hu,
    jacobiEpsilonTau_add_two_mul_jacobiK τ u, jacobiEpsilonTau_add_two_mul_mul_jacobiK hu⟩

/-! ### The imaginary transformation and Legendre's relation -/

/-- The logarithmic derivative of `θ_c`: where `θ_c(u|τ)` and `θ_n(u|τ)` do not vanish,
`θ_c′(u|τ)/θ_c(u|τ) = Z(u|τ) - dn(u|τ) sc(u|τ)`. -/
theorem logDeriv_nevilleTheta_c {τ u : ℂ} (hc : nevilleTheta .c τ u ≠ 0)
    (hn : nevilleTheta .n τ u ≠ 0) :
    logDeriv (nevilleTheta .c τ) u =
      jacobiZetaTau τ u - jacobiDnTau τ u * jacobiGlaisherTau .s .c τ u := by
  simp only [jacobiZetaTau_def, logDeriv_apply, jacobiGlaisherTau_def]
  field_simp
  linear_combination deriv_nevilleTheta_c_mul_nevilleTheta_n_sub τ u

/-- **Jacobi's imaginary transformation of `Z`**: where `θ_c(u|-1/τ)` and `θ_n(u|-1/τ)` do not
vanish, `Z(iu|τ) = i dn(u|-1/τ) sc(u|-1/τ) - i Z(u|-1/τ) - πiu/(2KK′)` with `K = K(τ)` and
`K′ = K(-1/τ)` (Armitage–Eberlein, Theorem 5.10, (5.50)). -/
theorem jacobiZetaTau_I_mul {τ u : ℂ} (hc : nevilleTheta .c (-1 / τ) u ≠ 0)
    (hn : nevilleTheta .n (-1 / τ) u ≠ 0) :
    jacobiZetaTau τ (I * u) =
      I * (jacobiDnTau (-1 / τ) u * jacobiGlaisherTau .s .c (-1 / τ) u -
        jacobiZetaTau (-1 / τ) u) - π * I * u / (2 * jacobiK τ * jacobiK (-1 / τ)) := by
  have hτ : 0 < τ.im := by
    simpa using im_neg_one_div_pos (not_le.1 fun h ↦ hc (nevilleTheta_undef .c h u))
  have hτ0 : τ ≠ 0 := by rintro rfl; simp at hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  -- the logarithmic derivative of `θ_n(iu|τ) = exp(iu²/(πτθ₃⁴(0|τ))) θ_c(u|-1/τ)`
  have hL : HasDerivAt (fun v : ℂ ↦ I * v ^ 2 / (π * τ * jacobiThetaThree 0 τ ^ 4))
      (I * (2 * u) / (π * τ * jacobiThetaThree 0 τ ^ 4)) u := by
    simpa using ((hasDerivAt_pow 2 u).const_mul I).div_const (π * τ * jacobiThetaThree 0 τ ^ 4)
  have hlog : jacobiZetaTau τ (I * u) * I =
      I * (2 * u) / (π * τ * jacobiThetaThree 0 τ ^ 4) + logDeriv (nevilleTheta .c (-1 / τ)) u := by
    have h := logDeriv_comp (x := u) (differentiable_nevilleTheta .n τ (I * u))
      (differentiableAt_id.const_mul I)
    rw [jacobiZetaTau_def, ← hL.deriv, ← logDeriv_cexp_mul hc
      (differentiable_nevilleTheta .c _ u) hL.differentiableAt, ← funext (nevilleTheta_n_I_mul τ)]
    simpa [Function.comp_def, (hasDerivAt_const_mul I).deriv] using h.symm
  have hK : I * (2 * u) / (π * τ * jacobiThetaThree 0 τ ^ 4) =
      π * u / (2 * jacobiK τ * jacobiK (-1 / τ)) := by
    rw [jacobiK_neg_inv, jacobiK_def]
    field_simp
    linear_combination u * I_sq
  rw [logDeriv_nevilleTheta_c hc hn, hK] at hlog
  linear_combination -I * hlog + jacobiZetaTau τ (I * u) * I_sq

/-- The constant of the imaginary transformation: for `0 < τ.im`,
`Z′(0|τ) + Z′(0|-1/τ) = 1 - π/(2KK′)` with `K = K(τ)` and `K′ = K(-1/τ)`. -/
private lemma deriv_jacobiZetaTau_zero_add {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (jacobiZetaTau τ) 0 + deriv (jacobiZetaTau (-1 / τ)) 0 =
      1 - π / (2 * jacobiK τ * jacobiK (-1 / τ)) := by
  have hτ' := im_neg_one_div_pos hτ
  have hn : nevilleTheta .n (-1 / τ) 0 ≠ 0 := by simp [nevilleTheta_n_zero hτ']
  have hc : nevilleTheta .c (-1 / τ) 0 ≠ 0 := by simp [nevilleTheta_c_zero hτ']
  have hZ {σ : ℂ} (hσ : 0 < σ.im) :
      HasDerivAt (jacobiZetaTau σ) (deriv (jacobiZetaTau σ) 0) 0 :=
    (hasDerivAt_jacobiZetaTau (by simp [nevilleTheta_n_zero hσ])).differentiableAt.hasDerivAt
  have hsc : HasDerivAt (jacobiGlaisherTau .s .c (-1 / τ)) 1 0 := by
    simpa [(hasDerivAt_nevilleTheta_s_zero hτ').deriv, nevilleTheta_c_zero hτ'] using
      hasDerivAt_jacobiGlaisherTau .s .c hc
  -- differentiate both sides of the transformation of `Z` at `u = 0`
  have hl : HasDerivAt (fun u ↦ jacobiZetaTau τ (I * u)) (deriv (jacobiZetaTau τ) 0 * I) 0 := by
    have h : HasDerivAt (jacobiZetaTau τ) (deriv (jacobiZetaTau τ) 0) (I * 0) := by
      simpa using hZ hτ
    exact h.comp 0 (hasDerivAt_const_mul I)
  have hr := ((((hasDerivAt_jacobiDnTau hn).mul hsc).sub (hZ hτ')).const_mul I).sub
    ((hasDerivAt_const_mul (π * I)).div_const (2 * jacobiK τ * jacobiK (-1 / τ)))
  have hev (p : JacobiLetter) (hp : nevilleTheta p (-1 / τ) 0 ≠ 0) :
      ∀ᶠ u in nhds (0 : ℂ), nevilleTheta p (-1 / τ) u ≠ 0 :=
    (differentiable_nevilleTheta p _).continuous.continuousAt.eventually_ne hp
  have h := hl.unique (hr.congr_of_eventuallyEq <| by
    filter_upwards [hev .c hc, hev .n hn] with u huc hun using jacobiZetaTau_I_mul huc hun)
  simp only [jacobiDnTau_zero hτ', jacobiSnTau_zero, mul_zero, zero_mul, neg_zero, zero_add,
    mul_one] at h
  linear_combination -I * h + (deriv (jacobiZetaTau τ) 0 + deriv (jacobiZetaTau (-1 / τ)) 0 - 1 +
    π / (2 * jacobiK τ * jacobiK (-1 / τ))) * I_sq

/-- **Jacobi's imaginary transformation of `ℰ`**: where `θ_c(u|-1/τ)` and `θ_n(u|-1/τ)` do not
vanish, `ℰ(iu|τ) = i(u + dn(u|-1/τ) sc(u|-1/τ) - ℰ(u|-1/τ))` (Armitage–Eberlein (5.52), Lawden
(3.6.12)). In terms of the modulus, `ℰ(iu, k) = i(u + dn(u, k′) sc(u, k′) - ℰ(u, k′))`. -/
theorem jacobiEpsilonTau_I_mul {τ u : ℂ} (hc : nevilleTheta .c (-1 / τ) u ≠ 0)
    (hn : nevilleTheta .n (-1 / τ) u ≠ 0) :
    jacobiEpsilonTau τ (I * u) = I * (u + jacobiDnTau (-1 / τ) u *
      jacobiGlaisherTau .s .c (-1 / τ) u - jacobiEpsilonTau (-1 / τ) u) := by
  have hτ : 0 < τ.im := by
    simpa using im_neg_one_div_pos (not_le.1 fun h ↦ hc (nevilleTheta_undef .c h u))
  rw [jacobiEpsilonTau_def, jacobiEpsilonTau_def, jacobiZetaTau_I_mul hc hn]
  linear_combination -(I * u) * deriv_jacobiZetaTau_zero_add hτ

/-- **Legendre's relation** for complex `τ` in the upper half-plane:
`E K′ + E′ K - K K′ = π/2`, where `K = K(τ)`, `E = E(τ)`, `K′ = K(-1/τ)` and `E′ = E(-1/τ)`
(Armitage–Eberlein, Theorem 5.11; Lawden (3.8.29) for `0 < k < 1`). -/
theorem jacobiETau_legendre {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiETau τ * jacobiK (-1 / τ) + jacobiETau (-1 / τ) * jacobiK τ -
      jacobiK τ * jacobiK (-1 / τ) = π / 2 := by
  have hK {σ : ℂ} (hσ : 0 < σ.im) : jacobiK σ ≠ 0 := by
    simp [jacobiK_def, jacobiThetaThree_zero_ne_zero hσ]
  have hc {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : a * b * (π / (2 * a * b)) = π / 2 := by
    field_simp
  rw [jacobiETau_eq_jacobiK_mul, jacobiETau_eq_jacobiK_mul]
  linear_combination hc (hK hτ) (hK (im_neg_one_div_pos hτ)) -
    jacobiK τ * jacobiK (-1 / τ) * deriv_jacobiZetaTau_zero_add hτ

end TauCeti
