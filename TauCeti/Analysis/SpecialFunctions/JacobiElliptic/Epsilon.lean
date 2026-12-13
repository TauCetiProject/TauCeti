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
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Quadratic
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
quasi-periodicity of `θ₄` gives the quasi-periods of `Z` and `ℰ` for the periods `2K` and
`2iK′ = 2τK`.

At the zeros of `θ_n`, `Z` and `ℰ` take Lean's junk values (`Z = 0` there); for `τ.im ≤ 0`,
`Z = 0`, `ℰ(u) = u` and `E = 0`.

## Main definitions

* `TauCeti.jacobiZetaTau τ u`: Jacobi's zeta function `Z(u|τ)`.
* `TauCeti.jacobiEpsilonTau τ u`: Jacobi's epsilon function `ℰ(u|τ)`.
* `TauCeti.jacobiETau τ`: the complete integral of the second kind `E(τ) = ℰ(K|τ)`.

## Main results

* `TauCeti.jacobiThetaFour_mul_deriv_deriv_sub_deriv_sq`: the second logarithmic derivative of
  `θ₄`, `θ₄²(0)(θ₄θ₄′′ - θ₄′²)(z) = θ₄²(z)θ₄(0)θ₄′′(0) - θ₁²(z)θ₁′²(0)`.
* `TauCeti.jacobiThetaFour_add_pi_mul`, `TauCeti.deriv_jacobiThetaFour_add_pi_mul`: the
  quasi-period `πτ` of `θ₄` and of its derivative.
* `TauCeti.jacobiZetaTau_eq`: `Z(u|τ) = θ₄′(ζ)/(θ₃²(0)θ₄(ζ))`, `ζ = u/θ₃²(0|τ)`;
  `TauCeti.nevilleTheta_n_ne_zero_iff`: `θ_n(u|τ) ≠ 0 ↔ θ₄(ζ|τ) ≠ 0`.
* `TauCeti.deriv_jacobiZetaTau_zero`: `Z′(0) = θ₄′′(0)/(θ₃⁴(0)θ₄(0))`;
  `TauCeti.hasDerivAt_jacobiZetaTau`: `Z′(u) = Z′(0) - k² sn²(u)` where `θ_n(u|τ) ≠ 0`.
* `TauCeti.jacobiZetaTau_zero`, `TauCeti.jacobiEpsilonTau_zero`, `TauCeti.jacobiZetaTau_jacobiK`:
  `Z(0) = ℰ(0) = 0` and `Z(K) = 0`; `TauCeti.jacobiETau_eq_jacobiK_mul`: `E = K(1 - Z′(0))`.
* `TauCeti.hasDerivAt_jacobiEpsilonTau`: `ℰ′ = dn²` where `θ_n(u|τ) ≠ 0`, and
  `E = K(1 - Z′(0))`.
* `TauCeti.jacobiZetaTau_add_two_mul_jacobiK`: the quasi-periods
  `Z(u + 2K) = Z(u)`, `Z(u + 2τK) = Z(u) - iπ/K`, `ℰ(u + 2K) = ℰ(u) + 2E` and
  `ℰ(u + 2τK) = ℰ(u) + 2τE - iπ/K` where `θ_n(u|τ) ≠ 0`, assembled from
  `TauCeti.jacobiZetaTau_periodic`, `TauCeti.jacobiZetaTau_add_two_mul_mul_jacobiK`,
  `TauCeti.jacobiEpsilonTau_add_two_mul_jacobiK` and
  `TauCeti.jacobiEpsilonTau_add_two_mul_mul_jacobiK` (the first and third for every `u`).

## References

* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, (3.5.1)–(3.5.8),
  pp. 63–64, and (3.6.14), p. 66.
* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §22.73, p. 517.
* J. V. Armitage, W. F. Eberlein, *Elliptic Functions*, Cambridge University Press, 2006, §5.6,
  pp. 129–130.
* NIST *Digital Library of Mathematical Functions*, 22.16.17, 22.16.29, 22.16.30, 22.16.34.
* The second derivative of the `θ₄` addition formula is adapted from B. Braams, `lean-DLMF`,
  `DLMF/JacobiElliptic/Related/EpsilonTheta.lean` (`thetaFour_second_relation`),
  <https://github.com/bjbraams/lean-DLMF>.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-! ### The second logarithmic derivative of `θ₄` -/

/-- **The second logarithmic derivative of `θ₄`**: for all `z` and `τ`, with primes for derivatives
in `z`, `θ₄²(0)(θ₄(z)θ₄′′(z) - θ₄′(z)²) = θ₄²(z)θ₄(0)θ₄′′(0) - θ₁²(z)θ₁′(0)²`. It is the
addition formula `θ₄(z + w)θ₄(z - w)θ₄²(0) = θ₄²(z)θ₄²(w) - θ₁²(z)θ₁²(w)` differentiated twice
in `w` at `w = 0`. For `τ.im ≤ 0` both sides are `0`. -/
theorem jacobiThetaFour_mul_deriv_deriv_sub_deriv_sq (z τ : ℂ) :
    jacobiThetaFour 0 τ ^ 2 * (jacobiThetaFour z τ * deriv (deriv (jacobiThetaFour · τ)) z -
        deriv (jacobiThetaFour · τ) z ^ 2) =
      jacobiThetaFour z τ ^ 2 * jacobiThetaFour 0 τ * deriv (deriv (jacobiThetaFour · τ)) 0 -
        jacobiThetaOne z τ ^ 2 * deriv (jacobiThetaOne · τ) 0 ^ 2 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiThetaFour_undef _ hτ, jacobiThetaOne_undef _ hτ]
  set f := (jacobiThetaFour · τ)
  set g := (jacobiThetaOne · τ)
  have hf : Differentiable ℂ f := differentiable_jacobiThetaFour hτ
  have hg : Differentiable ℂ g := differentiable_jacobiThetaOne hτ
  have f1 (x : ℂ) := (hf x).hasDerivAt
  have f2 (x : ℂ) := (hf.deriv x).hasDerivAt
  have g1 (x : ℂ) := (hg x).hasDerivAt
  have g2 (x : ℂ) := (hg.deriv x).hasDerivAt
  have hf0 : deriv f 0 = 0 := Function.Even.deriv_zero fun x ↦ jacobiThetaFour_neg x τ
  have hg0 : g 0 = 0 := jacobiThetaOne_zero τ
  -- first derivatives in `w` of both sides of the addition formula
  have hL (w : ℂ) : HasDerivAt (fun w ↦ f (z + w) * f (z - w) * f 0 ^ 2)
      ((deriv f (z + w) * f (z - w) - f (z + w) * deriv f (z - w)) * f 0 ^ 2) w := by
    convert (((f1 (z + w)).comp_const_add z w).mul ((f1 (z - w)).comp_const_sub z w)).mul_const
      (f 0 ^ 2) using 1
    ring
  have hR (w : ℂ) : HasDerivAt (fun w ↦ f z ^ 2 * f w ^ 2 - g z ^ 2 * g w ^ 2)
      (f z ^ 2 * (2 * f w * deriv f w) - g z ^ 2 * (2 * g w * deriv g w)) w := by
    convert (((f1 w).pow 2).const_mul (f z ^ 2)).sub (((g1 w).pow 2).const_mul (g z ^ 2)) using 1
    simp only [Nat.cast_ofNat]
    ring
  have hLR : (fun w ↦ (deriv f (z + w) * f (z - w) - f (z + w) * deriv f (z - w)) * f 0 ^ 2) =
      fun w ↦ f z ^ 2 * (2 * f w * deriv f w) - g z ^ 2 * (2 * g w * deriv g w) :=
    funext fun w ↦ (hL w).unique ((hR w).congr_of_eventuallyEq (.of_forall fun w ↦ by
      simpa [f, g] using jacobiThetaFour_add_mul_jacobiThetaFour_sub' z w τ))
  -- second derivatives at `w = 0`
  have hL2 := ((((f2 (z + 0)).comp_const_add z 0).mul ((f1 (z - 0)).comp_const_sub z 0)).sub
    (((f1 (z + 0)).comp_const_add z 0).mul ((f2 (z - 0)).comp_const_sub z 0))).mul_const
    (f 0 ^ 2)
  have hR2 := ((((f1 0).const_mul 2).mul (f2 0)).const_mul (f z ^ 2)).sub
    ((((g1 0).const_mul 2).mul (g2 0)).const_mul (g z ^ 2))
  have h := hL2.unique (hR2.congr_of_eventuallyEq (.of_forall fun w ↦ congrFun hLR w))
  simp only [add_zero, sub_zero, hf0, hg0] at h
  linear_combination h / 2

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

/-! ### `Z` in terms of `θ₄` -/

/-- `Z(u|τ) = θ₄′(ζ|τ)/(θ₃²(0|τ) θ₄(ζ|τ))` with `ζ = u/θ₃²(0|τ)`, the prime being the
derivative in `ζ`, for all `τ` and `u` (both sides are `0` at the zeros of `θ₄(ζ|τ)` and for
`τ.im ≤ 0`). -/
theorem jacobiZetaTau_eq (τ u : ℂ) :
    jacobiZetaTau τ u = deriv (jacobiThetaFour · τ) (u / jacobiThetaThree 0 τ ^ 2) /
      (jacobiThetaThree 0 τ ^ 2 * jacobiThetaFour (u / jacobiThetaThree 0 τ ^ 2) τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiZetaTau_def, logDeriv_apply, funext (nevilleTheta_undef .n hτ),
      jacobiThetaThree_undef _ hτ]
  set c := jacobiThetaThree 0 τ ^ 2
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  have hd : HasDerivAt (nevilleTheta .n τ)
      (deriv (jacobiThetaFour · τ) (u / c) * (1 / c) / jacobiThetaFour 0 τ) u := by
    rw [funext (nevilleTheta_n τ)]
    exact ((differentiable_jacobiThetaFour hτ _).hasDerivAt.comp u
      ((hasDerivAt_id u).div_const c)).div_const _
  rw [jacobiZetaTau_def, logDeriv_apply, hd.deriv, nevilleTheta_n,
    div_div_div_cancel_right₀ h4, mul_one_div, div_div, mul_comm c]

/-- `θ_n(u|τ) ≠ 0` if and only if `θ₄(u/θ₃²(0|τ)|τ) ≠ 0`, for all `τ` and `u`. -/
theorem nevilleTheta_n_ne_zero_iff (τ u : ℂ) :
    nevilleTheta .n τ u ≠ 0 ↔ jacobiThetaFour (u / jacobiThetaThree 0 τ ^ 2) τ ≠ 0 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ, jacobiThetaFour_undef _ hτ]
  rw [nevilleTheta_n, div_ne_zero_iff, and_iff_left (jacobiThetaFour_zero_ne_zero hτ)]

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

/-- `E = K(1 - Z′(0))`, for every `τ` (DLMF 22.16.30 at `u = K`, with `Z(K) = 0`). -/
theorem jacobiETau_eq_jacobiK_mul (τ : ℂ) :
    jacobiETau τ = jacobiK τ * (1 - deriv (jacobiZetaTau τ) 0) := by
  rw [jacobiETau_def, jacobiEpsilonTau_def, jacobiZetaTau_jacobiK, zero_add, mul_comm]

/-- **`ℰ′ = dn²`**: where `θ_n(u|τ) ≠ 0`, Jacobi's epsilon function has derivative
`dn²(u|τ)`; and `E = K(1 - Z′(0))`, for every `τ` (DLMF 22.16.17, 22.16.30). -/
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
  intro u
  rw [jacobiZetaTau_eq, jacobiZetaTau_eq, jacobiK_def]
  rcases eq_or_ne (jacobiThetaThree 0 τ) 0 with hc | hc
  · simp [hc]
  have e : (u + 2 * (π / 2 * jacobiThetaThree 0 τ ^ 2)) / jacobiThetaThree 0 τ ^ 2 =
      u / jacobiThetaThree 0 τ ^ 2 + π := by
    field_simp
  have hd (z : ℂ) : deriv (jacobiThetaFour · τ) (z + π) = deriv (jacobiThetaFour · τ) z := by
    rw [← deriv_comp_add_const]
    simp only [jacobiThetaFour_add_pi]
  rw [e, hd, jacobiThetaFour_add_pi]

/-- `θ₄(z + πτ|τ) = -q⁻¹ e^{-2iz} θ₄(z|τ)` with `q⁻¹ = e^{-iπτ}`, for all `z` and `τ`
(DLMF 20.2.9). -/
theorem jacobiThetaFour_add_pi_mul (z τ : ℂ) :
    jacobiThetaFour (z + π * τ) τ =
      -cexp (-(π * I * τ)) * cexp (-(2 * I * z)) * jacobiThetaFour z τ := by
  simpa [mul_comm τ (π : ℂ)] using jacobiThetaFour_add_lattice z τ 0 1

/-- `θ₄′(z + πτ|τ) = -q⁻¹ e^{-2iz} (θ₄′(z|τ) - 2i θ₄(z|τ))` with `q⁻¹ = e^{-iπτ}`, the prime
being the derivative in `z`: the derivative of `TauCeti.jacobiThetaFour_add_pi_mul`. -/
theorem deriv_jacobiThetaFour_add_pi_mul (z τ : ℂ) :
    deriv (jacobiThetaFour · τ) (z + π * τ) = -cexp (-(π * I * τ)) * cexp (-(2 * I * z)) *
      (deriv (jacobiThetaFour · τ) z - 2 * I * jacobiThetaFour z τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiThetaFour_undef _ hτ]
  have he : HasDerivAt (fun x ↦ cexp (-(2 * I * x))) (cexp (-(2 * I * z)) * -(2 * I)) z := by
    simpa using ((hasDerivAt_id z).const_mul (2 * I)).neg.cexp
  have H : HasDerivAt (fun x ↦ -cexp (-(π * I * τ)) * cexp (-(2 * I * x)) * jacobiThetaFour x τ)
      (-cexp (-(π * I * τ)) * (cexp (-(2 * I * z)) * -(2 * I)) * jacobiThetaFour z τ +
        -cexp (-(π * I * τ)) * cexp (-(2 * I * z)) * deriv (jacobiThetaFour · τ) z) z :=
    (he.const_mul _).mul (differentiable_jacobiThetaFour hτ z).hasDerivAt
  rw [← deriv_comp_add_const]
  simp only [jacobiThetaFour_add_pi_mul]
  rw [H.deriv]
  ring

/-- `Z(u + 2τK) = Z(u) - iπ/K` where `θ_n(u|τ) ≠ 0` (DLMF 22.16.34, Lawden (3.6.14)). -/
theorem jacobiZetaTau_add_two_mul_mul_jacobiK {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    jacobiZetaTau τ (u + 2 * τ * jacobiK τ) = jacobiZetaTau τ u - π * I / jacobiK τ := by
  have hτ : 0 < τ.im := not_le.1 fun h ↦ hu (nevilleTheta_undef .n h u)
  have hfζ := (nevilleTheta_n_ne_zero_iff τ u).1 hu
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have e : (u + 2 * τ * (π / 2 * jacobiThetaThree 0 τ ^ 2)) / jacobiThetaThree 0 τ ^ 2 =
      u / jacobiThetaThree 0 τ ^ 2 + π * τ := by
    field_simp
  rw [jacobiZetaTau_eq, jacobiZetaTau_eq, jacobiK_def, e, deriv_jacobiThetaFour_add_pi_mul,
    jacobiThetaFour_add_pi_mul]
  field_simp

/-- `ℰ(u + 2K) = ℰ(u) + 2E`, for all `τ` and `u` (DLMF 22.16.29). -/
theorem jacobiEpsilonTau_add_two_mul_jacobiK (τ u : ℂ) :
    jacobiEpsilonTau τ (u + 2 * jacobiK τ) = jacobiEpsilonTau τ u + 2 * jacobiETau τ := by
  rw [jacobiEpsilonTau_def, jacobiEpsilonTau_def, jacobiZetaTau_periodic,
    jacobiETau_eq_jacobiK_mul]
  ring

/-- `ℰ(u + 2τK) = ℰ(u) + 2τE - iπ/K` where `θ_n(u|τ) ≠ 0` (DLMF 22.16.29). -/
theorem jacobiEpsilonTau_add_two_mul_mul_jacobiK {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    jacobiEpsilonTau τ (u + 2 * τ * jacobiK τ) =
      jacobiEpsilonTau τ u + 2 * τ * jacobiETau τ - π * I / jacobiK τ := by
  rw [jacobiEpsilonTau_def, jacobiEpsilonTau_def, jacobiZetaTau_add_two_mul_mul_jacobiK hu,
    jacobiETau_eq_jacobiK_mul]
  ring

/-- **The quasi-periods of `Z` and `ℰ`**: where `θ_n(u|τ) ≠ 0`, `Z(u + 2K) = Z(u)`,
`Z(u + 2τK) = Z(u) - iπ/K`, `ℰ(u + 2K) = ℰ(u) + 2E` and `ℰ(u + 2τK) = ℰ(u) + 2τE - iπ/K`
(DLMF 22.16.29, 22.16.34; Lawden (3.5.8), (3.6.14)). -/
theorem jacobiZetaTau_add_two_mul_jacobiK {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    let K := jacobiK τ
    jacobiZetaTau τ (u + 2 * K) = jacobiZetaTau τ u ∧
      jacobiZetaTau τ (u + 2 * τ * K) = jacobiZetaTau τ u - π * I / K ∧
      jacobiEpsilonTau τ (u + 2 * K) = jacobiEpsilonTau τ u + 2 * jacobiETau τ ∧
      jacobiEpsilonTau τ (u + 2 * τ * K) =
        jacobiEpsilonTau τ u + 2 * τ * jacobiETau τ - π * I / K :=
  ⟨jacobiZetaTau_periodic τ u, jacobiZetaTau_add_two_mul_mul_jacobiK hu,
    jacobiEpsilonTau_add_two_mul_jacobiK τ u, jacobiEpsilonTau_add_two_mul_mul_jacobiK hu⟩

end TauCeti
