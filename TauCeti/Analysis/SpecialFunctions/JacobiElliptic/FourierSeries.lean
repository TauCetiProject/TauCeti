/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Derivative
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Landen
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.LogDeriv
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Watson

/-!
# Fourier series of the Jacobian elliptic functions

Let `q^a = e^{iπτa}`, `K = (π/2) θ₃²(0|τ)`, `k = θ₂²(0|τ)/θ₃²(0|τ)` and
`u = θ₃²(0|τ) ζ = 2Kζ/π`. In the strip `|Im ζ| < π Im τ / 2`, which is bounded by the lines
through the poles nearest to the real axis,

  `sn(u|τ) = (2π/(Kk)) ∑_{n ≥ 0} q^{n+1/2} sin((2n+1)ζ) / (1 - q^{2n+1})`,
  `cn(u|τ) = (2π/(Kk)) ∑_{n ≥ 0} q^{n+1/2} cos((2n+1)ζ) / (1 + q^{2n+1})`,
  `dn(u|τ) = π/(2K) + (2π/K) ∑_{n ≥ 1} qⁿ cos(2nζ) / (1 + q^{2n})`.

## Main results

* `TauCeti.hasSum_jacobiSnTau_fourier`: the three series.

## Implementation notes

The three functions are written through logarithmic derivatives of theta functions, whose Fourier
series are known: `k sn = (log(dn - k cn))′`, where `dn - k cn` is a constant multiple of
`θ₄(ζ/2|τ/2)/θ₃(ζ/2|τ/2)`, and `i dn = (log(cn + i sn))′`, where `cn + i sn` is a constant
multiple of `e^{iζ} θ₄²(ζ + πτ/2|2τ)/θ₄(ζ|τ)`. The series of `cn` is the one of `sn` at `τ + 1`,
because `cn(θ₃²(0|τ) ζ|τ) = sn(θ₃²(0|τ + 1)(ζ + π/2)|τ + 1)`.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §22.6, p. 510.
* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, §8.7, p. 221.
* NIST *Digital Library of Mathematical Functions*, 22.11.1–22.11.3.
-/

public section

open Complex
open scoped Real Topology

namespace TauCeti

variable {τ ζ : ℂ}

/-! ### The functions through logarithmic derivatives of theta functions -/

/-- `θ_n`, the denominator of `sn`, `cn` and `dn`, does not vanish at `θ₃²(0|τ) ζ` if
`θ₄(ζ|τ) ≠ 0`. -/
private theorem nevilleTheta_n_mul_ne_zero (h : jacobiThetaFour ζ τ ≠ 0) :
    nevilleTheta .n τ (jacobiThetaThree 0 τ ^ 2 * ζ) ≠ 0 := by
  have h3 := jacobiThetaThree_zero_ne_zero (im_pos_of_jacobiThetaFour_ne_zero h)
  rwa [nevilleTheta_n_ne_zero_iff, mul_div_cancel_left₀ _ (pow_ne_zero 2 h3)]

/-- `dn - k cn` at `θ₃²(0|τ) ζ` is a constant multiple of `θ₄(ζ/2|τ/2)/θ₃(ζ/2|τ/2)`. -/
private theorem jacobiDnTau_sub_jacobiCnTau_eq (ζ τ : ℂ) :
    jacobiDnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) -
        thetaModulus τ * jacobiCnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) =
      jacobiThetaFour 0 τ ^ 2 / jacobiThetaThree 0 τ ^ 2 *
        (jacobiThetaFour (ζ / 2) (τ / 2) / jacobiThetaThree (ζ / 2) (τ / 2)) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · rw [jacobiDnTau_jacobiThetaThree_zero_sq_mul, jacobiCnTau_jacobiThetaThree_zero_sq_mul,
      jacobiThetaFour_undef 0 hτ]
    simp
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  -- `θ₄²(ζ/2|τ/2) = θ₃(ζ|τ) θ₃(0|τ) - θ₂(ζ|τ) θ₂(0|τ)` and
  -- `θ₃(ζ/2|τ/2) θ₄(ζ/2|τ/2) = θ₄(0|τ) θ₄(ζ|τ)`
  have hsq := jacobiThetaFour_mul_jacobiThetaFour (ζ / 2) (ζ / 2) (τ / 2)
  have hmul := jacobiThetaThree_mul_jacobiThetaFour (ζ / 2) (τ / 2)
  rw [add_halves, sub_self, mul_div_cancel₀ τ two_ne_zero] at hsq
  rw [mul_div_cancel₀ ζ two_ne_zero, mul_div_cancel₀ τ two_ne_zero] at hmul
  have hquot : jacobiThetaFour (ζ / 2) (τ / 2) / jacobiThetaThree (ζ / 2) (τ / 2) =
      (jacobiThetaThree ζ τ * jacobiThetaThree 0 τ - jacobiThetaTwo ζ τ * jacobiThetaTwo 0 τ) /
        (jacobiThetaFour 0 τ * jacobiThetaFour ζ τ) := by
    rw [← hsq, ← hmul]
    rcases eq_or_ne (jacobiThetaFour (ζ / 2) (τ / 2)) 0 with h | h
    · simp [h]
    · rw [mul_div_mul_right _ _ h]
  rw [hquot, jacobiDnTau_jacobiThetaThree_zero_sq_mul, jacobiCnTau_jacobiThetaThree_zero_sq_mul,
    thetaModulus_def]
  field_simp

/-- `cn + i sn` at `θ₃²(0|τ) ζ` is a constant multiple of
`M(ζ|τ) θ₄²(ζ + πτ/2|2τ)/θ₄(ζ|τ)`, with the multiplier `M(ζ|τ) = e^{iζ + πiτ/4}`. -/
private theorem jacobiCnTau_add_I_mul_jacobiSnTau_eq (ζ τ : ℂ) :
    jacobiCnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) +
        I * jacobiSnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) =
      2 / jacobiThetaTwo 0 τ * (thetaMultiplier ζ τ *
        jacobiThetaFour (ζ + π * τ / 2) (2 * τ) ^ 2 / jacobiThetaFour ζ τ) := by
  have hM := thetaMultiplier_ne_zero ζ τ
  have h := jacobiThetaThree_mul_jacobiThetaFour_add_jacobiThetaFour_mul_jacobiThetaThree
    (ζ + π * τ / 2) 0 τ
  rw [add_zero, sub_zero, jacobiThetaThree_add_pi_mul_div_two,
    jacobiThetaFour_add_pi_mul_div_two] at h
  rw [jacobiCnTau_jacobiThetaThree_zero_sq_mul, jacobiSnTau_jacobiThetaThree_zero_sq_mul]
  have hnum : 2 * (thetaMultiplier ζ τ * jacobiThetaFour (ζ + π * τ / 2) (2 * τ) ^ 2) =
      jacobiThetaFour 0 τ * jacobiThetaTwo ζ τ +
        I * (jacobiThetaThree 0 τ * jacobiThetaOne ζ τ) := by
    generalize ζ + π * τ / 2 = a at h ⊢
    field_simp at h
    linear_combination -h
  linear_combination -(hnum / (jacobiThetaTwo 0 τ * jacobiThetaFour ζ τ))

/-- `θ₂²(0|τ) sn(θ₃²(0|τ) ζ|τ)` through the logarithmic derivatives of `θ₄` and `θ₃` at
`(ζ/2|τ/2)`. -/
private theorem two_mul_jacobiSnTau_eq (h : jacobiThetaFour ζ τ ≠ 0) :
    2 * (jacobiThetaTwo 0 τ ^ 2 * jacobiSnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ)) =
      logDeriv (jacobiThetaFour · (τ / 2)) (ζ / 2) -
        logDeriv (jacobiThetaThree · (τ / 2)) (ζ / 2) := by
  have hτ := im_pos_of_jacobiThetaFour_ne_zero h
  have hτ' : 0 < (τ / 2).im := by simpa using hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  have hn := nevilleTheta_n_mul_ne_zero h
  -- neither theta function vanishes at `(ζ/2|τ/2)`
  have hmul := jacobiThetaThree_mul_jacobiThetaFour (ζ / 2) (τ / 2)
  rw [mul_div_cancel₀ ζ two_ne_zero, mul_div_cancel₀ τ two_ne_zero] at hmul
  obtain ⟨hP, hQ⟩ := mul_ne_zero_iff.1 (hmul ▸ mul_ne_zero h4 h)
  let F : ℂ → ℂ := fun w ↦ jacobiDnTau τ (jacobiThetaThree 0 τ ^ 2 * w) -
    thetaModulus τ * jacobiCnTau τ (jacobiThetaThree 0 τ ^ 2 * w)
  have hF : F = fun w ↦ jacobiThetaFour 0 τ ^ 2 / jacobiThetaThree 0 τ ^ 2 *
      (jacobiThetaFour (w / 2) (τ / 2) / jacobiThetaThree (w / 2) (τ / 2)) :=
    funext (jacobiDnTau_sub_jacobiCnTau_eq · τ)
  have hFζ : F ζ ≠ 0 := by
    rw [hF]
    exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 h4) (pow_ne_zero 2 h3)) (div_ne_zero hQ hP)
  -- `F′ = θ₃²(0|τ) k sn · F` from the derivatives of `cn` and `dn`
  have hleft : logDeriv F ζ =
      jacobiThetaTwo 0 τ ^ 2 * jacobiSnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) := by
    have hd : HasDerivAt F _ ζ := ((hasDerivAt_jacobiDnTau hn).comp ζ (hasDerivAt_const_mul _)).sub
      (((hasDerivAt_jacobiCnTau hn).comp ζ (hasDerivAt_const_mul _)).const_mul (thetaModulus τ))
    rw [logDeriv_apply, hd.deriv, div_eq_iff hFζ]
    simp only [F, thetaModulus_def]
    field_simp
    ring
  have hright : logDeriv F ζ = (logDeriv (jacobiThetaFour · (τ / 2)) (ζ / 2) -
      logDeriv (jacobiThetaThree · (τ / 2)) (ζ / 2)) / 2 := by
    have hhalf := (hasDerivAt_id' ζ).div_const 2
    have d4 := (differentiable_jacobiThetaFour hτ' (ζ / 2)).hasDerivAt.comp ζ hhalf
    have d3 := (differentiable_jacobiThetaThree hτ' (ζ / 2)).hasDerivAt.comp ζ hhalf
    have hd : HasDerivAt F _ ζ := ((d4.div d3 hP).const_mul
      (jacobiThetaFour 0 τ ^ 2 / jacobiThetaThree 0 τ ^ 2)).congr_of_eventuallyEq (.of_eq hF)
    rw [logDeriv_apply, hd.deriv, hF, logDeriv_apply, logDeriv_apply]
    simp only [Function.comp_apply]
    generalize deriv (jacobiThetaFour · (τ / 2)) (ζ / 2) = D4,
      deriv (jacobiThetaThree · (τ / 2)) (ζ / 2) = D3, jacobiThetaFour (ζ / 2) (τ / 2) = Q,
      jacobiThetaThree (ζ / 2) (τ / 2) = P at hP hQ ⊢
    field_simp
  rw [← hleft, hright]
  ring

/-- `θ₃²(0|τ) dn(θ₃²(0|τ) ζ|τ)` through the logarithmic derivatives of `θ₄` at `(ζ|τ)` and at
`(ζ + πτ/2|2τ)`. -/
private theorem jacobiThetaThree_zero_sq_mul_jacobiDnTau_eq (h : jacobiThetaFour ζ τ ≠ 0) :
    jacobiThetaThree 0 τ ^ 2 * jacobiDnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) - 1 =
      I * logDeriv (jacobiThetaFour · τ) ζ -
        2 * I * logDeriv (jacobiThetaFour · (2 * τ)) (ζ + π * τ / 2) := by
  have hτ := im_pos_of_jacobiThetaFour_ne_zero h
  have h2 := jacobiThetaTwo_zero_ne_zero hτ
  have hn := nevilleTheta_n_mul_ne_zero h
  have hM := thetaMultiplier_ne_zero ζ τ
  have h2τ : 0 < (2 * τ).im := by simpa using hτ
  -- the zeros of `θ₄(· + πτ/2|2τ)` are among those of `θ₄(·|τ)`
  have h' : jacobiThetaFour (ζ + π * τ / 2) (2 * τ) ≠ 0 := fun h0 ↦ by
    obtain ⟨m, n, hmn⟩ := (jacobiThetaFour_eq_zero_iff h2τ).1 h0
    exact h ((jacobiThetaFour_eq_zero_iff hτ).2 ⟨m, 2 * n, by push_cast; linear_combination hmn⟩)
  let G : ℂ → ℂ := fun w ↦ jacobiCnTau τ (jacobiThetaThree 0 τ ^ 2 * w) +
    I * jacobiSnTau τ (jacobiThetaThree 0 τ ^ 2 * w)
  have hG : G = fun w ↦ 2 / jacobiThetaTwo 0 τ * (thetaMultiplier w τ *
      jacobiThetaFour (w + π * τ / 2) (2 * τ) ^ 2 / jacobiThetaFour w τ) :=
    funext (jacobiCnTau_add_I_mul_jacobiSnTau_eq · τ)
  have hGζ : G ζ ≠ 0 := by
    rw [hG]
    exact mul_ne_zero (div_ne_zero two_ne_zero h2)
      (div_ne_zero (mul_ne_zero hM (pow_ne_zero 2 h')) h)
  -- `G′ = i θ₃²(0|τ) dn · G` from the derivatives of `cn` and `sn`
  have hleft : logDeriv G ζ =
      I * (jacobiThetaThree 0 τ ^ 2 * jacobiDnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ)) := by
    have hd : HasDerivAt G _ ζ := ((hasDerivAt_jacobiCnTau hn).comp ζ (hasDerivAt_const_mul _)).add
      (((hasDerivAt_jacobiSnTau hn).comp ζ (hasDerivAt_const_mul _)).const_mul I)
    rw [logDeriv_apply, hd.deriv, div_eq_iff hGζ]
    simp only [G]
    linear_combination -(jacobiThetaThree 0 τ ^ 2 *
      jacobiDnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) *
        jacobiSnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ)) * I_sq
  have hright : logDeriv G ζ = I + 2 * logDeriv (jacobiThetaFour · (2 * τ)) (ζ + π * τ / 2) -
      logDeriv (jacobiThetaFour · τ) ζ := by
    have d1 : HasDerivAt (thetaMultiplier · τ) (thetaMultiplier ζ τ * I) ζ := by
      simp only [thetaMultiplier_def]
      exact ((hasDerivAt_const_mul I).add_const _).cexp
    have d4 := (differentiable_jacobiThetaFour hτ ζ).hasDerivAt
    have d4' := ((differentiable_jacobiThetaFour h2τ
      (ζ + π * τ / 2)).hasDerivAt.comp_add_const ζ (π * τ / 2)).pow 2
    have hd : HasDerivAt G _ ζ := (((d1.mul d4').div d4 h).const_mul
      (2 / jacobiThetaTwo 0 τ)).congr_of_eventuallyEq (.of_eq hG)
    rw [logDeriv_apply, hd.deriv, hG, logDeriv_apply, logDeriv_apply]
    simp only [Pi.mul_apply, Pi.pow_apply]
    generalize deriv (jacobiThetaFour · (2 * τ)) (ζ + π * τ / 2) = D',
      deriv (jacobiThetaFour · τ) ζ = D, jacobiThetaFour (ζ + π * τ / 2) (2 * τ) = Q,
      jacobiThetaFour ζ τ = P at h h' ⊢
    push_cast
    field_simp
  linear_combination -I * (hleft.symm.trans hright) +
    (jacobiThetaThree 0 τ ^ 2 * jacobiDnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) - 1) * I_sq

/-! ### The series -/

/-- The series of `sn` with the factor `θ₂²(0|τ)`. -/
private theorem hasSum_mul_jacobiSnTau (hζ : |ζ.im| < π * τ.im / 2) :
    HasSum (fun n : ℕ ↦ 4 * (cexp (π * I * τ * (n + 1 / 2)) * sin ((2 * n + 1) * ζ) /
        (1 - cexp (π * I * τ * (2 * n + 1)))))
      (jacobiThetaTwo 0 τ ^ 2 * jacobiSnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ)) := by
  have hstrip : |(ζ / 2).im| < π * (τ / 2).im / 2 := by
    rw [div_ofNat_im, div_ofNat_im, abs_div, abs_two]
    linarith
  have hs := ((hasSum_logDeriv_jacobiThetaFour_fourier hstrip).sub
    (hasSum_logDeriv_jacobiThetaThree_fourier hstrip)).div_const 2
  rw [← two_mul_jacobiSnTau_eq (jacobiThetaFour_ne_zero_of_abs_im_lt hζ),
    mul_div_cancel_left₀ _ two_ne_zero] at hs
  -- the terms of odd index cancel
  refine ((Function.Injective.hasSum_iff (g := fun n : ℕ ↦ 2 * n)
    (mul_right_injective₀ two_ne_zero) fun n hn ↦ ?_).2 hs).congr_fun fun n ↦ ?_
  · have hodd : Odd n := Nat.not_even_iff_odd.1 fun h ↦ hn (by
      obtain ⟨m, rfl⟩ := h
      exact ⟨m, two_mul m⟩)
    rw [hodd.add_one.neg_one_pow]
    ring
  · have e1 : cexp (π * I * (τ / 2)) ^ (2 * n + 1) = cexp (π * I * τ * (n + 1 / 2)) := by
      rw [← exp_natCast_mul]
      congr 1
      push_cast
      ring
    have e2 : cexp (π * I * (τ / 2)) ^ (2 * (2 * n) + 2) = cexp (π * I * τ * (2 * n + 1)) := by
      rw [← exp_natCast_mul]
      congr 1
      push_cast
      ring
    have e3 : 2 * (((2 * n : ℕ) : ℂ) + 1) * (ζ / 2) = (2 * n + 1) * ζ := by
      push_cast
      ring
    simp only [Function.comp_apply, e1, e2, e3, (odd_two_mul_add_one n).neg_one_pow]
    ring

/-- The series of `cn` with the factor `θ₂²(0|τ)`: the one of `sn` at `(ζ + π/2|τ + 1)`. -/
private theorem hasSum_mul_jacobiCnTau (hζ : |ζ.im| < π * τ.im / 2) :
    HasSum (fun n : ℕ ↦ 4 * (cexp (π * I * τ * (n + 1 / 2)) * cos ((2 * n + 1) * ζ) /
        (1 + cexp (π * I * τ * (2 * n + 1)))))
      (jacobiThetaTwo 0 τ ^ 2 * jacobiCnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ)) := by
  have hE := exp_ne_zero (π * I / 4)
  have hE2 : cexp (π * I / 4) ^ 2 = I := by
    rw [← exp_natCast_mul, show ((2 : ℕ) : ℂ) * (π * I / 4) = π / 2 * I by push_cast; ring,
      exp_pi_div_two_mul_I]
  have hs := (hasSum_mul_jacobiSnTau (ζ := ζ + π / 2) (τ := τ + 1)
    (by simpa [div_ofNat_im] using hζ)).mul_left (-I)
  have hval : -I * (jacobiThetaTwo 0 (τ + 1) ^ 2 *
      jacobiSnTau (τ + 1) (jacobiThetaThree 0 (τ + 1) ^ 2 * (ζ + π / 2))) =
      jacobiThetaTwo 0 τ ^ 2 * jacobiCnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) := by
    rw [jacobiSnTau_jacobiThetaThree_zero_sq_mul, jacobiCnTau_jacobiThetaThree_zero_sq_mul,
      jacobiThetaTwo_add_one, jacobiThetaThree_add_one, jacobiThetaOne_add_one,
      jacobiThetaFour_add_one, jacobiThetaOne_add_pi_div_two, jacobiThetaThree_add_pi_div_two,
      mul_pow, hE2, mul_div_mul_left _ _ hE |>.symm]
    field_simp
    rw [I_sq]
    ring
  rw [hval] at hs
  refine hs.congr_fun fun n ↦ ?_
  have e1 : cexp (π * I * (τ + 1) * (n + 1 / 2)) =
      (-1) ^ n * I * cexp (π * I * τ * (n + 1 / 2)) := by
    rw [show π * I * (τ + 1) * (n + 1 / 2) = π * I * τ * (n + 1 / 2) + (n * (π * I) + π / 2 * I) by
      ring, exp_add, exp_add, exp_natCast_mul, exp_pi_mul_I, exp_pi_div_two_mul_I, mul_comm]
  have e2 : cexp (π * I * (τ + 1) * (2 * n + 1)) = -cexp (π * I * τ * (2 * n + 1)) := by
    rw [show π * I * (τ + 1) * (2 * n + 1) = π * I * τ * (2 * n + 1) + π * I + n * (2 * π * I) by
      ring, exp_periodic.nat_mul n, exp_add_pi_mul_I]
  have e3 : sin ((2 * n + 1) * (ζ + π / 2)) = (-1) ^ n * cos ((2 * n + 1) * ζ) := by
    rw [show (2 * n + 1) * (ζ + π / 2) = (2 * n + 1) * ζ + π / 2 + n * π by ring,
      sin_antiperiodic.add_nat_mul_eq n, sin_add_pi_div_two]
  have hsq : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  rw [e1, e2, e3, sub_neg_eq_add]
  linear_combination (4 * (cexp (π * I * τ * (n + 1 / 2)) * cos ((2 * n + 1) * ζ) /
    (1 + cexp (π * I * τ * (2 * n + 1))))) * (((-1 : ℂ) ^ n) ^ 2 * I_sq - hsq)

/-- The partial fractions behind the terms of the series of `dn`: here `x = qⁿ` and
`y = e^{2inζ}`; the identity holds for `x² ≠ ±1`. -/
private theorem dn_term_aux {x y : ℂ} (h1 : 1 - x ^ 2 ≠ 0) (h2 : 1 + x ^ 2 ≠ 0) :
    4 * (x * ((y⁻¹ + y) / 2) / (1 + x ^ 2)) =
      I * (4 * (x / (1 - x ^ 2)) * ((y⁻¹ - y) * I / 2)) -
        2 * I * (4 * (x ^ 2 / (1 - x ^ 4)) * (((y * x)⁻¹ - y * x) * I / 2)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have h4 : 1 - x ^ 4 = (1 - x ^ 2) * (1 + x ^ 2) := by ring
  rw [h4]
  field_simp
  rw [I_sq]
  ring

/-- The series of `dn` with the factor `θ₃²(0|τ)`. -/
private theorem hasSum_mul_jacobiDnTau (hζ : |ζ.im| < π * τ.im / 2) :
    HasSum (fun n : ℕ ↦ 4 * (cexp (π * I * τ * (n + 1)) * cos (2 * (n + 1) * ζ) /
        (1 + cexp (π * I * τ * (2 * (n + 1))))))
      (jacobiThetaThree 0 τ ^ 2 * jacobiDnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) - 1) := by
  have hτ : 0 < τ.im := pos_of_mul_pos_right (by linarith [abs_nonneg ζ.im]) Real.pi_pos.le
  have hstrip : |(ζ + π * τ / 2).im| < π * (2 * τ).im / 2 := by
    have him : (ζ + π * τ / 2).im = ζ.im + π * τ.im / 2 := by simp [div_ofNat_im]
    have him' : (2 * τ).im = 2 * τ.im := by simp
    rw [him, him', abs_lt]
    constructor <;> linarith [(abs_lt.1 hζ).1, (abs_lt.1 hζ).2]
  have hs := ((hasSum_logDeriv_jacobiThetaFour_fourier hζ).mul_left I).sub
    ((hasSum_logDeriv_jacobiThetaFour_fourier hstrip).mul_left (2 * I))
  rw [← jacobiThetaThree_zero_sq_mul_jacobiDnTau_eq (jacobiThetaFour_ne_zero_of_abs_im_lt hζ)]
    at hs
  refine hs.congr_fun fun n ↦ ?_
  set x := cexp (π * I * τ * (n + 1)) with hx
  set y := cexp (2 * (n + 1) * ζ * I) with hy
  have e1 : cexp (π * I * τ * (2 * (n + 1))) = x ^ 2 := by
    rw [hx, ← exp_natCast_mul]; congr 1; push_cast; ring
  have e2 : cexp (π * I * τ) ^ (n + 1) = x := by
    rw [hx, ← exp_natCast_mul]; congr 1; push_cast; ring
  have e3 : cexp (π * I * (2 * τ)) ^ (n + 1) = x ^ 2 := by
    rw [hx, ← exp_natCast_mul, ← exp_natCast_mul]; congr 1; push_cast; ring
  have e4 : cexp (2 * (n + 1) * (ζ + π * τ / 2) * I) = y * x := by
    rw [hx, hy, ← exp_add]; congr 1; ring
  -- `|qⁿ⁺¹| < 1`, so the denominators do not vanish
  have hx1 : ‖x ^ 2‖ < 1 := by
    rw [← e2, norm_pow, norm_pow]
    have hq : ‖cexp (π * I * τ)‖ < 1 := by
      rw [norm_exp, Real.exp_lt_one_iff]
      simpa using mul_pos Real.pi_pos hτ
    exact pow_lt_one₀ (by positivity) (pow_lt_one₀ (norm_nonneg _) hq n.succ_ne_zero) two_ne_zero
  have h1 : 1 - x ^ 2 ≠ 0 := fun h ↦ by simp [← sub_eq_zero.1 h] at hx1
  have h2 : 1 + x ^ 2 ≠ 0 := fun h ↦ by simp [eq_neg_of_add_eq_zero_right h] at hx1
  rw [show 2 * n + 2 = (n + 1) * 2 by ring, pow_mul, pow_mul, e1, e2, e3, cos, sin, sin,
    neg_mul, neg_mul, exp_neg, exp_neg, e4, ← hy, add_comm y, ← pow_mul]
  exact dn_term_aux h1 h2

/-- **The Fourier series of `sn`, `cn` and `dn`** (DLMF 22.11.1–22.11.3). With `K = K(τ)`,
`k = k(τ)`, `q^a = e^{iπτa}` and `u = θ₃²(0|τ) ζ = 2Kζ/π`, for `|Im ζ| < π Im τ / 2`:

* `sn(u|τ) = (2π/(Kk)) ∑_{n ≥ 0} q^{n+1/2} sin((2n+1)ζ) / (1 - q^{2n+1})`,
* `cn(u|τ) = (2π/(Kk)) ∑_{n ≥ 0} q^{n+1/2} cos((2n+1)ζ) / (1 + q^{2n+1})`,
* `dn(u|τ) - π/(2K) = (2π/K) ∑_{n ≥ 0} q^{n+1} cos(2(n+1)ζ) / (1 + q^{2(n+1)})`. -/
theorem hasSum_jacobiSnTau_fourier (hζ : |ζ.im| < π * τ.im / 2) :
    let K := jacobiK τ
    let k := thetaModulus τ
    let u := jacobiThetaThree 0 τ ^ 2 * ζ
    HasSum (fun n : ℕ ↦ 2 * π / (K * k) * cexp (π * I * τ * (n + 1 / 2)) *
        sin ((2 * n + 1) * ζ) / (1 - cexp (π * I * τ * (2 * n + 1)))) (jacobiSnTau τ u) ∧
    HasSum (fun n : ℕ ↦ 2 * π / (K * k) * cexp (π * I * τ * (n + 1 / 2)) *
        cos ((2 * n + 1) * ζ) / (1 + cexp (π * I * τ * (2 * n + 1)))) (jacobiCnTau τ u) ∧
    HasSum (fun n : ℕ ↦ 2 * π / K * cexp (π * I * τ * (n + 1)) *
        cos (2 * (n + 1) * ζ) / (1 + cexp (π * I * τ * (2 * (n + 1)))))
      (jacobiDnTau τ u - π / (2 * K)) := by
  intro K k u
  have hτ : 0 < τ.im := pos_of_mul_pos_right (by linarith [abs_nonneg ζ.im]) Real.pi_pos.le
  have h2 := jacobiThetaTwo_zero_ne_zero hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hKk : 2 * π / (K * k) = 4 / jacobiThetaTwo 0 τ ^ 2 := by
    simp only [K, k, jacobiK_def, thetaModulus_def]
    field_simp
    norm_num
  have hK : 2 * π / K = 4 / jacobiThetaThree 0 τ ^ 2 := by
    simp only [K, jacobiK_def]
    field_simp
    norm_num
  have hK' : π / (2 * K) = 1 / jacobiThetaThree 0 τ ^ 2 := by
    simp only [K, jacobiK_def]
    field_simp
  rw [hKk, hK, hK']
  refine ⟨?_, ?_, ?_⟩
  · have h := (hasSum_mul_jacobiSnTau hζ).div_const (jacobiThetaTwo 0 τ ^ 2)
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 h2)] at h
    exact h.congr_fun fun n ↦ by ring
  · have h := (hasSum_mul_jacobiCnTau hζ).div_const (jacobiThetaTwo 0 τ ^ 2)
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 h2)] at h
    exact h.congr_fun fun n ↦ by ring
  · have h := (hasSum_mul_jacobiDnTau hζ).div_const (jacobiThetaThree 0 τ ^ 2)
    rw [sub_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 h3)] at h
    exact h.congr_fun fun n ↦ by ring

end TauCeti
