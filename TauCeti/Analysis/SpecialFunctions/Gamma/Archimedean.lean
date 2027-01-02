/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import TauCeti.Analysis.SpecialFunctions.Gamma.Log

/-!
# Zero locus, relations, regularity, norms, and integer values of the archimedean gamma factors

Deligne's archimedean factors are
$$\Gamma_{\mathbb{R}}(s) = \pi^{-s/2} \Gamma(s/2), \qquad
  \Gamma_{\mathbb{C}}(s) = 2 (2\pi)^{-s} \Gamma(s).$$
Mathlib uses total division for the gamma function, so `Gammaℝ` and `Gammaℂ` take the junk value
`0` at their poles `-2n` and `-n` (`n : ℕ`) and are nonzero everywhere else; in particular neither
vanishes off the real axis. Because their reciprocals are entire (`differentiable_Gammaℝ_inv` and
`differentiable_Gammaℂ_inv`), both factors are analytic wherever they are nonzero.

Since the bases `π` and `2π` are positive reals, their complex powers have norms `π ^ (-s.re / 2)`
and `(2π) ^ (-s.re)`. Taking norms and real logarithms separates those exponential prefactors from
`‖Γ(s / 2)‖` and `‖Γ(s)‖`, preparing the vertical-strip Stirling asymptotics of `Gammaℝ`,
`Gammaℂ`, and finite products of shifted factors.

## Main declarations

* `Complex.analyticAt_Gammaℝ_of_ne_zero`, `Complex.analyticAt_Gammaℂ_of_ne_zero`: both factors
  are analytic wherever they are nonzero.
* `TauCeti.analyticAt_inv_Gammaℝ_pow_mul_inv_Gammaℂ_pow`: every product of natural powers of the
  reciprocal archimedean factors is analytic everywhere.
* `Complex.Gammaℂ_eq_zero_iff`: total zeros of `Gammaℂ` occur at `-(n : ℂ)` (`n : ℕ`),
  complementing `Complex.Gammaℝ_eq_zero_iff`; this identifies the exceptional values in finite
  products of shifted gamma factors.
* `Complex.two_mul_Gammaℝ_two_mul`: twice the real factor at `2 * z` is `2 ^ z` times `Gammaℂ z`,
  everywhere on `ℂ` including at the poles where both totalized values vanish.
* `Complex.Gammaℂ_natCast_add_one`, `Complex.Gammaℝ_two_mul_natCast_add_two`: the values
  `Γ_ℂ(k + 1) = 2 k! / (2π) ^ (k + 1)` and `Γ_ℝ(2k + 2) = k! / π ^ (k + 1)`.
* `Complex.Gammaℂ_ne_zero_of_re_pos`, `Complex.Gammaℝ_ne_zero_of_im_ne_zero`,
  `Complex.Gammaℂ_ne_zero_of_im_ne_zero`: nonvanishing on the right half-plane and off the real
  axis.
* `Complex.Gammaℝ_one_sub_two_mul_natCast_ne_zero`: `Gammaℝ` does not vanish at the odd integers
  `1 - 2k`.
* `Complex.ne_neg_two_mul_of_Gammaℝ_ne_zero`, `Complex.Gammaℝ_add_two_ne_zero`: a point where
  `Gammaℝ` is nonzero is not a pole `-2n`, and `Gammaℝ` stays nonzero after a shift by two.
* `Complex.differentiableAt_Gammaℝ`, `Complex.differentiableAt_Gammaℂ`,
  `Complex.continuousAt_Gammaℝ`, `Complex.continuousAt_Gammaℂ`: regularity away from the poles.
* `TauCeti.Gammaℝ_eq_exp_logGamma_sub`: `Γℝ(s) = exp (log Γ(s/2) - (s/2) log π)` on the slit
  plane.
* `Complex.norm_Gammaℝ`, `Complex.norm_Gammaℝ_ofReal`, `Complex.norm_Gammaℂ`,
  `Complex.log_norm_Gammaℝ`, `Complex.log_norm_Gammaℂ`: norm and log-norm identities.
* `Complex.Gammaℝ_two_mul_natCast_add_one`, `Complex.Gammaℝ_neg_two_mul_natCast_sub_one`: the
  values `Γ_ℝ(2k + 1)` and, where `Gammaℝ` is regular, `Γ_ℝ(-2k - 1)`; like the values above,
  each is a rational multiple of a power of `π`.

## References

* P. Deligne, *Valeurs de fonctions L et périodes d'intégrales*, Proc. Symp. Pure Math. 33 (1979),
  Part 2, §5.3.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory* (2004), §5.1.
-/

public section

namespace Complex

/-- The reciprocal of the real archimedean gamma factor as a quotient. Both sides vanish
at the poles of `Gammaℝ`. -/
theorem pi_cpow_div_Gamma_eq_inv_Gammaℝ (s : ℂ) :
    (Real.pi : ℂ) ^ (s / 2) / Gamma (s / 2) = (Gammaℝ s)⁻¹ := by
  rw [Gammaℝ_def, neg_div, cpow_neg, mul_inv, inv_inv, div_eq_mul_inv]

/-- The real-place gamma factor is analytic wherever it is nonzero. -/
@[fun_prop]
theorem analyticAt_Gammaℝ_of_ne_zero {s : ℂ} (hs : Gammaℝ s ≠ 0) :
    AnalyticAt ℂ Gammaℝ s := by
  simpa only [Pi.inv_def, inv_inv] using
    (differentiable_Gammaℝ_inv.analyticAt s).inv (inv_ne_zero hs)

/-- The complex-place gamma factor is analytic wherever it is nonzero. -/
@[fun_prop]
theorem analyticAt_Gammaℂ_of_ne_zero {s : ℂ} (hs : Gammaℂ s ≠ 0) :
    AnalyticAt ℂ Gammaℂ s := by
  simpa only [Pi.inv_def, inv_inv] using
    (differentiable_Gammaℂ_inv.analyticAt s).inv (inv_ne_zero hs)

/-- The total zero values of the complex archimedean factor occur at the nonpositive integers. -/
theorem Gammaℂ_eq_zero_iff (z : ℂ) : Gammaℂ z = 0 ↔ ∃ n : ℕ, z = -(n : ℂ) := by
  simp [Gammaℂ_def, Real.pi_ne_zero, Gamma_eq_zero_iff]

/-- Twice the real archimedean factor at `2 * z` is `2 ^ z` times the complex archimedean factor
at `z`, including at the nonpositive integers where both sides vanish. -/
theorem two_mul_Gammaℝ_two_mul (z : ℂ) : 2 * Gammaℝ (2 * z) = 2 ^ z * Gammaℂ z := by
  have h2π : ((2 : ℂ) * Real.pi) ^ (-z) = (2 : ℂ) ^ (-z) * (Real.pi : ℂ) ^ (-z) := by
    simpa using ofReal_mul_cpow zero_le_two (Real.pi : ℂ) (-z)
  have h2 : (2 : ℂ) ^ z * (2 : ℂ) ^ (-z) = 1 := by
    rw [← cpow_add _ _ two_ne_zero, add_neg_cancel, cpow_zero]
  rw [Gammaℝ_def, Gammaℂ_def, neg_div, mul_div_cancel_left₀ _ two_ne_zero, h2π]
  linear_combination 2 * (Real.pi : ℂ) ^ (-z) * Gamma z * h2.symm

/-- The complex archimedean factor at a positive integer: `Γ_ℂ(k + 1) = 2 k! / (2π) ^ (k + 1)`. -/
theorem Gammaℂ_natCast_add_one (k : ℕ) :
    Gammaℂ (k + 1) = 2 * k.factorial / (2 * Real.pi) ^ (k + 1) := by
  rw [Gammaℂ_def, Gamma_nat_eq_factorial,
    show -((k : ℂ) + 1) = -((k + 1 : ℕ) : ℂ) by push_cast; ring, cpow_neg, cpow_natCast]
  ring

/-- The real archimedean factor at a positive even integer: `Γ_ℝ(2k + 2) = k! / π ^ (k + 1)`. -/
theorem Gammaℝ_two_mul_natCast_add_two (k : ℕ) :
    Gammaℝ (2 * k + 2) = k.factorial / Real.pi ^ (k + 1) := by
  rw [Gammaℝ_def, show (2 * (k : ℂ) + 2) / 2 = k + 1 by ring, Gamma_nat_eq_factorial,
    show -(2 * (k : ℂ) + 2) / 2 = -((k + 1 : ℕ) : ℂ) by push_cast; ring, cpow_neg, cpow_natCast]
  ring

/-- Deligne's complex archimedean factor `Gammaℂ` is nonzero on the open right half-plane. -/
theorem Gammaℂ_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (by simp [Real.pi_ne_zero]))
    (Gamma_ne_zero_of_re_pos hs)

/-- Deligne's real archimedean factor `Gammaℝ` does not vanish off the real axis. -/
theorem Gammaℝ_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : Gammaℝ z ≠ 0 := by
  rw [Ne, Gammaℝ_eq_zero_iff]
  rintro ⟨n, hn⟩
  exact hz (by simp [hn])

/-- `Gammaℝ` does not vanish at the odd integers `1 - 2k`, which are not among its poles. -/
theorem Gammaℝ_one_sub_two_mul_natCast_ne_zero (k : ℕ) : Gammaℝ (1 - 2 * k) ≠ 0 := by
  rw [Ne, Gammaℝ_eq_zero_iff]
  rintro ⟨j, hj⟩
  have h := congrArg re hj
  simp only [sub_re, one_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
    sub_zero, neg_re] at h
  have hreal : (1 : ℝ) = 2 * (k - j) := by linarith
  have hint : (1 : ℤ) = 2 * ((k : ℤ) - j) := by exact_mod_cast hreal
  omega

/-- A point where `Gammaℝ` is nonzero is not one of its poles `-2n` (`n : ℕ`). -/
theorem ne_neg_two_mul_of_Gammaℝ_ne_zero {s : ℂ} (hs : Gammaℝ s ≠ 0) :
    ∀ n : ℕ, s ≠ -(2 * n) := by
  simpa only [Ne, Gammaℝ_eq_zero_iff, not_exists] using hs

/-- If `Gammaℝ` is nonzero at `s`, it is nonzero at `s + 2`. -/
theorem Gammaℝ_add_two_ne_zero {s : ℂ} (hs : Gammaℝ s ≠ 0) : Gammaℝ (s + 2) ≠ 0 := by
  rw [Ne, Gammaℝ_eq_zero_iff]
  rintro ⟨n, hn⟩
  exact ne_neg_two_mul_of_Gammaℝ_ne_zero hs (n + 1) (by push_cast; linear_combination hn)

/-- Deligne's complex archimedean factor `Gammaℂ` does not vanish off the real axis. -/
theorem Gammaℂ_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : Gammaℂ z ≠ 0 := by
  rw [Ne, Gammaℂ_eq_zero_iff]
  rintro ⟨n, hn⟩
  exact hz (by simp [hn])

/-- `Gammaℝ` is complex-differentiable wherever its total value is nonzero. -/
@[fun_prop]
theorem differentiableAt_Gammaℝ {z : ℂ} (hz : Gammaℝ z ≠ 0) : DifferentiableAt ℂ Gammaℝ z := by
  simpa only [inv_inv] using (differentiable_Gammaℝ_inv z).fun_inv (inv_ne_zero hz)

/-- `Gammaℂ` is complex-differentiable wherever its total value is nonzero. -/
@[fun_prop]
theorem differentiableAt_Gammaℂ {z : ℂ} (hz : Gammaℂ z ≠ 0) : DifferentiableAt ℂ Gammaℂ z := by
  simpa only [inv_inv] using (differentiable_Gammaℂ_inv z).fun_inv (inv_ne_zero hz)

/-- `Gammaℝ` is continuous wherever its total value is nonzero. -/
@[fun_prop]
theorem continuousAt_Gammaℝ {z : ℂ} (hz : Gammaℝ z ≠ 0) : ContinuousAt Gammaℝ z :=
  (differentiableAt_Gammaℝ hz).continuousAt

/-- `Gammaℂ` is continuous wherever its total value is nonzero. -/
@[fun_prop]
theorem continuousAt_Gammaℂ {z : ℂ} (hz : Gammaℂ z ≠ 0) : ContinuousAt Gammaℂ z :=
  (differentiableAt_Gammaℂ hz).continuousAt

/-- Norm of Deligne's real archimedean factor: `‖Γ_ℝ(z)‖ = π ^ (-z.re / 2) ‖Γ(z / 2)‖`, including
at the poles where both sides are zero. -/
theorem norm_Gammaℝ (z : ℂ) : ‖Gammaℝ z‖ = Real.pi ^ (-z.re / 2) * ‖Gamma (z / 2)‖ := by
  rw [Gammaℝ_def, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  simp [neg_div]

/-- The norm of the real gamma factor at a nonnegative real argument `x`. -/
theorem norm_Gammaℝ_ofReal {x : ℝ} (hx : 0 ≤ x) :
    ‖Gammaℝ (x : ℂ)‖ = Real.pi ^ (-x / 2) * Real.Gamma (x / 2) := by
  rw [norm_Gammaℝ, ofReal_re, ← ofReal_ofNat, ← ofReal_div, Gamma_ofReal, norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.Gamma_nonneg_of_nonneg (by positivity))]

/-- Norm of Deligne's complex archimedean factor: `‖Γ_ℂ(z)‖ = 2 (2π) ^ (-z.re) ‖Γ(z)‖`, including
at the poles where both sides are zero. -/
theorem norm_Gammaℂ (z : ℂ) : ‖Gammaℂ z‖ = 2 * (2 * Real.pi) ^ (-z.re) * ‖Gamma z‖ := by
  have h2pi : (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [Gammaℂ_def, h2pi, norm_mul, norm_mul, norm_ofNat,
    norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]

/-- Logarithm of the norm of `Gammaℝ` away from its poles:
`log ‖Γ_ℝ(z)‖ = -(z.re / 2) log π + log ‖Γ(z / 2)‖`. -/
theorem log_norm_Gammaℝ {z : ℂ} (hz : Gammaℝ z ≠ 0) :
    Real.log ‖Gammaℝ z‖ = -(z.re / 2) * Real.log Real.pi + Real.log ‖Gamma (z / 2)‖ := by
  have hpow : 0 < Real.pi ^ (-z.re / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hΓ : ‖Gamma (z / 2)‖ ≠ 0 := by
    intro h0
    apply hz
    rw [← norm_eq_zero, norm_Gammaℝ, h0, mul_zero]
  rw [norm_Gammaℝ, Real.log_mul hpow.ne' hΓ, Real.log_rpow Real.pi_pos, neg_div]

/-- Logarithm of the norm of `Gammaℂ` away from its poles:
`log ‖Γ_ℂ(z)‖ = log 2 - z.re log (2π) + log ‖Γ(z)‖`. -/
theorem log_norm_Gammaℂ {z : ℂ} (hz : Gammaℂ z ≠ 0) :
    Real.log ‖Gammaℂ z‖ =
      Real.log 2 - z.re * Real.log (2 * Real.pi) + Real.log ‖Gamma z‖ := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hpow : 0 < (2 * Real.pi) ^ (-z.re) := Real.rpow_pos_of_pos h2pi _
  have hΓ : ‖Gamma z‖ ≠ 0 := by
    intro h0
    apply hz
    rw [← norm_eq_zero, norm_Gammaℂ, h0, mul_zero]
  rw [norm_Gammaℂ, Real.log_mul (by positivity) hΓ, Real.log_mul two_ne_zero hpow.ne',
    Real.log_rpow h2pi]
  ring

section IntegerValues

open scoped Nat

/-- The real archimedean factor at a positive odd integer:
`Γ_ℝ(2k + 1) = (2k)! / (4 ^ k k! π ^ k)`. -/
theorem Gammaℝ_two_mul_natCast_add_one (k : ℕ) :
    Gammaℝ (2 * k + 1) = (2 * k)! / (4 ^ k * k ! * Real.pi ^ k) := by
  -- Legendre duplication `Γ_ℝ(s) Γ_ℝ(s + 1) = Γ_ℂ(s)` at `s = 2k + 1`, and the two values above
  have h := Gammaℝ_mul_Gammaℝ_add_one (2 * k + 1)
  rw [show 2 * (k : ℂ) + 1 + 1 = 2 * k + 2 by ring, Gammaℝ_two_mul_natCast_add_two,
    show 2 * (k : ℂ) + 1 = ((2 * k : ℕ) : ℂ) + 1 by push_cast; ring, Gammaℂ_natCast_add_one] at h
  rw [show 2 * (k : ℂ) + 1 = ((2 * k : ℕ) : ℂ) + 1 by push_cast; ring]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hk : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have h4 : (4 : ℂ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  rw [eq_div_iff (by simp [hπ, hk]), h4]
  field_simp at h
  refine mul_left_cancel₀ (by simp [hπ] : (2 * Real.pi ^ (k + 1) : ℂ) ≠ 0) ?_
  linear_combination h

/-- The real archimedean factor at a negative odd integer, where it is regular:
`Γ_ℝ(-2k - 1) = (-1) ^ (k + 1) 4 ^ (k + 1) (k + 1)! π ^ (k + 1) / (2k + 2)!`. -/
theorem Gammaℝ_neg_two_mul_natCast_sub_one (k : ℕ) :
    Gammaℝ (-(2 * k) - 1) =
      (-1) ^ (k + 1) * 4 ^ (k + 1) * (k + 1)! * Real.pi ^ (k + 1) / (2 * k + 2)! := by
  -- the reflection formula `Γ_ℝ(1 - s) Γ_ℝ(1 + s) = 1 / cos (π s / 2)` at `s = 2k + 2`
  have h := Gammaℝ_one_sub_mul_Gammaℝ_one_add (2 * k + 2)
  have hΓ : Gammaℝ (1 + (2 * k + 2)) =
      (2 * k + 2)! / (4 ^ (k + 1) * (k + 1)! * Real.pi ^ (k + 1)) := by
    convert Gammaℝ_two_mul_natCast_add_one (k + 1) using 2
    push_cast; ring
  have hcos : (cos (Real.pi * (2 * k + 2) / 2))⁻¹ = (-1) ^ (k + 1) := by
    convert congrArg (fun x : ℝ ↦ (x : ℂ)⁻¹) (Real.cos_nat_mul_pi (k + 1)) using 1
    · push_cast; ring_nf
    · simp [← inv_pow]
  rw [show 1 - (2 * (k : ℂ) + 2) = -(2 * k) - 1 by ring, hΓ, hcos] at h
  field_simp [Nat.factorial_ne_zero] at h ⊢
  linear_combination h

/-- A factorial lower bound for an archimedean product along the even integers.
Each real or complex factor contributes at least one copy of `n!`. -/
theorem factorial_pow_div_pow_le_norm_Gammaℝ_mul_Gammaℂ (r c n : ℕ) :
    (n ! : ℝ) ^ (r + c) / (Real.pi ^ r * ((2 * Real.pi) ^ 2) ^ c) ^
      (n + 1) ≤ ‖Gammaℝ (2 * n + 2)‖ ^ r *
        ‖Gammaℂ (2 * n + 2)‖ ^ c := by
  have hr : (n ! : ℝ) / Real.pi ^ (n + 1) = ‖Gammaℝ (2 * n + 2)‖ := by
    simp [Gammaℝ_two_mul_natCast_add_two, abs_of_pos Real.pi_pos]
  have hc : (n ! : ℝ) / ((2 * Real.pi) ^ 2) ^ (n + 1) ≤ ‖Gammaℂ (2 * n + 2)‖ := by
    rw [show (2 * n + 2 : ℂ) = ((2 * n + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
      Gammaℂ_natCast_add_one, ← pow_mul,
      show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [norm_div, norm_mul, norm_pow, norm_ofNat, norm_natCast, norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have h : (n ! : ℝ) ≤ ((2 * n + 1) ! : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : n ≤ 2 * n + 1)
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n.factorial])
      (by positivity)
  rw [pow_add, mul_pow, pow_right_comm Real.pi, pow_right_comm ((2 * Real.pi) ^ 2),
    ← div_mul_div_comm, ← div_pow, ← div_pow, hr]
  gcongr

end IntegerValues

end Complex

namespace TauCeti

/-- Products of natural powers of the reciprocal archimedean gamma factors are entire. -/
theorem analyticAt_inv_Gammaℝ_pow_mul_inv_Gammaℂ_pow (r₁ r₂ : ℕ) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (Complex.Gammaℝ z)⁻¹ ^ r₁ * (Complex.Gammaℂ z)⁻¹ ^ r₂) s :=
  ((Complex.differentiable_Gammaℝ_inv.analyticAt s).pow r₁).mul
    ((Complex.differentiable_Gammaℂ_inv.analyticAt s).pow r₂)

open Complex
open scoped Real

/-- On the slit plane, `Γℝ(s) = exp (log Γ(s/2) - (s/2) log π)`, with the branch
`TauCeti.logGamma` of `log Γ`. -/
theorem Gammaℝ_eq_exp_logGamma_sub {s : ℂ} (hs : s ∈ slitPlane) :
    Gammaℝ s = exp (logGamma (s / 2) - s / 2 * Real.log π) := by
  have hhalf : s / 2 ∈ slitPlane := by simpa [mem_slitPlane_iff] using hs
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  symm
  rw [exp_sub, exp_logGamma hhalf, Gammaℝ_def, cpow_def_of_ne_zero hπ,
    ← ofReal_log Real.pi_pos.le, div_eq_mul_inv, ← exp_neg]
  ring_nf

end TauCeti
