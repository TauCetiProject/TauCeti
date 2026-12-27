/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Real and complex powers of hyperbolic functions

For real `t`, `1 ± tanh t = exp (± t) / cosh t` is positive (`Real.one_add_tanh`,
`Real.one_sub_tanh`), so its complex powers are computed through the real logarithm:
`(1 ± tanh t) ^ q = (cosh t) ^ (-q) e^{± q t}`, with `(cosh t) ^ (-q)` written as
`exp (-(q * log (cosh t)))`. These powers appear when closed forms of Gauss functions at
`z = tanh t`, such as DLMF 15.4.7 and 15.4.9, are rewritten in terms of `cosh t` and `e^{± t}`.

The file also gives the derivative of `(2 cosh s)^σ` and the first and second derivatives of
`(2 cosh s)^σ K w(cosh⁻² s)`, assuming respectively complex differentiability and analyticity
of `w` at `cosh⁻² s`. These formulas support changes of variable in hypergeometric equations.

For real powers, it bounds the change of `cosh (dist x z) ^ σ` when the point `x` of a pseudometric
space moves.

For `0 ≤ x`, the principal power `((cosh x + 1) / (cosh x - 1)) ^ (-s / 2)` is the principal
power `tanh (x / 2) ^ s`, the prefactor of an associated Legendre function of `cosh x`.

## Main results

* `Complex.one_add_ofReal_tanh_cpow`:
  `(1 + tanh t) ^ q = exp (-(q * log (cosh t))) * exp (q * t)`.
* `Complex.one_sub_ofReal_tanh_cpow`:
  `(1 - tanh t) ^ q = exp (-(q * log (cosh t))) * exp (-(q * t))`.
* `Complex.hasDerivAt_ofReal_two_mul_cosh_cpow`: the derivative of `(2 cosh s)^σ`.
* `Complex.hasDerivAt_cpow_mul_comp_inv_ofReal_cosh_sq` and
  `Complex.deriv_deriv_cpow_mul_comp_inv_ofReal_cosh_sq`: the first and second derivatives of
  `(2 cosh s)^σ K w(cosh⁻² s)` under pointwise regularity assumptions on `w`.
* `Real.cosh_dist_rpow_le_exp_mul_cosh_dist_rpow`:
  `cosh (dist x z) ^ σ ≤ exp (|σ| * dist x y) * cosh (dist y z) ^ σ` for every real `σ`.
* `Real.cosh_add_one_div_cosh_sub_one_cpow`: for `0 ≤ x`,
  `((cosh x + 1) / (cosh x - 1)) ^ (-s / 2) = (sinh (x / 2) / cosh (x / 2)) ^ s`.
-/

public section

namespace Real

/-- In a pseudometric space, moving one of two points from `y` to `x` multiplies a real power
`cosh (dist · z) ^ σ` by at most `exp (|σ| * dist x y)`, whatever the sign of `σ`. -/
theorem cosh_dist_rpow_le_exp_mul_cosh_dist_rpow {X : Type*} [PseudoMetricSpace X] (x y z : X)
    (σ : ℝ) : cosh (dist x z) ^ σ ≤ exp (|σ| * dist x y) * cosh (dist y z) ^ σ := by
  have key (a b : X) {τ : ℝ} (hτ : 0 ≤ τ) :
      cosh (dist a z) ^ τ ≤ exp (τ * dist a b) * cosh (dist b z) ^ τ := by
    rw [mul_comm τ, exp_mul, ← mul_rpow (exp_pos _).le (cosh_pos _).le]
    exact rpow_le_rpow (cosh_pos _).le (cosh_dist_le_exp_dist_mul_cosh_dist a b z) hτ
  rcases le_total 0 σ with hσ | hσ
  · simpa only [abs_of_nonneg hσ] using key x y hσ
  · have h := key y x (neg_nonneg.2 hσ)
    rw [rpow_neg (cosh_pos _).le, rpow_neg (cosh_pos _).le, dist_comm y x, ← div_eq_mul_inv,
      inv_le_comm₀ (rpow_pos_of_pos (cosh_pos _) _)
        (div_pos (exp_pos _) (rpow_pos_of_pos (cosh_pos _) _)), inv_div,
      div_le_iff₀' (exp_pos _)] at h
    rwa [abs_of_nonpos hσ]

/-- For `0 ≤ x` and a complex exponent `s`, the principal power
`((cosh x + 1) / (cosh x - 1)) ^ (-s / 2)` is `(sinh (x / 2) / cosh (x / 2)) ^ s`, the
principal power of `tanh (x / 2) ≥ 0`. This is the prefactor of an associated Legendre function
of `cosh x`. -/
theorem cosh_add_one_div_cosh_sub_one_cpow {x : ℝ} (hx : 0 ≤ x) (s : ℂ) :
    ((((cosh x : ℝ) : ℂ) + 1) / (((cosh x : ℝ) : ℂ) - 1)) ^ (-s / 2) =
      (((sinh (x / 2) : ℝ) : ℂ) / ((cosh (x / 2) : ℝ) : ℂ)) ^ s := by
  have hy : 0 ≤ sinh (x / 2) / cosh (x / 2) :=
    div_nonneg (sinh_nonneg_iff.2 (by linarith)) (cosh_pos _).le
  -- the base is the nonnegative real `(tanh² (x / 2))⁻¹`
  have hbase : (((cosh x : ℝ) : ℂ) + 1) / (((cosh x : ℝ) : ℂ) - 1) =
      ((((sinh (x / 2) / cosh (x / 2)) ^ 2 : ℝ) : ℂ))⁻¹ := by
    exact_mod_cast congrArg ((↑) : ℝ → ℂ) (cosh_add_one_div_cosh_sub_one x)
  -- `tanh (x / 2) ≥ 0` has argument `0`, so `(tanh² (x / 2)) ^ (s / 2) = tanh (x / 2) ^ s`
  -- does not cross the principal branch cut
  have hpow : (((sinh (x / 2) / cosh (x / 2) : ℝ) : ℂ) ^ 2) ^ (s / 2) =
      ((sinh (x / 2) / cosh (x / 2) : ℝ) : ℂ) ^ s := by
    rw [TauCeti.ofReal_pow_cpow hy, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
  rw [hbase, Complex.inv_cpow_ofReal_nonneg (sq_nonneg _), ← Complex.cpow_neg, neg_div, neg_neg,
    Complex.ofReal_pow, hpow, Complex.ofReal_div]

end Real

namespace Complex

open scoped Real Topology

/-- A complex power of `1 + tanh t = exp t / cosh t` for real `t`:
`(1 + tanh t) ^ q = exp (-(q * log (cosh t))) * exp (q * t)`, that is, `(cosh t) ^ (-q) e^{qt}`. -/
theorem one_add_ofReal_tanh_cpow (q : ℂ) (t : ℝ) :
    (1 + (Real.tanh t : ℂ)) ^ q = exp (-(q * Real.log (Real.cosh t))) * exp (q * t) := by
  rw [← ofReal_one, ← ofReal_add, Real.one_add_tanh,
    cpow_def_of_ne_zero (ofReal_ne_zero.2 (by positivity)), ← ofReal_log (by positivity),
    Real.log_div (Real.exp_pos t).ne' (Real.cosh_pos t).ne', Real.log_exp, ← exp_add]
  congr 1
  push_cast
  ring

/-- A complex power of `1 - tanh t = exp (-t) / cosh t` for real `t`:
`(1 - tanh t) ^ q = exp (-(q * log (cosh t))) * exp (-(q * t))`, that is,
`(cosh t) ^ (-q) e^{-qt}`. -/
theorem one_sub_ofReal_tanh_cpow (q : ℂ) (t : ℝ) :
    (1 - (Real.tanh t : ℂ)) ^ q = exp (-(q * Real.log (Real.cosh t))) * exp (-(q * t)) := by
  have h := one_add_ofReal_tanh_cpow q (-t)
  rwa [Real.cosh_neg, Real.tanh_neg, ofReal_neg, ← sub_eq_add_neg, ofReal_neg, mul_neg] at h

/-- The derivative of the complex power `(2 cosh s)^σ` along the real axis: its logarithmic
derivative is `σ tanh s`. -/
theorem hasDerivAt_ofReal_two_mul_cosh_cpow (σ : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ((2 * Real.cosh s : ℝ) : ℂ) ^ σ)
      (((2 * Real.cosh s : ℝ) : ℂ) ^ σ * (σ * Real.tanh s)) s := by
  have hc : Complex.cosh s ≠ 0 := by
    rw [← ofReal_cosh]
    exact ofReal_ne_zero.mpr (Real.cosh_pos s).ne'
  have hslit : (2 : ℂ) * Complex.cosh s ∈ slitPlane := by
    rw [← ofReal_cosh, ← ofReal_ofNat, ← ofReal_mul]
    exact ofReal_mem_slitPlane.mpr (mul_pos two_pos (Real.cosh_pos s))
  have h := (((Complex.hasDerivAt_cosh s).const_mul (2 : ℂ)).cpow_const (c := σ) hslit).comp_ofReal
  push_cast
  refine h.congr_deriv ?_
  rw [sub_eq_add_neg σ, cpow_add _ _ (mul_ne_zero two_ne_zero hc), cpow_neg_one,
    tanh_eq_sinh_div_cosh]
  field_simp

/-- The first derivative of `s ↦ (2 cosh s)^σ K w(cosh⁻² s)`, for `w` complex differentiable
at `cosh⁻² s`. -/
theorem hasDerivAt_cpow_mul_comp_inv_ofReal_cosh_sq (σ K : ℂ) {w : ℂ → ℂ}
    {s : ℝ} (hw : DifferentiableAt ℂ w ((Real.cosh s : ℂ) ^ 2)⁻¹) :
    HasDerivAt (fun s : ℝ => ((2 * Real.cosh s : ℝ) : ℂ) ^ σ * (K * w ((Real.cosh s : ℂ) ^ 2)⁻¹))
      (K * (((2 * Real.cosh s : ℝ) : ℂ) ^ σ * (σ * Real.tanh s * w ((Real.cosh s : ℂ) ^ 2)⁻¹ -
        2 * ((Real.cosh s : ℂ) ^ 2)⁻¹ * Real.tanh s * deriv w ((Real.cosh s : ℂ) ^ 2)⁻¹))) s :=
  ((hasDerivAt_ofReal_two_mul_cosh_cpow σ s).mul
    ((hw.hasDerivAt.comp s (hasDerivAt_inv_ofReal_cosh_sq s)).const_mul K)).congr_deriv
    (by simp only [Function.comp_apply]; ring)

/-- The second derivative of `s ↦ (2 cosh s)^σ K w(cosh⁻² s)`, for `w` analytic at
`q = cosh⁻² t`, in terms of `T = tanh t` and `w`, `w'`, `w''` at `q`. -/
theorem deriv_deriv_cpow_mul_comp_inv_ofReal_cosh_sq (σ K : ℂ) {w : ℂ → ℂ}
    {t : ℝ} (hw : AnalyticAt ℂ w ((Real.cosh t : ℂ) ^ 2)⁻¹) :
    let q : ℂ := ((Real.cosh t : ℂ) ^ 2)⁻¹
    let T : ℂ := Real.tanh t
    deriv (deriv fun s : ℝ => ((2 * Real.cosh s : ℝ) : ℂ) ^ σ * (K * w ((Real.cosh s : ℂ) ^ 2)⁻¹))
      t = K * (((2 * Real.cosh t : ℝ) : ℂ) ^ σ * (σ * T * (σ * T * w q - 2 * q * T * deriv w q) +
        σ * q * w q - 2 * σ * q * T ^ 2 * deriv w q + 4 * q * T ^ 2 * deriv w q -
        2 * q ^ 2 * deriv w q + 4 * q ^ 2 * T ^ 2 * deriv^[2] w q)) := by
  intro q T
  set p : ℝ → ℂ := fun s => ((2 * Real.cosh s : ℝ) : ℂ) ^ σ
  set Q : ℝ → ℂ := fun s => ((Real.cosh s : ℂ) ^ 2)⁻¹
  set R : ℝ → ℂ := fun s => (Real.tanh s : ℂ)
  have hq (s : ℝ) : HasDerivAt Q (-2 * Q s * R s) s := hasDerivAt_inv_ofReal_cosh_sq s
  have hT : HasDerivAt R (Q t) t :=
    (Real.hasDerivAt_tanh t).ofReal_comp.congr_deriv (by simp only [Q]; push_cast; rw [one_div])
  have hwq : HasDerivAt (fun s => w (Q s)) (deriv w q * (-2 * q * T)) t :=
    hw.differentiableAt.hasDerivAt.comp t (hq t)
  have hw'q : HasDerivAt (fun s => deriv w (Q s)) (deriv^[2] w q * (-2 * q * T)) t := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact hw.deriv.differentiableAt.hasDerivAt.comp t (hq t)
  -- Near `t` the first derivative is `K p V` with `V = σ T w(Q) - 2 Q T w'(Q)`.
  have hd1 : deriv (fun s : ℝ => p s * (K * w (Q s))) =ᶠ[𝓝 t]
      fun s => K * (p s * (σ * R s * w (Q s) - 2 * Q s * R s * deriv w (Q s))) :=
    ((hq t).continuousAt.eventually hw.eventually_analyticAt).mono fun s hs =>
      (hasDerivAt_cpow_mul_comp_inv_ofReal_cosh_sq σ K hs.differentiableAt).deriv
  rw [hd1.deriv_eq]
  exact (((hasDerivAt_ofReal_two_mul_cosh_cpow σ t).mul ((((hT.const_mul σ).mul hwq).sub
    ((((hq t).const_mul 2).mul hT).mul hw'q)))).const_mul K).deriv.trans
    (by simp only [Pi.mul_apply, Pi.sub_apply, Q, R, q, T]; ring)

end Complex
