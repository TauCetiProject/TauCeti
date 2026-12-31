/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.LaplaceTransform.Ray

/-!
# Laplace transforms of functions with a power bound in the right half-plane

Let `q` be holomorphic on the right half-plane with `‖q(u)‖ ≤ C |u| ^ p` there, `p > -1`. The direct
estimate of the Laplace transform `∫₀^∞ e^{-zt} q(t) dt` is
`C Γ(p + 1) (Re z) ^ (-(p + 1))`. This file replaces `Re z` by `|z|`: the path is rotated to the ray
`ph t = -ph z`, on which `z t = |z| |t|`.

## Main results

* `TauCeti.integral_cexp_neg_mul_smul_eq_rotate`: rotation of the path to the ray `ph t = -ph z`.
* `TauCeti.norm_integral_cexp_neg_mul_smul_le`: the bound `C Γ(p + 1) |z| ^ (-(p + 1))`.

## References

* [NIST Digital Library of Mathematical Functions](https://dlmf.nist.gov), §2.4(i), for the rotation
  of the path.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q : ℂ → E} {C p : ℝ} {z : ℂ}

/-- **Rotation of the path of a Laplace integral.** For `q` holomorphic on the right half-plane with
`‖q(u)‖ ≤ C |u| ^ p`, `p > -1`, and `Re z > 0`, the Laplace integral `∫₀^∞ e^{-zt} q(t) dt` is the
integral over the ray `ph t = -ph z`, on which the exponential is `e^{-|z| r}`. -/
theorem integral_cexp_neg_mul_smul_eq_rotate (hp : -1 < p)
    (hq : DifferentiableOn ℂ q {u | 0 < u.re}) (hC : ∀ u : ℂ, 0 < u.re → ‖q u‖ ≤ C * ‖u‖ ^ p)
    (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) • q t =
      cexp ((-z.arg : ℝ) * I) • ∫ r in Ioi (0 : ℝ),
        cexp (-(‖z‖ * r)) • q (r * cexp ((-z.arg : ℝ) * I)) := by
  have harg := abs_arg_lt_pi_div_two_iff.2 (.inl hz)
  have hlog : cexp (log z) = z := exp_log (ne_zero_of_re_pos hz)
  have hrot : cexp (log z + (-z.arg : ℝ) * I) = ‖z‖ := by
    rw [Complex.exp_add, hlog, ← norm_mul_exp_arg_mul_I z, mul_assoc, ← Complex.exp_add]
    simp
  have hre {u : ℂ} (h₀ : u ≠ 0) (h₁ : -(π / 2) < u.arg) (h₂ : u.arg < π / 2) : 0 < u.re :=
    (abs_arg_lt_pi_div_two_iff.1 (abs_lt.2 ⟨h₁, h₂⟩)).resolve_right h₀
  -- A power is dominated by `e^{σ |u|}` with `σ = Re z / 2`.
  have hexp := ((isLittleO_rpow_exp_pos_mul_atTop p (half_pos hz)).isBigO.comp_tendsto
    (tendsto_norm_cobounded_atTop (E := ℂ))).const_mul_left C
  have h := eqOn_rayLaplace (q := q) (α₁ := -(π / 2)) (α₂ := π / 2) (σ := z.re / 2) (a := p + 1)
    (θ := 0) (θ' := -z.arg) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (hq.mono fun u hu ↦ hre hu.1 hu.2.1 hu.2.2) (by linarith)
    (fun δ hδ ↦ .of_bound C (eventually_mem_nhdsWithin.mono fun u hu ↦ by
      rw [add_sub_cancel_right, Real.norm_of_nonneg (by positivity)]
      exact hC u (hre hu.1 (by linarith [hu.2.1]) (by linarith [hu.2.2]))))
    (fun δ hδ ↦ (Asymptotics.IsBigO.of_bound 1 (eventually_inf_principal.2
      ((Bornology.eventually_ne_cobounded 0).mono fun u hu₀ hu ↦ by
        rw [one_mul]
        exact (hC u (hre hu₀ (by linarith [hu.1]) (by linarith [hu.2]))).trans
          (Real.le_norm_self _)))).trans (hexp.mono inf_le_left))
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [(abs_lt.1 harg).2], by linarith [(abs_lt.1 harg).1]⟩ (x := log z)
    ⟨by
      rw [mem_rayLaplaceDomain, ofReal_zero, zero_mul, add_zero, add_zero, log_im, hlog]
      exact ⟨harg, half_lt_self hz⟩, by
      rw [mem_rayLaplaceDomain, log_im, hrot, ofReal_re, add_neg_cancel, abs_zero]
      exact ⟨Real.pi_div_two_pos, (half_lt_self hz).trans_le (re_le_norm z)⟩⟩
  rwa [rayLaplace_zero_angle, rayLaplace_def, hrot, hlog] at h

/-- **A bound for a Laplace transform in the right half-plane.** For `q` holomorphic on the right
half-plane with `‖q(u)‖ ≤ C |u| ^ p`, `p > -1`, the Laplace transform is at most
`C Γ(p + 1) |z| ^ (-(p + 1))` for `Re z > 0`. -/
theorem norm_integral_cexp_neg_mul_smul_le (hp : -1 < p)
    (hq : DifferentiableOn ℂ q {u | 0 < u.re}) (hC : ∀ u : ℂ, 0 < u.re → ‖q u‖ ≤ C * ‖u‖ ^ p)
    (hz : 0 < z.re) :
    ‖∫ t in Ioi (0 : ℝ), cexp (-(z * t)) • q t‖ ≤ C * Real.Gamma (p + 1) * ‖z‖ ^ (-(p + 1)) := by
  have hp' : 0 < p + 1 := by linarith
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 (ne_zero_of_re_pos hz)
  have hθ : 0 < (cexp ((-z.arg : ℝ) * I)).re := by
    have harg := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl hz))
    rw [exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi hp' hzn
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ (p + 1 - 1) * Real.exp (-(‖z‖ * r))) (Ioi 0) :=
    .of_integral_ne_zero (by rw [hval]; have := Real.Gamma_pos_of_pos hp'; positivity)
  rw [integral_cexp_neg_mul_smul_eq_rotate hp hq hC hz, norm_smul, norm_exp_ofReal_mul_I, one_mul]
  refine (norm_integral_le_of_norm_le (hint.const_mul C)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r (hr : 0 < r) ↦ ?_))).trans_eq ?_
  · have h := hC (r * cexp ((-z.arg : ℝ) * I)) (by rw [re_ofReal_mul]; positivity)
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le] at h
    have hexp : (-(‖z‖ * r : ℂ)).re = -(‖z‖ * r) := by simp
    rw [norm_smul, norm_exp, hexp, add_sub_cancel_right, ← mul_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  · rw [integral_const_mul, hval, one_div, Real.inv_rpow hzn.le, ← Real.rpow_neg hzn.le,
      mul_comm (‖z‖ ^ _), mul_assoc]

end TauCeti
