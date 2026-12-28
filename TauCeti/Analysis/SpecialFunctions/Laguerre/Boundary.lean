/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Laguerre.Rodrigues
import TauCeti.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Polynomial

/-!
# Boundary terms in the Laguerre Rodrigues formula

Integrating the Rodrigues formula for `Lₙ^{(α)}` (DLMF 18.5.5, Table 18.5.1) against a
polynomial by parts gives boundary terms involving derivatives of `exp (-t) * t ^ (n + α)`.
By `Polynomial.iteratedDeriv_exp_neg_mul_rpow_eq_mul_eval_laguerre`, the derivative of
order `j` is a polynomial times `exp (-t) * t ^ (n + α - j)`.

At zero the exponent is positive for `α > -1` and `j < n`. At infinity the exponential
absorbs both the real power and any additional polynomial factor, with no restriction on
the order of differentiation or the parameter.
-/

public section

open Filter Real Topology

namespace Polynomial

/-- For `α > -1`, each derivative of order `j < n` of the Laguerre Rodrigues weight
`exp (-t) * t ^ (n + α)` tends to zero as `t → 0⁺`. -/
theorem tendsto_nhdsGT_zero_iteratedDeriv_laguerreWeight {α : ℝ} (hα : -1 < α) {j n : ℕ}
    (hj : j < n) :
    Tendsto (iteratedDeriv j (fun t : ℝ => exp (-t) * t ^ ((n : ℝ) + α))) (𝓝[>] 0) (𝓝 0) := by
  have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hpos : 0 < (n : ℝ) + α - j := by linarith
  have hw := (continuous_exp.comp continuous_neg).mul (continuous_rpow_const hpos.le)
  have hp := (laguerre ((n : ℝ) + α - j) j).continuous
  have h := ((hw.const_mul (j.factorial : ℝ)).mul hp).tendsto 0
  simp only [Pi.mul_apply, zero_rpow hpos.ne', mul_zero, zero_mul] at h
  exact (h.mono_left nhdsWithin_le_nhds).congr fun t =>
    (iteratedDeriv_exp_neg_mul_rpow_eq_mul_eval_laguerre _ j (Or.inr (sub_pos.mp hpos).le)).symm

/-- Every derivative of the Laguerre Rodrigues weight tends to zero at infinity even
after multiplication by an arbitrary polynomial. -/
theorem tendsto_atTop_eval_mul_iteratedDeriv_laguerreWeight (q : ℝ[X]) (α : ℝ) (j n : ℕ) :
    Tendsto (fun t : ℝ => q.eval t *
      iteratedDeriv j (fun t : ℝ => exp (-t) * t ^ ((n : ℝ) + α)) t) atTop (𝓝 0) := by
  -- Give half the exponential decay to the polynomial and half to the real power.
  have hp := (q * laguerre ((n : ℝ) + α - j) j).tendsto_eval_mul_exp_neg_mul_atTop
    (half_pos one_pos)
  have hr := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n : ℝ) + α - j) _ (half_pos one_pos)
  have h := (hp.mul hr).const_mul (j.factorial : ℝ)
  rw [mul_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have he : exp (-t) = exp (-(1 / 2) * t) * exp (-(1 / 2) * t) := by
    rw [← exp_add]
    congr 1
    ring
  rw [iteratedDeriv_exp_neg_mul_rpow_eq_mul_eval_laguerre _ j (Or.inl ht.ne'), eval_mul, he]
  ac_rfl

end Polynomial
