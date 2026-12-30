/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Generalized.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Inequalities.Upper
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Algebra.QuadraticDiscriminant
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# The generalized exponential integral: inequalities

For real `p` and `x > 0`, `E_p(x) = ∫₁^∞ e^{−xt} t^{−p} dt` is real and positive, strictly
decreasing in `p`, and satisfies the strict log-convexity inequality for unit steps in `p`.
With the recurrence `p E_{p+1}(x) + x E_p(x) = e^{−x}`
these give the inequalities DLMF 8.19.19–8.19.22, stated here for real orders (DLMF states them
for `p = n ∈ {1, 2, …}`):
* `(p − 1)/p · E_p(x) < E_{p+1}(x) < E_p(x)` for `p ≥ 0` (8.19.19; at `p = 0` the left side is
  the junk value `0`);
* `E_p(x)² < E_{p−1}(x) E_{p+1}(x)` (8.19.20);
* `1/(x + p) < e^x E_p(x)` for `p > 0`, and `e^x E_p(x) < 1/(x + p − 1)` for `x + p > 1`
  (8.19.21, where DLMF has `≤` on the right; the upper bound is stated for every real `x`, the
  left side being the junk value `0` for `x ≤ 0`);
* `x ↦ E_p(x)/E_{p−1}(x)` has positive derivative on `(0, ∞)` (8.19.22).

## Main results

* `TauCeti.re_expIntegralE_ofReal_pos`, `TauCeti.re_expIntegralE_ofReal_lt_of_lt`: positivity and
  strict decrease in the order.
* `TauCeti.re_expIntegralE_ofReal_bounds`: DLMF 8.19.19.
* `TauCeti.re_expIntegralE_ofReal_quadratic_pos`, `TauCeti.sq_re_expIntegralE_ofReal_lt`:
  positivity of `α² E_{p−1}(x) − 2α E_p(x) + E_{p+1}(x)`, and DLMF 8.19.20.
* `TauCeti.one_div_add_lt_exp_mul_re_expIntegralE_ofReal`,
  `TauCeti.exp_mul_re_expIntegralE_ofReal_lt_one_div`: DLMF 8.19.21, and
  `TauCeti.add_sub_one_mul_re_expIntegralE_ofReal_lt`: `(x + p − 1) E_p(x) < e^{−x}` for every
  real `p`.
* `TauCeti.deriv_re_expIntegralE_div_pos`: DLMF 8.19.22.

## References

* NIST Digital Library of Mathematical Functions, [§8.19](https://dlmf.nist.gov/8.19),
  equations 8.19.19–8.19.22.
* The proofs adapt B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>,
  `DLMF/IncompleteGamma/ExponentialIntegral/RealBoundsAndIntegrals.lean`,
  from natural to real orders.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

/-! ### The real integral and its consequences -/

/-- The real part of `E_p(x)` for real `p` and `x > 0` is `∫₁^∞ e^{−xt} t^{−p} dt`. -/
private theorem re_expIntegralE_ofReal (p : ℝ) {x : ℝ} (hx : 0 < x) :
    (expIntegralE p x).re = ∫ t in Ioi (1 : ℝ), Real.exp (-(x * t)) * t ^ (-p) := by
  rw [expIntegralE_ofReal_eq_ofReal_integral p hx, ofReal_re]

/-- The real part of the defining incomplete Gamma product at positive real arguments. -/
private theorem re_expIntegralE_ofReal_eq_rpow_mul (p : ℝ) {x : ℝ} (hx : 0 < x) :
    (expIntegralE p x).re = x ^ (p - 1) * (upperIncompleteGamma ((1 - p : ℝ) : ℂ) x).re := by
  rw [expIntegralE_def, ← re_ofReal_mul, ofReal_cpow hx.le, ofReal_sub, ofReal_sub, ofReal_one]

/-- `E_p(x) > 0` for real `p` and `x > 0`. -/
theorem re_expIntegralE_ofReal_pos (p : ℝ) {x : ℝ} (hx : 0 < x) : 0 < (expIntegralE p x).re := by
  rw [re_expIntegralE_ofReal_eq_rpow_mul p hx]
  exact mul_pos (Real.rpow_pos_of_pos hx _) (upperIncompleteGamma_ofReal_re_pos (1 - p) hx)

/-- `E_p(x)` is strictly decreasing in the real order `p`, for `x > 0`. -/
theorem re_expIntegralE_ofReal_lt_of_lt {p q : ℝ} (hpq : p < q) {x : ℝ} (hx : 0 < x) :
    (expIntegralE q x).re < (expIntegralE p x).re := by
  have hi (r : ℝ) : IntegrableOn (fun t : ℝ => Real.exp (-(x * t)) * t ^ (-r)) (Ioi 1) := by
    simpa only [neg_mul, mul_comm (Real.exp _)] using
      integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := -r) zero_lt_one (Or.inl hx)
  rw [re_expIntegralE_ofReal p hx, re_expIntegralE_ofReal q hx, ← sub_pos,
    ← integral_sub (hi p) (hi q)]
  refine setIntegral_pos_of_ae_pos (by simp) ((hi p).sub (hi q))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  have := Real.rpow_lt_rpow_of_exponent_lt (mem_Ioi.1 ht) (neg_lt_neg hpq)
  simp only [sub_pos]
  exact mul_lt_mul_of_pos_left this (Real.exp_pos _)

/-- For real `p`, `x > 0` and every real `α`, the quadratic form
`α² E_{p−1}(x) − 2α E_p(x) + E_{p+1}(x)` is positive. -/
theorem re_expIntegralE_ofReal_quadratic_pos (p : ℝ) {x : ℝ} (hx : 0 < x) (α : ℝ) :
    0 < α ^ 2 * (expIntegralE ((p : ℂ) - 1) x).re - 2 * α * (expIntegralE p x).re +
      (expIntegralE ((p : ℂ) + 1) x).re := by
  set f : ℝ → ℝ → ℝ := fun q t => Real.exp (-(x * t)) * t ^ (-q)
  have hrep (q : ℝ) : IntegrableOn (f q) (Ioi 1) := by
    simpa only [f, neg_mul, mul_comm (Real.exp _)] using
      integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := -q) zero_lt_one (Or.inl hx)
  have hre (q : ℝ) : (expIntegralE q x).re = ∫ t in Ioi (1 : ℝ), f q t :=
    re_expIntegralE_ofReal q hx
  -- the integrand is `e^{−xt} t^{−p−1} (αt − 1)²`
  have hk (t : ℝ) (ht : 0 < t) :
      α ^ 2 * f (p - 1) t - 2 * α * f p t + f (p + 1) t = f (p + 1) t * (α * t - 1) ^ 2 := by
    have e1 : t ^ (-(p - 1)) = t ^ (-(p + 1)) * t ^ 2 := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]
      push_cast
      ring_nf
    have e2 : t ^ (-p) = t ^ (-(p + 1)) * t := by
      rw [← Real.rpow_add_one ht.ne']
      ring_nf
    simp only [f, e1, e2]
    ring
  have h0 := (hrep (p - 1)).const_mul (α ^ 2)
  have h1 := (hrep p).const_mul (2 * α)
  have h2 := hrep (p + 1)
  rw [← ofReal_one, ← ofReal_sub, ← ofReal_add, hre, hre, hre, ← integral_const_mul,
    ← integral_const_mul, ← integral_sub h0 h1,
    ← integral_add (f := fun t => α ^ 2 * f (p - 1) t - 2 * α * f p t) (h0.sub h1) h2]
  refine setIntegral_pos_of_ae_pos (by simp) ((h0.sub h1).add h2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (Measure.ae_ne volume α⁻¹)] with t ht hne
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [hk t ht0]
  have hα : α * t - 1 ≠ 0 := fun h => hne (eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h))
  exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht0 _)) (sq_pos_of_ne_zero hα)

/-- **DLMF 8.19.20**, the strict unit-step inequality `E_p(x)² < E_{p−1}(x) E_{p+1}(x)` for
real `p` and `x > 0`. -/
theorem sq_re_expIntegralE_ofReal_lt (p : ℝ) {x : ℝ} (hx : 0 < x) :
    (expIntegralE p x).re ^ 2 <
      (expIntegralE ((p : ℂ) - 1) x).re * (expIntegralE ((p : ℂ) + 1) x).re := by
  have hA : 0 < (expIntegralE ((p : ℂ) - 1) x).re := by
    simpa using re_expIntegralE_ofReal_pos (p - 1) hx
  have h := discrim_lt_zero (b := -2 * (expIntegralE p x).re)
    (c := (expIntegralE ((p : ℂ) + 1) x).re) hA.ne' fun α => by
      convert re_expIntegralE_ofReal_quadratic_pos p hx α using 1
      ring
  unfold discrim at h
  nlinarith

/-- The recurrence DLMF 8.19.12 at real order and positive real argument:
`p E_{p+1}(x) + x E_p(x) = e^{−x}`. -/
private theorem re_expIntegralE_ofReal_add_one (p : ℝ) {x : ℝ} (hx : 0 < x) :
    p * (expIntegralE ((p : ℂ) + 1) x).re + x * (expIntegralE p x).re = Real.exp (-x) := by
  have hr := congrArg re (expIntegralE_add_one (p : ℂ) (ofReal_mem_slitPlane.2 hx))
  rwa [← ofReal_neg, ← ofReal_exp, ofReal_re, add_re, re_ofReal_mul, re_ofReal_mul] at hr

/-- `(x + p − 1) E_p(x) < e^{−x}` for real `p` and `x > 0`, the product form of the upper bound
in DLMF 8.19.21. -/
theorem add_sub_one_mul_re_expIntegralE_ofReal_lt (p : ℝ) {x : ℝ} (hx : 0 < x) :
    (x + p - 1) * (expIntegralE p x).re < Real.exp (-x) := by
  -- `(p − 1) E_p(x) + x E_{p−1}(x) = e^{−x}`, and `E_p(x) < E_{p−1}(x)`
  have hr := re_expIntegralE_ofReal_add_one (p - 1) hx
  rw [ofReal_sub, ofReal_one, sub_add_cancel] at hr
  have hm := re_expIntegralE_ofReal_lt_of_lt (sub_one_lt p) hx
  rw [ofReal_sub, ofReal_one] at hm
  nlinarith [mul_lt_mul_of_pos_left hm hx]

/-- **DLMF 8.19.19**: `(p − 1)/p · E_p(x) < E_{p+1}(x) < E_p(x)` for real `p ≥ 0` and `x > 0`.
At `p = 0` the left side is the junk value `0` of `(p − 1)/p`. -/
theorem re_expIntegralE_ofReal_bounds {p : ℝ} (hp : 0 ≤ p) {x : ℝ} (hx : 0 < x) :
    (p - 1) / p * (expIntegralE p x).re < (expIntegralE ((p : ℂ) + 1) x).re ∧
      (expIntegralE ((p : ℂ) + 1) x).re < (expIntegralE p x).re := by
  have hlt := re_expIntegralE_ofReal_lt_of_lt (lt_add_one p) hx
  rw [ofReal_add, ofReal_one] at hlt
  refine ⟨?_, hlt⟩
  rcases hp.eq_or_lt with rfl | hp
  · simpa using re_expIntegralE_ofReal_pos (0 + 1) hx
  have hu := add_sub_one_mul_re_expIntegralE_ofReal_lt p hx
  have hr := re_expIntegralE_ofReal_add_one p hx
  rw [div_mul_eq_mul_div, div_lt_iff₀ hp]
  nlinarith

/-- **DLMF 8.19.21**, lower bound: `1/(x + p) < e^x E_p(x)` for real `p > 0` and `x > 0`. -/
theorem one_div_add_lt_exp_mul_re_expIntegralE_ofReal {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    1 / (x + p) < Real.exp x * (expIntegralE p x).re := by
  have h := (rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_mem_Ioo
    (a := 1 - p) (by linarith) hx).1
  rw [sub_sub_cancel, show x + 1 - (1 - p) = x + p by ring,
    show x ^ p = x ^ (p - 1) * x by rw [← Real.rpow_add_one hx.ne', sub_add_cancel]] at h
  rw [re_expIntegralE_ofReal_eq_rpow_mul p hx, ← mul_lt_mul_iff_right₀ hx, ← mul_div_assoc, mul_one]
  exact h.trans_eq (by ring)

/-- **DLMF 8.19.21**, upper bound: `e^x E_p(x) < 1/(x + p − 1)` for real `p` and `x` with
`x + p > 1`. For `x ≤ 0` (then `p > 1`) the left side is the junk value `0`. -/
theorem exp_mul_re_expIntegralE_ofReal_lt_one_div {p x : ℝ} (hxp : 0 < x + p - 1) :
    Real.exp x * (expIntegralE p x).re < 1 / (x + p - 1) := by
  rcases le_or_gt x 0 with hx | hx
  · rw [expIntegralE_ofReal_of_nonpos (by rw [ofReal_re]; linarith) hx, zero_re, mul_zero]
    exact one_div_pos.2 hxp
  have hu := add_sub_one_mul_re_expIntegralE_ofReal_lt p hx
  have he : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [lt_div_iff₀ hxp]
  nlinarith [mul_lt_mul_of_pos_left hu (Real.exp_pos x)]

/-- **DLMF 8.19.22**: for real `p` and `x > 0`, the ratio `E_p(y)/E_{p−1}(y)` has positive
derivative in `y` at `x`. -/
theorem deriv_re_expIntegralE_div_pos (p : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < deriv (fun y : ℝ => (expIntegralE p y).re / (expIntegralE ((p : ℂ) - 1) y).re) x := by
  have hd (q : ℂ) : HasDerivAt (fun y : ℝ => (expIntegralE q y).re)
      (-(expIntegralE (q - 1) x).re) x := by
    simpa using (hasDerivAt_expIntegralE q (ofReal_mem_slitPlane.2 hx)).real_of_complex
  have hA : 0 < (expIntegralE ((p : ℂ) - 1) x).re := by
    simpa using re_expIntegralE_ofReal_pos (p - 1) hx
  have h := ((hd p).div (hd ((p : ℂ) - 1)) hA.ne').deriv
  simp only [Pi.div_def] at h
  rw [h]
  refine div_pos ?_ (by positivity)
  -- log-convexity at `p − 1`: `E_{p−1}² < E_{p−2} E_p`
  have h := sq_re_expIntegralE_ofReal_lt (p - 1) hx
  push_cast at h
  rw [sub_add_cancel] at h
  nlinarith

end TauCeti
