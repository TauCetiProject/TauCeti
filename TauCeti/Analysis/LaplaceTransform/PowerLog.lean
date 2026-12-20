/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.LaplaceTransform.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-!
# Laplace transforms of complex powers and logarithms

One-sided Laplace transforms `TauCeti.HasLaplace` of functions built from a complex power of `t`,
with absolute convergence and principal branches of the power and the logarithm. Here `Γ` is the
Gamma function, `ψ = Γ' / Γ` the digamma function and `γ` the Euler–Mascheroni constant.

## Main results

* `TauCeti.hasLaplace_cpow_mul_cexp`: for `Re ν > -1` and `Re s > Re a`, the transform of
  `t ^ ν * exp (a * t)` is `Γ(ν + 1) / (s - a) ^ (ν + 1)`.
* `TauCeti.hasLaplace_cpow_mul_log`: for `Re ν > -1` and `Re s > 0`, the transform of
  `t ^ ν * log t` is `Γ(ν + 1) / s ^ (ν + 1) * (ψ(ν + 1) - log s)`.
* `TauCeti.hasLaplace_log`: for `Re s > 0`, the transform of `log t` is `-(γ + log s) / s`.

## References

* F. Oberhettinger and L. Badii, *Tables of Laplace Transforms*, Springer, 1973, 3.3, p. 21, and
  6.37, p. 53.
* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer,
  1974, corollary to Theorem 7.7, p. 36, and table no. 37, p. 320.
* J. L. Schiff, *The Laplace Transform: Theory and Applications*, Springer, 1999, (2.6), p. 44.
* The statements are adapted from B. Braams, `lean-SFIT`,
  <https://github.com/bjbraams/lean-SFIT>, file `SFIT/Laplace/Pairs.lean`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace TauCeti

/-- For `Re ν > -1` and `Re s > Re a`, the function `t ↦ t ^ ν * exp (a * t)` has Laplace transform
`Γ(ν + 1) / (s - a) ^ (ν + 1)`, with principal powers. The case `a = 0` is the transform of
`t ^ ν`. -/
theorem hasLaplace_cpow_mul_cexp {ν a s : ℂ} (hν : -1 < ν.re) (hs : a.re < s.re) :
    HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ ν * Complex.exp (a * t)) s
      (Complex.Gamma (ν + 1) / (s - a) ^ (ν + 1)) := by
  have hν' : 0 < (ν + 1).re := by simpa [neg_lt_iff_pos_add] using hν
  have hs' : 0 < (s - a).re := by simpa using hs
  simp only [mul_comm ((_ : ℂ) ^ ν), ← smul_eq_mul (Complex.exp _)]
  have hint := Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi hν' hs'
  have hval := Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hν' hs'
  rw [Complex.cpow_neg, ← div_eq_mul_inv] at hval
  simp only [add_sub_cancel_right, mul_comm ((_ : ℂ) ^ ν), ← neg_mul, ← smul_eq_mul (Complex.exp _)]
    at hint hval
  exact hasLaplace_cexp_mul_smul_iff.2 (.intro hint hval)

/-- For `Re ν > -1` and `Re s > 0`, the function `t ↦ t ^ ν * log t` has Laplace transform
`Γ(ν + 1) / s ^ (ν + 1) * (ψ(ν + 1) - log s)`, with principal powers and logarithm and the digamma
function `ψ`. -/
theorem hasLaplace_cpow_mul_log {ν s : ℂ} (hν : -1 < ν.re) (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ ν * Real.log t) s
      (Complex.Gamma (ν + 1) / s ^ (ν + 1) * (Complex.digamma (ν + 1) - Complex.log s)) := by
  have hν' : 0 < (ν + 1).re := by simpa [neg_lt_iff_pos_add] using hν
  have hint (z : ℂ) (hz : 0 < z.re) : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-z * t) • ((t : ℂ) ^ ν * Real.log t)) (Ioi 0) := by
    refine (Complex.integrableOn_cpow_mul_log_pow_mul_exp_neg_mul_Ioi hν hz 1).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioi
    simp only [pow_one]
    rw [← Complex.ofReal_log (mem_Ioi.1 ht).le, smul_eq_mul, neg_mul, mul_comm]
  have hR : DifferentiableOn ℂ (fun z ↦ Complex.Gamma (ν + 1) / z ^ (ν + 1) *
      (Complex.digamma (ν + 1) - Complex.log z)) {z | 0 < z.re} := fun z hz ↦ by
    have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (.inl hz)
    have hz0 : z ^ (ν + 1) ≠ 0 := by
      simp [Complex.cpow_eq_zero_iff, Complex.slitPlane_ne_zero hslit]
    exact (((differentiableAt_const _).div (differentiableAt_id.cpow_const hslit) hz0).mul
      ((Complex.hasDerivAt_log hslit).differentiableAt.const_sub _)).differentiableWithinAt
  -- Both sides are holomorphic in the rate and agree at positive real rates.
  have hLdiff := differentiableOn_of_hasLaplace_re_gt fun z hz ↦ .intro (hint z hz) rfl
  have heq := hLdiff.eqOn_of_frequently_ofReal_eq hR
    (isOpen_lt continuous_const Complex.continuous_re) (convex_halfSpace_re_gt 0).isPreconnected
    (t₀ := 1) (by simp) (eventually_nhdsWithin_of_eventually_nhds
      (eventually_of_mem (Ioi_mem_nhds one_pos) fun x (hx : 0 < x) ↦ ?_)).frequently
  · exact .intro (hint s hs) (heq hs)
  have hval := Complex.integral_cpow_mul_log_mul_exp_neg_mul_Ioi hν' hx
  rw [add_sub_cancel_right] at hval
  simp only [smul_eq_mul, neg_mul, mul_comm (Complex.exp _)]
  rw [hval, Complex.digamma_def, logDeriv_apply, Complex.ofReal_log hx.le, Complex.cpow_neg]
  field_simp [Complex.Gamma_ne_zero_of_re_pos hν']

/-- For `Re s > 0`, the function `t ↦ log t` has Laplace transform `-(γ + log s) / s`, with the
Euler–Mascheroni constant `γ` and the principal logarithm. -/
theorem hasLaplace_log {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ (Real.log t : ℂ)) s
      (-(Real.eulerMascheroniConstant + Complex.log s) / s) := by
  have h := hasLaplace_cpow_mul_log (ν := 0) (by simp) hs
  simp only [Complex.cpow_zero, one_mul, zero_add, Complex.Gamma_one, Complex.cpow_one,
    Complex.digamma_one] at h
  convert h using 1
  ring

end TauCeti
