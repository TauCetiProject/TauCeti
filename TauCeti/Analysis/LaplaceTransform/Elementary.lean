/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.LaplaceTransform.Exponential
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-!
# Elementary one-sided Laplace transforms

This file extends the exponential and trigonometric pairs in
`TauCeti.Analysis.LaplaceTransform.Exponential` to powers and exponentially damped powers.

## Main results

* `TauCeti.hasLaplace_cpow_sub_one`: for `0 < w.re` and `0 < s.re`, the power `t ^ (w - 1)` has
  Laplace transform `Γ(w) * s ^ (-w)`.
* `TauCeti.hasLaplace_pow`, `TauCeti.hasLaplace_cexp_mul_pow`, and `TauCeti.hasLaplace_exp_mul_pow`:
  monomials and damped monomials have Laplace transform `k! / (s - w) ^ (k + 1)`.
* `TauCeti.hasLaplace_cpow_mul_cexp`: for `Re ν > -1` and `Re s > Re a`, the damped power
  `t ^ ν * exp (a * t)` has Laplace transform `Γ(ν + 1) / (s - a) ^ (ν + 1)`.

## References

* Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, version 6.11 (2026),
  Table 6.2, for elementary Laplace transforms.
* The statement of `TauCeti.hasLaplace_cpow_mul_cexp` is adapted from B. Braams, `lean-SFIT`,
  <https://github.com/bjbraams/lean-SFIT>, file `SFIT/Laplace/Pairs.lean`.
* F. Oberhettinger and L. Badii, *Tables of Laplace Transforms*, Springer, 1973, 7.1–7.2,
  p. 54, and G. Doetsch, *Introduction to the Theory and Application of the Laplace
  Transformation*, Springer, 1974, table, p. 319.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- For `0 < w.re` and `0 < s.re`, the power `t ↦ (t : ℂ) ^ (w - 1)` has Laplace transform
`Γ(w) * s ^ (-w)`. -/
theorem hasLaplace_cpow_sub_one {w s : ℂ} (hw : 0 < w.re) (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ (w - 1)) s (Complex.Gamma w * s ^ (-w)) := by
  have hfun : (fun t : ℝ ↦ Complex.exp (-s * t) • (t : ℂ) ^ (w - 1)) =
      fun t : ℝ ↦ (t : ℂ) ^ (w - 1) * Complex.exp (-(s * t)) := by
    ext t
    rw [smul_eq_mul, mul_comm, neg_mul]
  refine HasLaplace.intro ?_ ?_ <;> rw [hfun]
  · exact Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi hw hs
  · exact Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hw hs

/-- For `0 < s.re` and `k : ℕ`, `t ↦ (t : ℂ) ^ k` has Laplace transform `k! / s ^ (k + 1)`. -/
theorem hasLaplace_pow (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ k) s ((k.factorial : ℂ) / s ^ (k + 1)) := by
  have hk : 0 < (((k + 1 : ℕ) : ℂ)).re := by rw [Complex.natCast_re]; positivity
  have h := hasLaplace_cpow_sub_one hk hs
  rw [Complex.cpow_neg, Complex.cpow_natCast] at h
  simpa [Complex.Gamma_nat_eq_factorial, div_eq_mul_inv] using h

/-- For `w.re < s.re` and `k : ℕ`, `t ↦ exp (w * t) * (t : ℂ) ^ k` has Laplace transform
`k! / (s - w) ^ (k + 1)`. -/
theorem hasLaplace_cexp_mul_pow (k : ℕ) {w s : ℂ} (hws : w.re < s.re) :
    HasLaplace (fun t : ℝ ↦ Complex.exp (w * t) * (t : ℂ) ^ k) s
      ((k.factorial : ℂ) / (s - w) ^ (k + 1)) := by
  have hs : 0 < (s - w).re := by
    rw [Complex.sub_re]
    linarith
  simpa only [smul_eq_mul] using (hasLaplace_pow k hs).cexp_mul_smul

/-- For `Re ν > -1` and `Re s > Re a`, the function `t ↦ t ^ ν * exp (a * t)` has Laplace transform
`Γ(ν + 1) / (s - a) ^ (ν + 1)`, with principal powers. The case `a = 0` is the transform of
`t ^ ν`. -/
theorem hasLaplace_cpow_mul_cexp {ν a s : ℂ} (hν : -1 < ν.re) (hs : a.re < s.re) :
    HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ ν * Complex.exp (a * t)) s
      (Complex.Gamma (ν + 1) / (s - a) ^ (ν + 1)) := by
  have hν' : 0 < (ν + 1).re := by simpa [neg_lt_iff_pos_add] using hν
  have hs' : 0 < (s - a).re := by simpa using hs
  have h := (hasLaplace_cpow_sub_one hν' hs').cexp_mul_smul
  simp only [add_sub_cancel_right, smul_eq_mul, Complex.cpow_neg, ← div_eq_mul_inv] at h
  simpa only [mul_comm (Complex.exp _)] using h

/-- For `a < s.re` and `k : ℕ`, the real damped monomial `t ↦ exp (a * t) * t ^ k` (cast to `ℂ`)
has Laplace transform `k! / (s - a) ^ (k + 1)`. -/
theorem hasLaplace_exp_mul_pow (k : ℕ) {a : ℝ} {s : ℂ} (has : a < s.re) :
    HasLaplace (fun t : ℝ ↦ ((Real.exp (a * t) * t ^ k : ℝ) : ℂ)) s
      ((k.factorial : ℂ) / (s - a) ^ (k + 1)) := by
  refine (hasLaplace_cexp_mul_pow k (w := (a : ℂ)) (by simpa using has)).congr_ae ?_
  exact .of_forall fun t ↦ by simp [Complex.ofReal_exp]

end TauCeti
