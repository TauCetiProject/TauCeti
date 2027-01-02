/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Elementary one-sided Laplace transforms

This file evaluates the one-sided Laplace transform `TauCeti.HasLaplace` on elementary functions
(constants, step functions, exponentials, trigonometric and hyperbolic functions, powers,
monomials, and exponentially damped monomials and powers) and records non-convergence
of exponential functions on `Re s ≤ Re c`.

## Main results

* `TauCeti.hasLaplace_const`, `TauCeti.hasLaplace_const_iff`, and `TauCeti.hasLaplace_one`:
  constants have Laplace transform `s⁻¹ • v` (resp. `s⁻¹`) for `0 < s.re`, and
  `hasLaplace_const_iff` characterizes `HasLaplace (fun _ ↦ a) s z` as
  `(a = 0 ∨ 0 < s.re) ∧ z = s⁻¹ • a`.
* `TauCeti.hasLaplace_indicator_Ici_one`: the Heaviside step function on `[a, ∞)` (`0 ≤ a`) has
  Laplace transform `exp (-s * a) / s` for `0 < s.re`.
* `TauCeti.hasLaplace_cexp_mul`, `TauCeti.hasLaplace_cexp_mul_iff`,
  `TauCeti.hasLaplace_cexp_mul_smul_const_iff`, and
  `TauCeti.not_hasLaplace_cexp_mul_smul_const_of_re_le`:
  `t ↦ exp (w * t)` has Laplace transform `(s - w)⁻¹` if and only if `w.re < s.re`, and
  `t ↦ exp (w * t) • a` has Laplace transform `z` if and only if
  `(a = 0 ∨ w.re < s.re) ∧ z = (s - w)⁻¹ • a`.
* `TauCeti.hasLaplace_cosh` and `TauCeti.hasLaplace_sinh` give the Laplace transforms of
  `t ↦ cosh (a * t)` and `t ↦ sinh (a * t)` for `|Re a| < Re s` as
  `s / (s ^ 2 - a ^ 2)` and `a / (s ^ 2 - a ^ 2)`, respectively.
* `TauCeti.hasLaplace_cos` and `TauCeti.hasLaplace_sin` give the Laplace transforms of
  `t ↦ cos (a * t)` and `t ↦ sin (a * t)` for `|Im a| < Re s` as
  `s / (s ^ 2 + a ^ 2)` and `a / (s ^ 2 + a ^ 2)`, respectively.
* `TauCeti.hasLaplace_cpow_sub_one`: for `0 < w.re` and `0 < s.re`, the power `t ^ (w - 1)` has
  Laplace transform `Γ(w) * s ^ (-w)`.
* `TauCeti.hasLaplace_pow`, `TauCeti.hasLaplace_cexp_mul_pow`, and `TauCeti.hasLaplace_exp_mul_pow`:
  monomials and damped monomials have Laplace transform `k! / (s - w) ^ (k + 1)`.
* `TauCeti.hasLaplace_cpow_mul_cexp`: for `Re ν > -1` and `Re s > Re a`, the damped power
  `t ^ ν * exp (a * t)` has Laplace transform `Γ(ν + 1) / (s - a) ^ (ν + 1)`.

## References

* Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, version 6.11 (2026),
  Table 6.2, for elementary Laplace transforms.
* The statement of `TauCeti.hasLaplace_cpow_mul_cexp` and the proofs of the trigonometric
  and hyperbolic pairs are adapted from B. Braams, `lean-SFIT`,
  <https://github.com/bjbraams/lean-SFIT>, file `SFIT/Laplace/Pairs.lean`.
* F. Oberhettinger and L. Badii, *Tables of Laplace Transforms*, Springer, 1973, 7.1–7.2,
  p. 54, and G. Doetsch, *Introduction to the Theory and Application of the Laplace
  Transformation*, Springer, 1974, table, p. 319.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- For `0 < s.re`, the constant function `v` in a complex Banach space has Laplace transform
`s⁻¹ • v`. -/
theorem hasLaplace_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (v : E) {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun _ : ℝ ↦ v) s (s⁻¹ • v) := by
  have hsneg : (-s).re < 0 := by simpa using hs
  refine HasLaplace.intro ((integrableOn_exp_mul_complex_Ioi hsneg 0).smul_const v) ?_
  rw [integral_smul_const, integral_exp_mul_complex_Ioi hsneg 0, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, neg_div_neg_eq, one_div]

/-- For `0 < s.re`, the constant function `1 : ℝ → ℂ` has Laplace transform `s⁻¹ = 1 / s`. -/
theorem hasLaplace_one {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun _ : ℝ ↦ (1 : ℂ)) s s⁻¹ := by
  simpa using hasLaplace_const (1 : ℂ) hs

/-- For `0 ≤ a` and `0 < s.re`, the indicator of `[a, ∞)` has Laplace transform
`exp (-s * a) / s`. -/
theorem hasLaplace_indicator_Ici_one {a : ℝ} (ha : 0 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    HasLaplace ((Ici a).indicator fun _ ↦ (1 : ℂ)) s (Complex.exp (-s * a) / s) := by
  simpa [div_eq_mul_inv] using (hasLaplace_one hs).indicator_Ici_comp_sub_right ha

/-- For `w.re < s.re`, `t ↦ exp (w * t)` has Laplace transform `(s - w)⁻¹`. -/
theorem hasLaplace_cexp_mul {w s : ℂ} (hws : w.re < s.re) :
    HasLaplace (fun t : ℝ ↦ Complex.exp (w * t)) s (s - w)⁻¹ := by
  have hs : 0 < (s - w).re := by
    rw [Complex.sub_re]
    linarith
  simpa using (hasLaplace_one hs).cexp_mul_smul

/-- For `s.re ≤ c.re` and any nonzero vector `a`, `t ↦ exp (c * t) • a` has no convergent
one-sided Laplace transform at `s`. -/
theorem not_hasLaplace_cexp_mul_smul_const_of_re_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MulAction ℂ E] [NormSMulClass ℂ E] {a : E} (ha : a ≠ 0) {c s : ℂ}
    (hs : s.re ≤ c.re) (z : E) :
    ¬ HasLaplace (fun t : ℝ ↦ Complex.exp (c * t) • a) s z := by
  intro h
  have h0 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s - c) * t) • a) (Ioi 0) :=
    (hasLaplace_cexp_mul_smul_iff.mp h).integrableOn
  have hnorm : IntegrableOn (fun t : ℝ ↦ Real.exp ((c.re - s.re) * t)) (Ioi 0) := by
    have hmul := h0.norm
    simp only [norm_smul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.sub_re, neg_sub] at hmul
    exact (integrable_mul_const_iff (IsUnit.mk0 _ (norm_ne_zero_iff.mpr ha)) _).mp hmul
  have hlt : c.re - s.re < 0 := integrableOn_exp_mul_Ioi_iff.mp hnorm
  linarith

/-- Exact characterization of the Laplace transform of a constant function on `(0, ∞)`. -/
@[simp]
theorem hasLaplace_const_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {a : E} {s : ℂ} {z : E} :
    HasLaplace (fun _ : ℝ ↦ a) s z ↔ (a = 0 ∨ 0 < s.re) ∧ z = s⁻¹ • a := by
  by_cases ha : a = 0
  · subst ha
    simp
  · simp only [ha, false_or]
    refine ⟨fun h ↦ ?_, fun ⟨hs, hz⟩ ↦ hz ▸ hasLaplace_const a hs⟩
    have hs : 0 < s.re := by
      by_contra hle
      exact not_hasLaplace_cexp_mul_smul_const_of_re_le ha (c := 0)
        (by simpa using not_lt.mp hle) z (by simpa using h)
    exact ⟨hs, h.unique (hasLaplace_const a hs)⟩

/-- Exact characterization of the Laplace transform of `t ↦ exp (c * t) • a` in a complex Banach
space. -/
@[simp]
theorem hasLaplace_cexp_mul_smul_const_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {a : E} {c s : ℂ} {z : E} :
    HasLaplace (fun t : ℝ ↦ Complex.exp (c * t) • a) s z ↔
      (a = 0 ∨ c.re < s.re) ∧ z = (s - c)⁻¹ • a := by
  rw [hasLaplace_cexp_mul_smul_iff, hasLaplace_const_iff, Complex.sub_re, sub_pos]

/-- Exact characterization of the Laplace transform of `t ↦ exp (c * t)` on `(0, ∞)`. -/
@[simp]
theorem hasLaplace_cexp_mul_iff {c s z : ℂ} :
    HasLaplace (fun t : ℝ ↦ Complex.exp (c * t)) s z ↔ c.re < s.re ∧ z = (s - c)⁻¹ := by
  simpa only [smul_eq_mul, mul_one, one_ne_zero, false_or] using
    hasLaplace_cexp_mul_smul_const_iff (a := (1 : ℂ)) (c := c) (s := s) (z := z)

section Trigonometric

open Complex

variable {a s : ℂ}

/-- For `|Re a| < Re s`, the exponentials `e^{± a t}` have the Laplace transforms
`(s ∓ a)⁻¹`, and `(s - a)(s + a) ≠ 0`. -/
private theorem hasLaplace_cexp_mul_pm (hs : |a.re| < s.re) :
    HasLaplace (fun t : ℝ ↦ exp (a * t)) s (s - a)⁻¹ ∧
      HasLaplace (fun t : ℝ ↦ exp (-a * t)) s (s + a)⁻¹ ∧ s - a ≠ 0 ∧ s + a ≠ 0 := by
  have h₁ : a.re < s.re := (le_abs_self a.re).trans_lt hs
  have h₂ : (-a).re < s.re := by
    rw [neg_re]
    exact (neg_le_abs a.re).trans_lt hs
  refine ⟨hasLaplace_cexp_mul h₁, by simpa using hasLaplace_cexp_mul h₂, ?_, ?_⟩
  · exact Complex.ne_zero_of_re_pos (sub_pos.mpr h₁)
  · rw [← sub_neg_eq_add]
    exact Complex.ne_zero_of_re_pos (sub_pos.mpr h₂)

/-- **The hyperbolic cosine pair**: for `|Re a| < Re s`, the Laplace transform of
`t ↦ cosh (a t)` is `s / (s² - a²)`. -/
theorem hasLaplace_cosh (hs : |a.re| < s.re) :
    HasLaplace (fun t : ℝ ↦ cosh (a * t)) s (s / (s ^ 2 - a ^ 2)) := by
  obtain ⟨h₁, h₂, hn₁, hn₂⟩ := hasLaplace_cexp_mul_pm hs
  convert (h₁.fun_add h₂).const_smul (2⁻¹ : ℂ) using 1
  · funext t
    rw [Pi.smul_apply, smul_eq_mul, neg_mul]
    linear_combination 2⁻¹ * two_cosh (a * t)
  · rw [smul_eq_mul, inv_add_inv hn₁ hn₂, mul_comm (s - a) (s + a), ← sq_sub_sq,
      ← mul_div_assoc]
    congr 1
    ring

/-- **The hyperbolic sine pair**: for `|Re a| < Re s`, the Laplace transform of
`t ↦ sinh (a t)` is `a / (s² - a²)`. -/
theorem hasLaplace_sinh (hs : |a.re| < s.re) :
    HasLaplace (fun t : ℝ ↦ sinh (a * t)) s (a / (s ^ 2 - a ^ 2)) := by
  obtain ⟨h₁, h₂, hn₁, hn₂⟩ := hasLaplace_cexp_mul_pm hs
  convert (h₁.fun_sub h₂).const_smul (2⁻¹ : ℂ) using 1
  · funext t
    rw [Pi.smul_apply, smul_eq_mul, neg_mul]
    linear_combination 2⁻¹ * two_sinh (a * t)
  · rw [smul_eq_mul, inv_sub_inv hn₁ hn₂, mul_comm (s - a) (s + a), ← sq_sub_sq,
      ← mul_div_assoc]
    congr 1
    ring

/-- **The cosine pair**: for `|Im a| < Re s`, the Laplace transform of `t ↦ cos (a t)` is
`s / (s² + a²)`. -/
theorem hasLaplace_cos (hs : |a.im| < s.re) :
    HasLaplace (fun t : ℝ ↦ cos (a * t)) s (s / (s ^ 2 + a ^ 2)) := by
  have h := hasLaplace_cosh (a := I * a) (by simpa using hs)
  convert h using 1
  · funext t
    rw [mul_comm I, mul_right_comm, cosh_mul_I]
  · rw [mul_pow, I_sq, neg_one_mul, sub_neg_eq_add]

/-- **The sine pair**: for `|Im a| < Re s`, the Laplace transform of `t ↦ sin (a t)` is
`a / (s² + a²)`. -/
theorem hasLaplace_sin (hs : |a.im| < s.re) :
    HasLaplace (fun t : ℝ ↦ sin (a * t)) s (a / (s ^ 2 + a ^ 2)) := by
  have h := (hasLaplace_sinh (a := I * a) (by simpa using hs)).const_smul (-I)
  convert h using 1
  · funext t
    rw [Pi.smul_apply, smul_eq_mul, mul_comm I, mul_right_comm, sinh_mul_I]
    linear_combination sin (a * t) * I_sq
  · rw [smul_eq_mul, mul_pow, I_sq]
    linear_combination a / (s ^ 2 + a ^ 2) * I_sq

end Trigonometric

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

/-- The Laplace transform of a complex power times a constant vector, for
`Re ν > -1` and `Re s > 0`. -/
theorem hasLaplace_cpow_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {ν s : ℂ} (hν : -1 < ν.re) (hs : 0 < s.re) (A : E) :
    HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ ν • A) s
      ((Complex.Gamma (ν + 1) * s ^ (-(ν + 1))) • A) := by
  have hν' : 0 < (ν + 1).re := by simpa using neg_lt_iff_pos_add.mp hν
  simpa using ((ContinuousLinearMap.id ℂ ℂ).smulRight A).hasLaplace
    (hasLaplace_cpow_sub_one hν' hs)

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
