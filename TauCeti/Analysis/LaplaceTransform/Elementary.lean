/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Elementary one-sided Laplace transforms

This file evaluates the one-sided Laplace transform `TauCeti.HasLaplace` on elementary functions
(constants, step functions, exponentials, powers, monomials, exponentially damped monomials
and powers, and `sin`, `sinh` of a real multiple) and records non-convergence of exponential
functions on `Re s ≤ Re c`.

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
* `TauCeti.hasLaplace_cpow_sub_one`: for `0 < w.re` and `0 < s.re`, the power `t ^ (w - 1)` has
  Laplace transform `Γ(w) * s ^ (-w)`.
* `TauCeti.hasLaplace_pow`, `TauCeti.hasLaplace_cexp_mul_pow`, and `TauCeti.hasLaplace_exp_mul_pow`:
  monomials and damped monomials have Laplace transform `k! / (s - w) ^ (k + 1)`.
* `TauCeti.hasLaplace_cpow_mul_cexp`: for `Re ν > -1` and `Re s > Re a`, the damped power
  `t ^ ν * exp (a * t)` has Laplace transform `Γ(ν + 1) / (s - a) ^ (ν + 1)`.
* `TauCeti.hasLaplace_sin_ofReal_mul`, `TauCeti.hasLaplace_sinh_ofReal_mul`: for real `b`,
  `sin (b t)` has Laplace transform `b / (s² + b²)` for `0 < Re s`, and `sinh (b t)` has Laplace
  transform `b / (s² - b²)` for `|b| < Re s`.

## References

* Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, version 6.11 (2026),
  Table 6.2, for elementary Laplace transforms.
* The statement of `TauCeti.hasLaplace_cpow_mul_cexp` is adapted from B. Braams, `lean-SFIT`,
  <https://github.com/bjbraams/lean-SFIT>, file `SFIT/Laplace/Pairs.lean`.
* `TauCeti.hasLaplace_sin_ofReal_mul` and `TauCeti.hasLaplace_sinh_ofReal_mul` are adapted from
  B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
  `DLMF/Struve/Representations/Mellin.lean` (`laplace_sin_mul`, `laplace_sinh_mul`).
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


section Trigonometric

open Complex

/-- For `0 < s.re` and real `b`, `t ↦ sin (t b)` has Laplace transform `b / (s² + b²)`. -/
theorem hasLaplace_sin_ofReal_mul {s : ℂ} (hs : 0 < s.re) (b : ℝ) :
    HasLaplace (fun t : ℝ ↦ sin ((t : ℂ) * b)) s (b / (s ^ 2 + b ^ 2)) := by
  have h1 := hasLaplace_cexp_mul (w := -(b * I)) (s := s) (by simpa using hs)
  have h2 := hasLaplace_cexp_mul (w := b * I) (s := s) (by simpa using hs)
  have hp : s + b * I ≠ 0 := fun h ↦ by simpa [hs.ne'] using congrArg re h
  have hm : s - b * I ≠ 0 := fun h ↦ by simpa [hs.ne'] using congrArg re h
  have h := (h1.sub h2).const_smul (I / 2)
  have hv : (I / 2) • ((s - -(b * I))⁻¹ - (s - b * I)⁻¹) = b / (s ^ 2 + b ^ 2) := by
    have hq : s ^ 2 + (b : ℂ) ^ 2 = (s + b * I) * (s - b * I) := by
      linear_combination (b : ℂ) ^ 2 * I_sq
    rw [sub_neg_eq_add, smul_eq_mul, inv_sub_inv hp hm, ← hq, ← mul_div_assoc]
    congr 1
    linear_combination (-(b : ℂ)) * I_sq
  rw [hv] at h
  refine h.congr_ae (.of_forall fun t ↦ ?_)
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sin]
  rw [show -((t : ℂ) * b) * I = -(b * I) * t by ring, show (t : ℂ) * b * I = b * I * t by ring]
  ring

/-- For real `b` with `|b| < s.re`, `t ↦ sinh (t b)` has Laplace transform `b / (s² - b²)`. -/
theorem hasLaplace_sinh_ofReal_mul {s : ℂ} {b : ℝ} (hb : |b| < s.re) :
    HasLaplace (fun t : ℝ ↦ sinh ((t : ℂ) * b)) s (b / (s ^ 2 - b ^ 2)) := by
  have h1 := hasLaplace_cexp_mul (w := (b : ℂ)) (s := s)
    (by simpa using (le_abs_self b).trans_lt hb)
  have h2 := hasLaplace_cexp_mul (w := -(b : ℂ)) (s := s)
    (by simpa using (neg_le_abs b).trans_lt hb)
  have hp : s - b ≠ 0 := fun h ↦ by
    have h' := congrArg re h
    simp only [sub_re, ofReal_re, zero_re] at h'
    linarith [le_abs_self b]
  have hm : s + b ≠ 0 := fun h ↦ by
    have h' := congrArg re h
    simp only [add_re, ofReal_re, zero_re] at h'
    linarith [neg_le_abs b]
  have h := (h1.sub h2).const_smul (1 / 2 : ℂ)
  have hv : (1 / 2 : ℂ) • ((s - b)⁻¹ - (s - -(b : ℂ))⁻¹) = b / (s ^ 2 - b ^ 2) := by
    have hq : s ^ 2 - (b : ℂ) ^ 2 = (s - b) * (s + b) := by ring
    rw [sub_neg_eq_add, smul_eq_mul, inv_sub_inv hp hm, ← hq, ← mul_div_assoc]
    congr 1
    ring
  rw [hv] at h
  refine h.congr_ae (.of_forall fun t ↦ ?_)
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sinh]
  rw [show -((t : ℂ) * b) = -(b : ℂ) * t by ring, mul_comm (t : ℂ)]
  ring

end Trigonometric

end TauCeti
