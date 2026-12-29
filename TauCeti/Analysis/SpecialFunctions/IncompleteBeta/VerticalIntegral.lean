/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Vertical
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Fourier
import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Hypergeometric
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Elementary
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# The incomplete beta function as a vertical-line integral

For `a, b > 0` and `0 < x < c < 1` the regularized incomplete beta function is the contour integral

```text
I_x(a, b) = x^a (1 − x)^b / (2πi) ∫_{c−i∞}^{c+i∞} s^{−a} (1 − s)^{−b} ds / (s − x)
```

(DLMF 8.17.10), with principal powers. The integral converges absolutely, since its integrand is
of order `|s|^{−a−b−1}`. In Lean the line is `s = c + iy` with `y : ℝ`, so that `ds / (2πi)` is
`dy / (2π)`.

On the line `|s| ≥ c > |x|`, so the Cauchy kernel is the geometric series
`1 / (s − x) = ∑ₙ xⁿ / s^{n+1}`. Each term is a case of Cauchy's vertical-line Beta integral
`Complex.integral_vertical_beta`, and the sum is a Gauss series: for complex `a`, `b` with
`Re (a + b) > 0`,

```text
(2π)⁻¹ ∫_ℝ s^{−a} (1 − s)^{−b} / (s − x) dy = Γ(a + b) / Γ(b) · 𝐅(a + b, 1; a + 1; x),
```

where `𝐅` is the regularized hypergeometric function. For real parameters the right side is an
incomplete beta function by DLMF 8.17.8.

## Main results

* `Complex.integrable_vertical_beta_div_sub`: absolute convergence, for complex parameters with
  `Re (a + b) > 0` and any line that avoids `0`, `1` and `x`.
* `Complex.integral_vertical_beta_div_sub`: the value of the integral for complex parameters.
* `TauCeti.Gamma_div_mul_incompleteBeta_eq_integral_vertical`: the integral as a multiple of
  `B_x(a, b)`, for `a > 0`, real `b > -a` and `|x| < c < 1`.
* `TauCeti.regularizedIncompleteBeta_eq_integral_vertical`: DLMF 8.17.10.

## References

* NIST Digital Library of Mathematical Functions, 8.17.10, <https://dlmf.nist.gov/8.17.E10>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §11.3, equation (11.42), p. 290.
-/

public section

open MeasureTheory Set
open scoped Real

namespace Complex

variable (a : ℂ) {b x : ℂ} {c : ℝ}

/-! ### Complex parameters -/

/-- The points `c + iy` of a vertical line that avoids `x` differ from `x`. -/
private theorem add_I_mul_sub_ne_zero (hx : x.re ≠ c) (y : ℝ) : (c + I * y - x : ℂ) ≠ 0 :=
  fun h => hx (by simpa [sub_eq_zero, eq_comm] using congrArg re h)

/-- One factor split off the power, up to a common factor `v`: for `s ≠ 0` and `s ≠ x`,
`s ^ (-a) / (s - x) = (1 + x / (s - x)) s ^ (-(a + 1))`. -/
private theorem cpow_neg_mul_div_sub_eq (v : ℂ) {s : ℂ} (hs : s ≠ 0) (hsx : s - x ≠ 0) :
    s ^ (-a) * v / (s - x) = (1 + x / (s - x)) * (s ^ (-(a + 1)) * v) := by
  rw [neg_add, ← sub_eq_add_neg, cpow_sub _ _ hs, cpow_one]
  field_simp
  ring

/-- The integrand `s ^ (-a) (1 - s) ^ (-b) / (s - x)`, `s = c + iy`, of the vertical-line integral
of the incomplete beta function is integrable for `Re (a + b) > 0` on every line `Re s = c` that
avoids `0`, `1` and `x`. -/
theorem integrable_vertical_beta_div_sub (hc₀ : c ≠ 0) (hc₁ : c ≠ 1) (hx : x.re ≠ c)
    (hab : 0 < (a + b).re) :
    Integrable fun y : ℝ => (c + I * y) ^ (-a) * (1 - c - I * y) ^ (-b) / (c + I * y - x) := by
  have h := integrable_vertical_beta (a + 1) (b := b) (w := c) (z := 1 - c) (by simpa using hc₀)
    (by simpa [sub_eq_zero] using hc₁.symm) (by simp only [add_re, one_re] at hab ⊢; linarith)
  have _ : 0 < |c - x.re| := abs_pos.2 (sub_ne_zero.2 hx.symm)
  refine (h.bdd_mul (f := fun y : ℝ => 1 + x / (c + I * y - x)) (c := 1 + ‖x‖ / |c - x.re|)
    (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun y => ?_)).congr
    (.of_forall fun y => ?_)
  · refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_div]
    gcongr
    simpa using abs_re_le_norm (c + I * y - x)
  · have hs : (c + I * y : ℂ) ≠ 0 := by
      simpa using add_I_mul_sub_ne_zero (x := 0) (by simpa using hc₀.symm) y
    exact (cpow_neg_mul_div_sub_eq a _ hs (add_I_mul_sub_ne_zero hx y)).symm

/-- The `n`-th term of the expansion, by Cauchy's Beta integral: it is `Γ(a + b) / Γ(b)` times the
`n`-th term of the series of `𝐅(a + b, 1; a + 1; x)`. -/
private theorem integral_pow_mul_vertical_beta (hc₀ : 0 < c) (hc₁ : c < 1)
    (hab : 0 < (a + b).re) (x : ℂ) (n : ℕ) :
    1 / (2 * π) * ∫ y : ℝ, x ^ n * ((c + I * y) ^ (-(a + 1 + n)) * (1 - c - I * y) ^ (-b)) =
      Gamma (a + b) * (Gamma b)⁻¹ *
        ((regularizedGaussHGFunSeries (a + b) 1 (a + 1)).coeff n * x ^ n) := by
  have h := (integral_vertical_beta (a + 1 + n) (b := b) (w := c) (z := 1 - c)
    (by simpa using hc₀) (by simpa using hc₁)
    (by simp only [add_re, one_re, natCast_re] at hab ⊢; linarith [n.cast_nonneg (α := ℝ)])).2
  have hsum : a + 1 + n + b - 1 = a + b + n := by ring
  rw [hsum, add_sub_cancel, one_cpow, mul_one,
    Gamma_add_natCast_eq_ascPochhammer_eval_mul (ne_neg_natCast_of_re_pos hab)] at h
  rw [integral_const_mul, mul_left_comm, h, regularizedGaussHGFunSeries,
    regularizedHGFunSeries_coeff, regularizedHGFunCoeff]
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, ascPochhammer_eval_one]
  field_simp

/-- **The vertical-line integral of the incomplete beta function, for complex parameters.** For
`Re (a + b) > 0` and `‖x‖ < c < 1`, with `s = c + iy`,
`(2π)⁻¹ ∫_ℝ s ^ (-a) (1 - s) ^ (-b) / (s - x) dy = Γ(a + b) Γ(b)⁻¹ 𝐅(a + b, 1; a + 1; x)`, where
`𝐅` is the regularized hypergeometric function. When `b` is a pole of `Γ` the integral is `0`, in
agreement with Mathlib's value `Γ = 0` there. -/
theorem integral_vertical_beta_div_sub (hx : ‖x‖ < c) (hc₁ : c < 1) (hab : 0 < (a + b).re) :
    1 / (2 * π) * ∫ y : ℝ, (c + I * y) ^ (-a) * (1 - c - I * y) ^ (-b) / (c + I * y - x) =
      Gamma (a + b) * (Gamma b)⁻¹ * regularizedGaussHGFun (a + b) 1 (a + 1) x := by
  have hc₀ : 0 < c := (norm_nonneg x).trans_lt hx
  have hs (y : ℝ) : c ≤ ‖(c + I * y : ℂ)‖ := by
    simpa [abs_of_pos hc₀] using abs_re_le_norm (c + I * y)
  have hs0 (y : ℝ) : (c + I * y : ℂ) ≠ 0 := norm_pos_iff.1 (hc₀.trans_le (hs y))
  set k : ℝ → ℂ := fun y => (c + I * y) ^ (-(a + 1)) * (1 - c - I * y) ^ (-b)
  set F : ℕ → ℝ → ℂ := fun n y =>
    x ^ n * ((c + I * y) ^ (-(a + 1 + n)) * (1 - c - I * y) ^ (-b))
  have hF (n : ℕ) (y : ℝ) : F n y = (x / (c + I * y)) ^ n * k y := by
    simp only [F, k]
    rw [neg_add, ← sub_eq_add_neg, cpow_sub _ _ (hs0 y), cpow_natCast, div_pow]
    ring
  have hk : Integrable k := integrable_vertical_beta (a + 1) (by simpa using hc₀.ne')
    (by simpa [sub_eq_zero] using hc₁.ne') (by simp only [add_re, one_re] at hab ⊢; linarith)
  have hFi (n : ℕ) : Integrable (F n) :=
    (integrable_vertical_beta (a + 1 + n) (by simpa using hc₀.ne')
      (by simpa [sub_eq_zero] using hc₁.ne')
      (by simp only [add_re, one_re, natCast_re] at hab ⊢; linarith [n.cast_nonneg (α := ℝ)])
      ).const_mul _
  have hr : ‖x‖ / c < 1 := (div_lt_one hc₀).2 hx
  have hsum : Summable fun n => ∫ y, ‖F n y‖ := by
    refine .of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (by positivity) hr).mul_right (∫ y, ‖k y‖))
    rw [← integral_const_mul]
    refine integral_mono (hFi n).norm (hk.norm.const_mul _) fun y => ?_
    simp only [hF, norm_mul, norm_pow, norm_div]
    gcongr
    exact hs y
  have htsum (y : ℝ) : ∑' n, F n y =
      (c + I * y) ^ (-a) * (1 - c - I * y) ^ (-b) / (c + I * y - x) := by
    have hlt : ‖x / (c + I * y)‖ < 1 := by
      rw [norm_div]
      exact (div_le_div_of_nonneg_left (norm_nonneg x) hc₀ (hs y)).trans_lt hr
    have hsx := add_I_mul_sub_ne_zero (((re_le_norm x).trans_lt hx).ne) y
    have hs0' := hs0 y
    simp only [hF]
    rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hlt, cpow_neg_mul_div_sub_eq a _ hs0' hsx]
    congr 1
    field_simp
    ring
  have h := (hasSum_integral_of_summable_integral_norm hFi hsum).mul_left (1 / (2 * π) : ℂ)
  simp only [htsum, F, integral_pow_mul_vertical_beta a hc₀ hc₁ hab] at h
  exact h.unique ((hasSum_regularizedGaussHGFun (a + b) 1 (a + 1) (hx.trans hc₁)).mul_left _)

end Complex

namespace TauCeti

variable {a b c x : ℝ}

/-! ### The incomplete beta function -/

/-- **The incomplete beta function as a vertical-line integral.** For `a > 0`, `a + b > 0` and
`|x| < c < 1`, with `s = c + iy`, the multiple `Γ(a + b) / (Γ(a) Γ(b)) B_x(a, b)` equals
`x ^ a (1 - x) ^ b (2π)⁻¹ ∫_ℝ s ^ (-a) (1 - s) ^ (-b) / (s - x) dy`. The parameter `b` may be
negative; when it is a nonpositive integer both sides are `0`. -/
theorem Gamma_div_mul_incompleteBeta_eq_integral_vertical (ha : 0 < a) (hab : 0 < a + b)
    (hx : |x| < c) (hc : c < 1) :
    ((Real.Gamma (a + b) / (Real.Gamma a * Real.Gamma b) * incompleteBeta a b x : ℝ) : ℂ) =
      (x ^ a * (1 - x) ^ b : ℝ) * (1 / (2 * π) * ∫ y : ℝ,
        (c + Complex.I * y) ^ (-a : ℂ) * (1 - c - Complex.I * y) ^ (-b : ℂ) /
          (c + Complex.I * y - x)) := by
  have hx1 : |x| < 1 := hx.trans hc
  have hpole : ∀ k : ℕ, (a + 1 : ℂ) ≠ -k := Complex.ne_neg_natCast_of_re_pos (by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re]
    linarith)
  have hF := Complex.Gamma_mul_regularizedGaussHGFun (a := a + b) (b := 1) (z := x) hpole
  have hΓ := (Real.Gamma_pos_of_pos ha).ne'
  rw [Complex.integral_vertical_beta_div_sub (a : ℂ) (b := b) (by simpa using hx) hc
    (by simpa using hab), incompleteBeta_eq_hypergeometric_euler ha.le b hx1]
  have hΓa : Complex.Gamma (a + 1) = a * Real.Gamma a := by
    rw [Complex.Gamma_add_one _ (by exact_mod_cast ha.ne'), Complex.Gamma_ofReal]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hΓ' : (Real.Gamma a : ℂ) ≠ 0 := by exact_mod_cast hΓ
  rw [hΓa] at hF
  push_cast [Complex.ofReal_ordinaryHypergeometric, ← Complex.Gamma_ofReal] at hF hΓ' ⊢
  rw [← hF]
  field_simp

/-- **The regularized incomplete beta function as a vertical-line integral** (DLMF 8.17.10): for
`a, b ≥ 0` and `0 ≤ x < c < 1`, with `s = c + iy`,
`I_x(a, b) = x ^ a (1 - x) ^ b (2π)⁻¹ ∫_ℝ s ^ (-a) (1 - s) ^ (-b) / (s - x) dy`. The integral
converges absolutely unless `a = b = 0`, when both sides are `0`. -/
theorem regularizedIncompleteBeta_eq_integral_vertical (ha : 0 ≤ a) (hb : 0 ≤ b) (hx₀ : 0 ≤ x)
    (hx : x < c) (hc : c < 1) :
    (regularizedIncompleteBeta a b x : ℂ) =
      (x ^ a * (1 - x) ^ b : ℝ) * (1 / (2 * π) * ∫ y : ℝ,
        (c + Complex.I * y) ^ (-a : ℂ) * (1 - c - Complex.I * y) ^ (-b : ℂ) /
          (c + Complex.I * y - x)) := by
  have hx1 : x < 1 := hx.trans hc
  have hx' : |x| < c := by rwa [abs_of_nonneg hx₀]
  rcases ha.eq_or_lt with rfl | ha
  · rcases hb.eq_or_lt with rfl | hb
    · -- the Cauchy kernel alone is not integrable, so both sides are `0`
      have h₀ := integral_fourierChar_smul_add_two_pi_I_mul_pow_inv_eq_zero_of_nonpos
        (a := (c - x : ℝ)) (by simpa using hx) 1 le_rfl
      have hcomp := Measure.integral_comp_mul_left
        (fun y : ℝ => (c + Complex.I * y - x : ℂ)⁻¹) (2 * π)
      have hint : ∫ y : ℝ, (c + Complex.I * y - x : ℂ)⁻¹ = 0 := by
        refine (smul_eq_zero.1 (hcomp.symm.trans (.trans ?_ h₀))).resolve_left (by positivity)
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp only [mul_zero, AddChar.map_zero_eq_one, one_smul, pow_one]
        push_cast
        ring
      simp [hint]
    · -- `𝐅(b, 1; 1; x) = (1 - x) ^ (-b)`
      have hF := Complex.regularizedGaussHGFun_eq_one_sub_cpow_neg_div_Gamma (b : ℂ) 1
        (z := x) (by simpa [abs_of_nonneg hx₀] using hx1)
      have hpow : ((1 - x : ℝ) : ℂ) ^ (b : ℂ) ≠ 0 :=
        Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by exact_mod_cast hb.ne') |>.2
          (by exact_mod_cast (sub_pos.2 hx1).ne')
      have hΓ : Complex.Gamma b ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hb)
      rw [Complex.Gamma_one, div_one] at hF
      rw [Complex.integral_vertical_beta_div_sub _ (by simpa using hx') hc (by simpa using hb),
        regularizedIncompleteBeta_zero_left hb hx₀]
      push_cast [Complex.ofReal_cpow (sub_pos.2 hx1).le] at hpow ⊢
      simp only [zero_add, hF, Complex.cpow_neg, Real.rpow_zero, Complex.ofReal_one, one_mul]
      field_simp
  · rw [← Gamma_div_mul_incompleteBeta_eq_integral_vertical ha (by positivity) hx' hc]
    rcases hb.eq_or_lt with rfl | hb
    · simp
    · rw [regularizedIncompleteBeta_eq_incompleteBeta_div_of_mem_Icc ha hb ⟨hx₀, hx1.le⟩,
        ProbabilityTheory.beta]
      congr 1
      field_simp

end TauCeti
