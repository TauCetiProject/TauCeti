/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.Moments
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Norm.Moments

/-!
# Radial moments of the Gaussian

Let `E` be a finite-dimensional real inner product space of dimension `n`, with its volume. This
file evaluates the radial moments of the Gaussian `exp (-b ‖x‖²)`, `b > 0`, for every real exponent
`q > -n`:

`∫ ‖x‖^q exp (-b ‖x‖²) dx = (π / b)^{n/2} (Γ((n + q)/2) / Γ(n/2)) / b^{q/2}`

(`TauCeti.integral_norm_rpow_mul_exp_neg_mul_norm_sq`). For the even powers the quotient of Gamma
values is a polynomial in `n`:

`∫ ‖x‖^{2j} exp (-b ‖x‖²) dx = (π / b)^{n/2} (n/2)_j / b^j`

(`TauCeti.integral_norm_pow_two_mul_mul_exp_neg_mul_norm_sq`), where
`(n/2)_j = (n/2) (n/2 + 1) ⋯ (n/2 + j - 1)` is the rising factorial
(`ascPochhammer ℝ j` evaluated at `n / 2`). For `j = 0` this is Mathlib's Gaussian integral
`GaussianFourier.integral_rexp_neg_mul_sq_norm`, and on `ℝ` it is the one-dimensional moment
`(2j)! √(π / b) / (4^j j! b^j)` of `TauCeti.integral_pow_two_mul_mul_exp_neg_mul_sq`. The formula
also holds in dimension `0`, where both sides are `1` for `j = 0` and `0` otherwise.

Expanding a binomial then gives the Gaussian integrals of the polynomial weights
`(1 + c ‖x‖²)^k`:

`∫ (1 + c ‖x‖²)^k exp (-b ‖x‖²) dx = (π / b)^{n/2} ∑_{j ≤ k} (k choose j) (n/2)_j (c / b)^j`

(`TauCeti.integral_one_add_mul_norm_sq_pow_mul_exp_neg_mul_norm_sq`). These are the squared
Sobolev norms of a Gaussian computed on the Fourier side, where `(1 + ‖ξ‖²)^k` is the weight of the
Bessel-potential space `H^{k,2}`.

## The argument

For `c = (2b)^{-1/2}` and a standard Gaussian vector `x`, the law of `c x` has the density
`(π / b)^{-n/2} exp (-b ‖x‖²)` (`TauCeti.Probability.map_smul_stdGaussian_eq_withDensity_norm`). So
the moment of order `q` is `(π / b)^{n/2} c^q` times the expectation of `‖x‖^q`, which is
`2^{q/2} Γ((n + q)/2) / Γ(n/2)` (`TauCeti.Probability.integral_norm_rpow_stdGaussian`). For `q = 2j`
one has `Γ (n/2 + j) = (n/2)_j Γ (n/2)` (`Real.Gamma_add_natCast_eq_ascPochhammer_eval_mul`).
Integrability of the even moments is read off in polar coordinates
(`MeasureTheory.integrable_fun_norm_addHaar`).

## References

* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed., §2.7
  (integration in polar coordinates and the Gaussian integral).
-/

public section

noncomputable section

open MeasureTheory Module Polynomial ProbabilityTheory
open scoped Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The even radial moments `x ↦ ‖x‖^{2j} exp (-b ‖x‖²)` of a Gaussian are integrable for
`b > 0`. -/
theorem integrable_norm_pow_two_mul_mul_exp_neg_mul_norm_sq {b : ℝ} (hb : 0 < b) (j : ℕ) :
    Integrable fun x : E ↦ ‖x‖ ^ (2 * j) * Real.exp (-b * ‖x‖ ^ 2) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact (integrable_const (‖(0 : E)‖ ^ (2 * j) * Real.exp (-b * ‖(0 : E)‖ ^ 2))).congr
      (.of_forall fun x ↦ by rw [Subsingleton.elim x 0])
  · refine (integrable_fun_norm_addHaar (volume : Measure E)
      (f := fun r : ℝ ↦ r ^ (2 * j) * Real.exp (-b * r ^ 2))).2 ?_
    refine ((integrableOn_Ioi_pow_mul_exp_neg_mul_sq_iff (finrank ℝ E - 1 + 2 * j)).2 hb).congr_fun
      (fun r _ ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul, pow_add]
    ring

/-- For `b > 0`, the function `x ↦ K * exp (-b ‖x‖²) * (a + M ‖x‖²)` is integrable. -/
theorem integrable_mul_exp_neg_mul_sq_norm_mul_add {b : ℝ} (hb : 0 < b) (K a M : ℝ) :
    Integrable fun x : E ↦ K * Real.exp (-b * ‖x‖ ^ 2) * (a + M * ‖x‖ ^ 2) := by
  have h := integrable_norm_pow_two_mul_mul_exp_neg_mul_norm_sq (E := E) hb
  refine ((h 0).const_mul (K * a)).add ((h 1).const_mul (K * M)) |>.congr (.of_forall fun x ↦ ?_)
  simp only [mul_zero, pow_zero, mul_one, Pi.add_apply]
  ring

/-- **The radial moments of a Gaussian.** On a real inner product space of dimension `n`, for
`b > 0` and a real exponent `q > -n`,
`∫ ‖x‖^q exp (-b ‖x‖²) dx = (π / b)^{n/2} (Γ((n + q)/2) / Γ(n/2)) / b^{q/2}`. -/
theorem integral_norm_rpow_mul_exp_neg_mul_norm_sq {b q : ℝ} (hb : 0 < b)
    (hq : -(finrank ℝ E : ℝ) < q) :
    ∫ x : E, ‖x‖ ^ q * Real.exp (-b * ‖x‖ ^ 2) =
      (π / b) ^ (finrank ℝ E / 2 : ℝ) *
        (Real.Gamma ((finrank ℝ E + q) / 2) / Real.Gamma (finrank ℝ E / 2)) / b ^ (q / 2) := by
  -- Up to a constant, the weight is the density of the multiple `c x` of a standard Gaussian `x`.
  set c : ℝ := (√(2 * b))⁻¹ with hcdef
  have hc : 0 < c := by positivity
  have hsq : c ^ 2 = (2 * b)⁻¹ := by rw [hcdef, inv_pow, Real.sq_sqrt (by positivity)]
  have hconst : 2 * π * c ^ 2 = π / b := by rw [hsq]; field_simp
  have hexp (x : E) : -‖x‖ ^ 2 / (2 * c ^ 2) = -b * ‖x‖ ^ 2 := by rw [hsq]; field_simp
  have hcq : c ^ q = (2 ^ (q / 2) * b ^ (q / 2))⁻¹ := by
    rw [hcdef, Real.inv_rpow (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      ← Real.mul_rpow two_pos.le hb.le, one_div_mul_eq_div]
  have h : ∫ x, ‖x‖ ^ q ∂(stdGaussian E).map (c • ·) = c ^ q * ∫ x, ‖x‖ ^ q ∂stdGaussian E := by
    have hm : Measurable fun x : E ↦ ‖x‖ ^ q := by fun_prop
    rw [integral_map (by fun_prop) hm.aestronglyMeasurable, ← integral_const_mul]
    simp only [norm_smul, Real.norm_of_nonneg hc.le, Real.mul_rpow hc.le (norm_nonneg _)]
  have hdensity (x : E) : ((2 * π * c ^ 2) ^ (-(finrank ℝ E : ℝ) / 2) *
      Real.exp (-‖x‖ ^ 2 / (2 * c ^ 2))) • ‖x‖ ^ q =
        ((π / b) ^ (finrank ℝ E / 2 : ℝ))⁻¹ * (‖x‖ ^ q * Real.exp (-b * ‖x‖ ^ 2)) := by
    rw [hconst, hexp, neg_div, Real.rpow_neg (by positivity), smul_eq_mul]
    ring
  rw [Probability.map_smul_stdGaussian_eq_withDensity_norm E hc.ne',
    MeasureTheory.integral_withDensity_ofReal (by fun_prop) (.of_forall fun _ ↦ by positivity),
    Probability.integral_norm_rpow_stdGaussian E hq, hcq] at h
  simp only [hdensity, integral_const_mul] at h
  rw [(inv_mul_eq_iff_eq_mul₀ (by positivity)).1 h]
  field_simp

/-- **The even radial moments of a Gaussian.** On a real inner product space of dimension `n`, for
`b > 0`,
`∫ ‖x‖^{2j} exp (-b ‖x‖²) dx = (π / b)^{n/2} (n/2)_j / b^j`,
where `(n/2)_j = (n/2) (n/2 + 1) ⋯ (n/2 + j - 1)` is the rising factorial. -/
theorem integral_norm_pow_two_mul_mul_exp_neg_mul_norm_sq {b : ℝ} (hb : 0 < b) (j : ℕ) :
    ∫ x : E, ‖x‖ ^ (2 * j) * Real.exp (-b * ‖x‖ ^ 2) =
      (π / b) ^ (finrank ℝ E / 2 : ℝ) * (ascPochhammer ℝ j).eval (finrank ℝ E / 2 : ℝ) /
        b ^ j := by
  rcases j.eq_zero_or_pos with rfl | hj
  · simpa using GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) hb
  have hj' : (0 : ℝ) < j := Nat.cast_pos.2 hj
  have h := integral_norm_rpow_mul_exp_neg_mul_norm_sq (E := E) (q := (2 * j : ℕ)) hb
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
  simp only [Real.rpow_natCast] at h
  rw [h, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_cancel_left₀ _ two_ne_zero,
    Real.rpow_natCast]
  rcases (finrank ℝ E).eq_zero_or_pos with h0 | h0
  · simp [h0, hj.ne']
  have hn : (0 : ℝ) < (finrank ℝ E : ℝ) / 2 := by positivity
  rw [Real.Gamma_add_natCast_eq_ascPochhammer_eval_mul (fun m ↦ (hn.trans_le' (by simp)).ne') j,
    mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hn).ne']

/-- **Gaussian integrals of polynomial weights.** On a real inner product space of dimension `n`,
for `b > 0`, every `c` and every `k`,
`∫ (1 + c ‖x‖²)^k exp (-b ‖x‖²) dx = (π / b)^{n/2} ∑_{j ≤ k} (k choose j) (n/2)_j (c / b)^j`,
where `(n/2)_j` is the rising factorial. -/
theorem integral_one_add_mul_norm_sq_pow_mul_exp_neg_mul_norm_sq {b : ℝ} (hb : 0 < b) (c : ℝ)
    (k : ℕ) :
    ∫ x : E, (1 + c * ‖x‖ ^ 2) ^ k * Real.exp (-b * ‖x‖ ^ 2) =
      (π / b) ^ (finrank ℝ E / 2 : ℝ) * ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (ascPochhammer ℝ j).eval (finrank ℝ E / 2 : ℝ) * (c / b) ^ j := by
  have hexpand : (fun x : E ↦ (1 + c * ‖x‖ ^ 2) ^ k * Real.exp (-b * ‖x‖ ^ 2)) =
      fun x ↦ ∑ j ∈ Finset.range (k + 1),
        (k.choose j * c ^ j) * (‖x‖ ^ (2 * j) * Real.exp (-b * ‖x‖ ^ 2)) := by
    ext x
    rw [add_comm, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, mul_pow, pow_mul]
    ring
  rw [hexpand, integral_finsetSum _ fun j _ ↦
      (integrable_norm_pow_two_mul_mul_exp_neg_mul_norm_sq hb j).const_mul _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_norm_pow_two_mul_mul_exp_neg_mul_norm_sq hb j, div_pow]
  field_simp

end TauCeti
