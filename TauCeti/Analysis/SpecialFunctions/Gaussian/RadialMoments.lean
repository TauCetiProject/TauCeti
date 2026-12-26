/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.Moments

/-!
# Radial moments of the Gaussian

Let `E` be a finite-dimensional real inner product space of dimension `n`, with its volume. This
file evaluates the even radial moments of the Gaussian `exp (-b ‖x‖²)`, `b > 0`:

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

In polar coordinates (`MeasureTheory.integral_fun_norm_addHaar`) the moment is
`n |B| ∫_0^∞ r^{n - 1 + 2j} exp (-b r²) dr`, with `|B|` the volume of the unit ball, and the radial
integral is `Γ (n/2 + j) / (2 b^{n/2 + j})` (`TauCeti.integral_Ioi_pow_mul_exp_neg_mul_sq`).
Dividing by the case `j = 0`, which is Mathlib's Gaussian integral, removes `n |B|`, and
`Γ (n/2 + j) = (n/2)_j Γ (n/2)` (`Real.Gamma_add_natCast_eq_ascPochhammer_eval_mul`).

## References

* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed., §2.7
  (integration in polar coordinates and the Gaussian integral).
-/

public section

noncomputable section

open MeasureTheory Module Polynomial Set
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

/-- The radial integral `∫_0^∞ r^{n - 1} r^{2j} exp (-b r²) dr` of the `2j`-th moment, as a
multiple of the one for `j = 0`, in dimension `n ≥ 1`. -/
private theorem integral_Ioi_pow_mul_pow_two_mul_mul_exp_neg_mul_sq {n : ℕ} (hn : 1 ≤ n)
    {b : ℝ} (hb : 0 < b) (j : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (r ^ (2 * j) * Real.exp (-b * r ^ 2)) =
      (ascPochhammer ℝ j).eval (n / 2 : ℝ) / b ^ j *
        ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (r ^ (2 * 0) * Real.exp (-b * r ^ 2)) := by
  have hpow : ∀ i : ℕ, (fun r : ℝ ↦ r ^ (n - 1) * (r ^ (2 * i) * Real.exp (-b * r ^ 2))) =
      fun r ↦ r ^ (n - 1 + 2 * i) * Real.exp (-b * r ^ 2) := fun i ↦ by
    ext r
    rw [pow_add, mul_assoc]
  have harg : ∀ i : ℕ, (((n - 1 + 2 * i : ℕ) : ℝ) + 1) / 2 = n / 2 + i := fun i ↦ by
    rw [Nat.cast_add, Nat.cast_sub hn]
    push_cast
    ring
  have hn2 : (0 : ℝ) < n / 2 := by positivity
  simp only [hpow, integral_Ioi_pow_mul_exp_neg_mul_sq hb, harg, Nat.cast_zero, add_zero,
    Real.Gamma_add_natCast_eq_ascPochhammer_eval_mul
      (fun m ↦ (hn2.trans_le' (by simp)).ne') j,
    Real.rpow_add hb, Real.rpow_natCast]
  field_simp

/-- **The radial moments of a Gaussian.** On a real inner product space of dimension `n`, for
`b > 0`,
`∫ ‖x‖^{2j} exp (-b ‖x‖²) dx = (π / b)^{n/2} (n/2)_j / b^j`,
where `(n/2)_j = (n/2) (n/2 + 1) ⋯ (n/2 + j - 1)` is the rising factorial. -/
theorem integral_norm_pow_two_mul_mul_exp_neg_mul_norm_sq {b : ℝ} (hb : 0 < b) (j : ℕ) :
    ∫ x : E, ‖x‖ ^ (2 * j) * Real.exp (-b * ‖x‖ ^ 2) =
      (π / b) ^ (finrank ℝ E / 2 : ℝ) * (ascPochhammer ℝ j).eval (finrank ℝ E / 2 : ℝ) /
        b ^ j := by
  have hgauss := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) hb
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In dimension `0` the integrand is the constant `0 ^ (2j)` and the volume of `E` is `1`.
    have hconst : ∀ i : ℕ, (fun x : E ↦ ‖x‖ ^ (2 * i) * Real.exp (-b * ‖x‖ ^ 2)) =
        fun _ ↦ (0 : ℝ) ^ (2 * i) := fun i ↦ by
      ext x
      simp [Subsingleton.elim x 0]
    have hvol : volume.real (univ : Set E) = 1 := by
      have h0 := hconst 0
      simp only [mul_zero, pow_zero, one_mul] at h0
      rw [h0, integral_const, smul_eq_mul, mul_one, finrank_zero_of_subsingleton] at hgauss
      simpa using hgauss
    rw [hconst, integral_const, hvol, finrank_zero_of_subsingleton]
    rcases j.eq_zero_or_pos with rfl | hj
    · simp
    · simp [hj.ne', zero_pow (by omega : 2 * j ≠ 0)]
  · have hn : 1 ≤ finrank ℝ E := Module.finrank_pos
    have hpolar : ∀ i : ℕ, ∫ x : E, ‖x‖ ^ (2 * i) * Real.exp (-b * ‖x‖ ^ 2) =
        finrank ℝ E * volume.real (Metric.ball (0 : E) 1) *
          ∫ r in Ioi (0 : ℝ), r ^ (finrank ℝ E - 1) * (r ^ (2 * i) * Real.exp (-b * r ^ 2)) :=
      fun i ↦ by
        rw [integral_fun_norm_addHaar volume (fun r ↦ r ^ (2 * i) * Real.exp (-b * r ^ 2)),
          nsmul_eq_mul, smul_eq_mul, mul_assoc]
        simp only [smul_eq_mul]
    have h0 := hpolar 0
    simp only [mul_zero, pow_zero, one_mul] at h0
    rw [h0] at hgauss
    rw [hpolar j, integral_Ioi_pow_mul_pow_two_mul_mul_exp_neg_mul_sq hn hb j, ← hgauss]
    simp only [mul_zero, pow_zero, one_mul]
    ring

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
