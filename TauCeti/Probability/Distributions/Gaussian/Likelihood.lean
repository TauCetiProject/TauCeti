/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Convex.FiniteMean
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# The likelihood of real Gaussian observations with a common variance

For observations `x i` with means `m i` and a common variance `v`, the Gaussian likelihood
`∏ i, gaussianPDFReal (m i) v (x i)` depends on the means only through the residual sum of squares
`∑ i, (x i - m i) ^ 2`. It decreases in the residual sum of squares, and for a given positive
residual sum of squares `r` of `n` observations it has the unique maximum `v = r / n`. So a
maximum likelihood estimator of the means and the variance minimizes the residual sum of squares
first and then takes the mean of the squared residuals as the variance.

For a nonempty sample of size `n` with common mean `u` and fixed variance `v`, the likelihood
as a function of `u` is proportional to a Gaussian density centred at the sample mean with
variance `v / n`.

## Main results

* `TauCeti.Probability.gaussianPDFReal_lt_of_coe_eq_sq`,
  `TauCeti.Probability.gaussianPDFReal_le_of_coe_eq_sq`,
  `TauCeti.Probability.gaussianPDFReal_eq_iff_of_coe_eq_sq`: as a function of the variance, the
  density of `N(μ, v)` at a point `x ≠ μ` has its maximum at `v = (x - μ) ^ 2`, and only there.
* `TauCeti.Probability.prod_gaussianPDFReal`, `TauCeti.Probability.prod_gaussianPDFReal_eq_pow`:
  the likelihood in terms of the residual sum of squares, and as the `n`-th power of one density.
* `TauCeti.Probability.prod_gaussianPDFReal_eq_mul_gaussianPDFReal` gives the explicit
  factorization of the location likelihood, and
  `TauCeti.Probability.exists_pos_prod_gaussianPDFReal_eq_mul_gaussianPDFReal` shows that it
  is a positive multiple of `gaussianPDFReal (finiteMean ℝ x) (v / n) u`.
* `TauCeti.Probability.prod_gaussianPDFReal_le`,
  `TauCeti.Probability.prod_gaussianPDFReal_eq_iff`: means `m₀` of least positive residual sum of
  squares and the variance `v₀` equal to the mean of the squared residuals maximize the
  likelihood, and the maximum is attained only at means of the same residual sum of squares and at
  the variance `v₀`.
-/

public section

open Finset ProbabilityTheory Real
open scoped NNReal

namespace TauCeti.Probability

/-- The comparison behind the maximum likelihood estimator of the variance: at a point `x ≠ μ` the
density of `N(μ, v)` is, for `v ≠ (x - μ) ^ 2`, smaller than that of `N(μ, (x - μ) ^ 2)`. -/
theorem gaussianPDFReal_lt_of_coe_eq_sq {μ x : ℝ} {s v : ℝ≥0} (hs : (s : ℝ) = (x - μ) ^ 2)
    (hx : x ≠ μ) (hv : v ≠ s) : gaussianPDFReal μ v x < gaussianPDFReal μ s x := by
  have hs0 : 0 < (s : ℝ) := hs ▸ sq_pos_of_ne_zero (sub_ne_zero.2 hx)
  have hs0' : s ≠ 0 := (NNReal.coe_pos.1 hs0).ne'
  rcases eq_or_ne v 0 with rfl | hv0
  · simpa only [gaussianPDFReal_zero_var, Pi.zero_apply] using gaussianPDFReal_pos μ s x hs0'
  have hv0' : 0 < (v : ℝ) := NNReal.coe_pos.2 (pos_of_ne_zero hv0)
  refine (Real.log_lt_log_iff (gaussianPDFReal_pos μ v x hv0)
    (gaussianPDFReal_pos μ s x hs0')).1 ?_
  have hlog : Real.log (s / v) < s / v - 1 := by
    refine Real.log_lt_sub_one_of_pos (div_pos hs0 hv0') fun h ↦ hv ?_
    exact (NNReal.coe_injective ((div_eq_one_iff_eq hv0'.ne').1 h)).symm
  rw [Real.log_div hs0.ne' hv0'.ne'] at hlog
  rw [log_gaussianPDFReal, log_gaussianPDFReal, ← hs, Real.log_mul (by positivity) hv0'.ne',
    Real.log_mul (by positivity) hs0.ne']
  have h1 : (s : ℝ) / (2 * v) = s / v / 2 := by ring
  have h2 : (s : ℝ) / (2 * s) = 1 / 2 := by field_simp
  rw [h1, h2]
  linarith

/-- **The Gaussian density as a function of the variance.** At a point `x ≠ μ` the density of
`N(μ, v)` is largest for the variance `(x - μ) ^ 2`. For `v = 0` the density is `0` by
convention. -/
theorem gaussianPDFReal_le_of_coe_eq_sq {μ x : ℝ} {s : ℝ≥0} (hs : (s : ℝ) = (x - μ) ^ 2)
    (hx : x ≠ μ) (v : ℝ≥0) : gaussianPDFReal μ v x ≤ gaussianPDFReal μ s x := by
  rcases eq_or_ne v s with rfl | hv
  · exact le_rfl
  · exact (gaussianPDFReal_lt_of_coe_eq_sq hs hx hv).le

/-- The density of `N(μ, v)` at `x` equals its value at the variance `(x - μ) ^ 2` only for
`v = (x - μ) ^ 2`. For `x = μ` the latter is the variance `0`, at which the density is `0` by
convention. -/
theorem gaussianPDFReal_eq_iff_of_coe_eq_sq {μ x : ℝ} {s v : ℝ≥0} (hs : (s : ℝ) = (x - μ) ^ 2) :
    gaussianPDFReal μ v x = gaussianPDFReal μ s x ↔ v = s := by
  refine ⟨fun h ↦ by_contra fun hv ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases eq_or_ne x μ with rfl | hx
  · obtain rfl : s = 0 := by simpa using hs
    rw [gaussianPDFReal_zero_var, Pi.zero_apply] at h
    exact (gaussianPDFReal_pos x v x hv).ne' h
  · exact (gaussianPDFReal_lt_of_coe_eq_sq hs hx hv).ne h

variable {ι : Type*}

/-- **The Gaussian likelihood.** The product of the densities of `N(m i, v)` at `x i` is
`(2 π v) ^ (-n / 2) exp (-r / (2 v))`, with `n` the number of observations and `r` the residual sum
of squares. -/
theorem prod_gaussianPDFReal (s : Finset ι) (m x : ι → ℝ) (v : ℝ≥0) :
    ∏ i ∈ s, gaussianPDFReal (m i) v (x i) =
      (√(2 * π * v))⁻¹ ^ #s * rexp (-(∑ i ∈ s, (x i - m i) ^ 2) / (2 * v)) := by
  simp only [gaussianPDFReal_def, prod_mul_distrib, prod_const, ← Real.exp_sum, ← sum_div,
    sum_neg_distrib]

/-- The Gaussian location likelihood factors into a term depending only on the sample and
a Gaussian density in the location with variance divided by the sample size. -/
theorem prod_gaussianPDFReal_eq_mul_gaussianPDFReal [Fintype ι] [Nonempty ι]
    (v : ℝ≥0) (x : ι → ℝ) (u : ℝ) :
    (∏ i, gaussianPDFReal 0 v (x i - u)) =
      (√(2 * π * v))⁻¹ ^ Fintype.card ι *
        rexp (-(∑ i, (x i - finiteMean ℝ x) ^ 2) / (2 * v)) *
        √(2 * π * ((v : ℝ) / Fintype.card ι)) *
        gaussianPDFReal (finiteMean ℝ x) (v / Fintype.card ι) u := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianPDFReal_zero_var]
  have hsplit :
      -(∑ i, (x i - u) ^ 2) / (2 * v) =
        -(∑ i, (x i - finiteMean ℝ x) ^ 2) / (2 * v) +
          -(u - finiteMean ℝ x) ^ 2 / (2 * ((v : ℝ) / Fintype.card ι)) := by
    rw [sum_sub_finiteMean_sq x u, sub_sq_comm (finiteMean ℝ x) u]
    field_simp
    ring
  simp only [gaussianPDFReal_sub, zero_add]
  rw [prod_gaussianPDFReal Finset.univ (fun _ ↦ u) x v, Finset.card_univ,
    hsplit, Real.exp_add, gaussianPDFReal_def, NNReal.coe_div, NNReal.coe_natCast]
  field_simp

/-- As a function of location, the likelihood of a Gaussian sample is a positive multiple
of a Gaussian density centred at the sample mean. At zero variance both sides vanish
by the convention for `gaussianPDFReal`. -/
theorem exists_pos_prod_gaussianPDFReal_eq_mul_gaussianPDFReal
    [Fintype ι] [Nonempty ι]
    (v : ℝ≥0) (x : ι → ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ, (∏ i, gaussianPDFReal 0 v (x i - u)) =
      c * gaussianPDFReal (finiteMean ℝ x) (v / Fintype.card ι) u := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨1, one_pos, fun u ↦ by simp [gaussianPDFReal_zero_var]⟩
  exact ⟨_, by positivity, prod_gaussianPDFReal_eq_mul_gaussianPDFReal v x⟩

/-- The Gaussian likelihood of `n` observations is the `n`-th power of the density of `N(0, v)`
at the root of the mean of the squared residuals. -/
theorem prod_gaussianPDFReal_eq_pow (s : Finset ι) (m x : ι → ℝ) (v : ℝ≥0) :
    ∏ i ∈ s, gaussianPDFReal (m i) v (x i) =
      gaussianPDFReal 0 v √((∑ i ∈ s, (x i - m i) ^ 2) / #s) ^ #s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hn : (#s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.card_ne_zero
  rw [prod_gaussianPDFReal, gaussianPDFReal_def, mul_pow, ← Real.exp_natCast_mul, sub_zero,
    Real.sq_sqrt (div_nonneg (sum_nonneg fun i _ ↦ sq_nonneg _) (Nat.cast_nonneg _))]
  congr 2
  field_simp

variable {s : Finset ι} {m₀ m x : ι → ℝ} {v₀ v : ℝ≥0}

/-- The comparison behind `prod_gaussianPDFReal_le` and `prod_gaussianPDFReal_eq_iff`. -/
private theorem prod_gaussianPDFReal_aux (h₀ : 0 < ∑ i ∈ s, (x i - m₀ i) ^ 2)
    (hv₀ : (v₀ : ℝ) = (∑ i ∈ s, (x i - m₀ i) ^ 2) / #s)
    (hm : ∑ i ∈ s, (x i - m₀ i) ^ 2 ≤ ∑ i ∈ s, (x i - m i) ^ 2) :
    ∏ i ∈ s, gaussianPDFReal (m i) v (x i) ≤ ∏ i ∈ s, gaussianPDFReal (m₀ i) v₀ (x i) ∧
      (∏ i ∈ s, gaussianPDFReal (m i) v (x i) = ∏ i ∈ s, gaussianPDFReal (m₀ i) v₀ (x i) →
        ∑ i ∈ s, (x i - m i) ^ 2 = ∑ i ∈ s, (x i - m₀ i) ^ 2 ∧ v = v₀) := by
  have hs : s.Nonempty := nonempty_of_ne_empty fun h ↦ by simp [h] at h₀
  have hn : (0 : ℝ) < #s := Nat.cast_pos.2 hs.card_pos
  rw [prod_gaussianPDFReal_eq_pow, prod_gaussianPDFReal_eq_pow]
  set r₀ := ∑ i ∈ s, (x i - m₀ i) ^ 2
  set r := ∑ i ∈ s, (x i - m i) ^ 2
  have hq₀ : 0 < r₀ / #s := div_pos h₀ hn
  have hq : r₀ / #s ≤ r / #s := by gcongr
  have hsq₀ : √(r₀ / #s) ^ 2 = r₀ / #s := Real.sq_sqrt hq₀.le
  have hsq : √(r / #s) ^ 2 = r / #s := Real.sq_sqrt (hq₀.le.trans hq)
  have hv₀' : (v₀ : ℝ) = (√(r₀ / #s) - 0) ^ 2 := by rw [sub_zero, hsq₀, hv₀]
  have hne : √(r₀ / #s) ≠ 0 := (Real.sqrt_pos.2 hq₀).ne'
  -- first decrease the residual sum of squares, then adjust the variance
  have h1 : gaussianPDFReal 0 v √(r / #s) ≤ gaussianPDFReal 0 v √(r₀ / #s) :=
    gaussianPDFReal_le_of_sq_le (by rwa [sub_zero, sub_zero, hsq₀, hsq])
  have h2 := gaussianPDFReal_le_of_coe_eq_sq hv₀' hne v
  refine ⟨pow_le_pow_left₀ (gaussianPDFReal_nonneg _ _ _) (h1.trans h2) _, fun h ↦ ?_⟩
  replace h := (pow_left_inj₀ (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
    hs.card_ne_zero).1 h
  obtain rfl := (gaussianPDFReal_eq_iff_of_coe_eq_sq hv₀').1 (h2.antisymm (h ▸ h1))
  refine ⟨?_, rfl⟩
  have hv : (0 : ℝ) < v := hv₀ ▸ hq₀
  have hlog := congrArg Real.log h
  simp only [log_gaussianPDFReal, sub_zero, hsq, hsq₀] at hlog
  field_simp at hlog
  linarith

/-- **Maximum likelihood for Gaussian observations with a common variance.** Let the means `m₀` have
a positive residual sum of squares, not larger than that of the means `m`, and let `v₀` be the mean
of the squared residuals of `m₀`. Then the likelihood at `(m, v)` is at most that at `(m₀, v₀)`, for
every variance `v`. For `v = 0` the densities are `0` by convention. -/
theorem prod_gaussianPDFReal_le (h₀ : 0 < ∑ i ∈ s, (x i - m₀ i) ^ 2)
    (hv₀ : (v₀ : ℝ) = (∑ i ∈ s, (x i - m₀ i) ^ 2) / #s)
    (hm : ∑ i ∈ s, (x i - m₀ i) ^ 2 ≤ ∑ i ∈ s, (x i - m i) ^ 2) :
    ∏ i ∈ s, gaussianPDFReal (m i) v (x i) ≤ ∏ i ∈ s, gaussianPDFReal (m₀ i) v₀ (x i) :=
  (prod_gaussianPDFReal_aux h₀ hv₀ hm).1

/-- **Uniqueness in the maximum likelihood for Gaussian observations with a common variance.** Let
the means `m₀` have a positive residual sum of squares, not larger than that of the means `m`, and
let `v₀` be the mean of the squared residuals of `m₀`. Then the likelihood at `(m, v)` equals that
at `(m₀, v₀)` if and only if `m` has the same residual sum of squares as `m₀` and `v = v₀`. -/
theorem prod_gaussianPDFReal_eq_iff (h₀ : 0 < ∑ i ∈ s, (x i - m₀ i) ^ 2)
    (hv₀ : (v₀ : ℝ) = (∑ i ∈ s, (x i - m₀ i) ^ 2) / #s)
    (hm : ∑ i ∈ s, (x i - m₀ i) ^ 2 ≤ ∑ i ∈ s, (x i - m i) ^ 2) :
    ∏ i ∈ s, gaussianPDFReal (m i) v (x i) = ∏ i ∈ s, gaussianPDFReal (m₀ i) v₀ (x i) ↔
      ∑ i ∈ s, (x i - m i) ^ 2 = ∑ i ∈ s, (x i - m₀ i) ^ 2 ∧ v = v₀ := by
  refine ⟨(prod_gaussianPDFReal_aux h₀ hv₀ hm).2, fun ⟨h, hv⟩ ↦ ?_⟩
  rw [prod_gaussianPDFReal, prod_gaussianPDFReal, h, hv]

end TauCeti.Probability
