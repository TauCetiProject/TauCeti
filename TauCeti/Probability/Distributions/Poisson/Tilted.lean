/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Poisson.Basic

import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poisson laws as tilted laws of weight sequences

The tilted law `TauCeti.Probability.tiltedLaw w t` of weights `w : ℕ → ℝ≥0∞` has mass
`w_k t^k / ∑ w_j t^j` at `k`. The Poisson laws are the tilted laws of the weights `1/k!`, so they
are closed under tilting, which multiplies the rate by `t`.

## Main results

* `TauCeti.Probability.tiltedLaw_inv_factorial`: the weights `1/k!` tilted at `r` give the
  Poisson law of rate `r`.
* `TauCeti.Probability.tiltedLaw_poissonMeasure`: the Poisson law of rate `r` tilted at `t` is the
  Poisson law of rate `r t`.
* `TauCeti.Probability.poissonMeasure_tilted_mul`: the corresponding statement for Mathlib's
  exponential tilt `Measure.tilted`: tilting the Poisson law of rate `r` by `exp (t * n)` gives
  the Poisson law of rate `r * exp t`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

namespace TauCeti.Probability

/-- The weights `1/k!` tilted at `r` give the Poisson law of rate `r`, since `Φ(r) = e^r`. At
`r = 0` both sides are the point mass at `0`. -/
@[simp]
theorem tiltedLaw_inv_factorial (r : ℝ≥0) :
    tiltedLaw (fun k ↦ ((k ! : ℝ≥0∞))⁻¹) r = poissonMeasure r := by
  have hterm (k : ℕ) : ((k ! : ℝ≥0∞))⁻¹ * (r : ℝ≥0∞) ^ k =
      ENNReal.ofReal ((r : ℝ) ^ k / (k ! : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity)]
    simp only [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]
    rw [div_eq_mul_inv, mul_comm]
  have hsum : Summable fun k : ℕ ↦ (r : ℝ) ^ k / (k ! : ℝ) :=
    (NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).summable
  have hΦ : ∑' k, ((k ! : ℝ≥0∞))⁻¹ * (r : ℝ≥0∞) ^ k =
      ENNReal.ofReal (Real.exp (r : ℝ)) := by
    calc
      ∑' k, ((k ! : ℝ≥0∞))⁻¹ * (r : ℝ≥0∞) ^ k =
          ∑' k, ENNReal.ofReal ((r : ℝ) ^ k / (k ! : ℝ)) := tsum_congr hterm
      _ = ENNReal.ofReal (∑' k, (r : ℝ) ^ k / (k ! : ℝ)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum).symm
      _ = ENNReal.ofReal (Real.exp (r : ℝ)) := by
        rw [(NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).tsum_eq, Real.exp_eq_exp_ℝ]
  apply Measure.ext_of_singleton
  intro k
  rw [tiltedLaw_singleton, hΦ, poissonMeasure_singleton, hterm k,
    ← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
  congr 1
  rw [Real.exp_neg]
  ring

/-- **Tilting a Poisson law scales its rate.** The masses of the Poisson law of rate `r` tilted at
`t` give the Poisson law of rate `r t`. At `t = 0` both sides are the point mass at `0`. -/
@[simp]
theorem tiltedLaw_poissonMeasure (r t : ℝ≥0) :
    tiltedLaw (fun k ↦ poissonMeasure r {k}) t = poissonMeasure (r * t) := by
  -- the weights are `e^(-r)` times those of `tiltedLaw_inv_factorial` at `r t`
  have hterm (k : ℕ) : poissonMeasure r {k} * (t : ℝ≥0∞) ^ k =
      ENNReal.ofReal (Real.exp (-r)) * (((k ! : ℝ≥0∞))⁻¹ * ((r * t : ℝ≥0) : ℝ≥0∞) ^ k) := by
    rw [poissonMeasure_singleton, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (by positivity)]
    simp only [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast, ENNReal.coe_mul, div_eq_mul_inv]
    ring
  rw [← tiltedLaw_inv_factorial (r * t)]
  refine Measure.ext_of_singleton fun k ↦ ?_
  simp only [tiltedLaw_singleton, hterm, ENNReal.tsum_mul_left]
  exact ENNReal.mul_div_mul_left _ _ (by simpa using Real.exp_pos _) ENNReal.ofReal_ne_top

open Real in
/-- **Exponential tilting of a Poisson law scales its rate.** Tilting the native Poisson law of
rate `r` by `exp (t * n)` gives the Poisson law of rate `r * exp t`; at rate zero both sides are the
point mass at `0`. -/
@[simp]
theorem poissonMeasure_tilted_mul (r : ℝ≥0) (t : ℝ) :
    (poissonMeasure r).tilted (fun n ↦ t * n) = poissonMeasure (r * (exp t).toNNReal) := by
  have hZ : ∫ n, exp (t * n) ∂poissonMeasure r = exp (r * (exp t - 1)) := by
    simp [← pgf_poissonMeasure, pgf_exp, mgf]
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [tilted_singleton, hZ, poissonMeasure_singleton, poissonMeasure_singleton,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (exp_pos t).le, mul_pow, ← exp_natCast_mul]
  rw [show -(r * exp t : ℝ) = -r - r * (exp t - 1) by ring, exp_sub, mul_comm (n : ℝ) t]
  field_simp

end TauCeti.Probability
