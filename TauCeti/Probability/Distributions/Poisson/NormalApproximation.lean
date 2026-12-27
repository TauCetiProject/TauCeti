/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.Probability.Distributions.Gaussian.Stein.SizeBias
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.SizeBias

/-!
# Normal approximation of the Poisson law in `W₁`

Let `X` have the Poisson law with rate `r > 0`. Its size-biased law is the law of `X + 1`, a
coupling with the constant increment `1`. In the bound
`TauCeti.Probability.wassersteinEDist_le_of_sizeBias` for size-bias couplings the variance term
therefore vanishes, and the law of `(X - r) / √r` is within `1 / √r` of the standard normal law in
the `1`-Wasserstein distance. In particular the standardized Poisson laws converge to the normal
law in `W₁` as `r → ∞`.

## Main results

* `ProbabilityTheory.HasLaw.wassersteinEDist_map_sub_div_sqrt_poissonMeasure_le`: the bound
  `1 / √r`.
* `TauCeti.Probability.tendsto_wassersteinEDist_map_sub_div_sqrt_poissonMeasure_gaussianReal`: the
  convergence.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Theorem 3.13, p. 23.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti
open scoped NNReal BoundedContinuousFunction

/-- **Normal approximation of the Poisson law.** If `X` has the Poisson law with rate `r > 0`,
then the law of `(X - r) / √r` is within `1 / √r` of the standard normal law in `W₁`. -/
theorem ProbabilityTheory.HasLaw.wassersteinEDist_map_sub_div_sqrt_poissonMeasure_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℝ} {r : ℝ≥0}
    (hX : HasLaw X ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) P) (hr : r ≠ 0) :
    wassersteinEDist 1 (P.map fun ω => (X ω - r) / √r) (gaussianReal 0 1) ≤
      ENNReal.ofReal (1 / √r) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast pos_iff_ne_zero.2 hr
  have hs : 0 < √(r : ℝ) := Real.sqrt_pos.2 hr'
  have := hX.isProbabilityMeasure
  have hmean : P[X] = (r : ℝ) := TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hX
  -- the size-bias identity `E[X f(X)] = r E[f(X + 1)]`
  have hsb (f : ℝ →ᵇ ℝ) : ∫ ω, X ω * f (X ω) ∂P = r * ∫ ω, f (X ω + 1) ∂P := by
    have _ := f.continuous.measurable
    rw [← Function.comp_def (f := fun x => x * f x), ← Function.comp_def (f := fun x => f (x + 1)),
      hX.integral_comp (by fun_prop), hX.integral_comp (by fun_prop),
      integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
    simpa using TauCeti.Probability.integral_natCast_smul_poissonMeasure r fun n => f n
  have key := TauCeti.Probability.wassersteinEDist_le_of_sum_sizeBias (ι := Unit)
    (Xs := fun _ ω => X ω + 1) (a := fun _ => (r : ℝ)) hX.aemeasurable (fun _ => hr'.le)
    (fun _ => by simpa using memLp_const (1 : ℝ)) hs
    ((TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure hX).trans
      (Real.sq_sqrt hr'.le).symm) fun f => by simpa using hsb f
  rw [hmean] at key
  refine key.trans_eq (congrArg ENNReal.ofReal ?_)
  have hv : variance (fun _ : Ω => (r : ℝ)) P = 0 := by simp [variance_eq_integral]
  simp only [add_sub_cancel_left, Finset.univ_unique, Finset.sum_singleton, mul_one, hv]
  simp only [Real.sqrt_zero, mul_zero, zero_div, one_pow, integral_const, probReal_univ,
    smul_eq_mul, mul_one, zero_add]
  rw [pow_succ, Real.sq_sqrt hr'.le]
  field_simp

namespace TauCeti.Probability

/-- **Convergence of standardized Poisson laws.** As the rate `r` tends to infinity, the law of
`(X - r) / √r` for `X` Poisson of rate `r` converges to the standard normal law in `W₁`. -/
theorem tendsto_wassersteinEDist_map_sub_div_sqrt_poissonMeasure_gaussianReal :
    Tendsto (fun r : ℝ≥0 => wassersteinEDist 1
      ((poissonMeasure r).map fun n : ℕ => ((n : ℝ) - r) / √r) (gaussianReal 0 1))
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun r : ℝ≥0 => ENNReal.ofReal (1 / √r)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((Real.tendsto_sqrt_atTop.comp
      (NNReal.tendsto_coe_atTop.2 tendsto_id)).const_div_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (.of_forall fun _ => zero_le) ((eventually_ne_atTop 0).mono fun r hr => ?_)
  exact (hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
    ).wassersteinEDist_map_sub_div_sqrt_poissonMeasure_le hr

end TauCeti.Probability
