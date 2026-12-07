/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Calculus.SecondOrderExpansion

/-!
# Entropy at a constant function on a finite state space

The quadratic entropy limit at the constant function one turns log-Sobolev inequalities
into variance bounds. Entropy continuity for the separate strictly positive approximation
argument is available in `TauCeti.MeasureTheory.Integral.Entropy.Finite.Basic`.

The constant-function perturbation follows the strategy of Colin Defant's
[CycleCutoff proof](https://github.com/AxiomMath/CycleCutoff/blob/4e849131d4de455192aaae9ef510b90a1e81fb2b/CycleCutoff/Generator/LsiImpliesPoincare.lean#L60-L130).
This proof computes the coefficient by differentiation and uses the caller's probability measure.
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory

namespace MeasureTheory.Measure

private theorem hasDerivAt_log_add_one_mul_of_eq_one {u v : ℝ → ℝ} {a b t : ℝ}
    (hu : HasDerivAt u a t) (hv : HasDerivAt v b t) (h : u t = 1) :
    HasDerivAt (fun s => (Real.log (u s) + 1) * v s) (a * v t + b) t := by
  simpa only [h, div_one, Real.log_one, zero_add, one_mul] using
    ((hu.log (by simpa only [h] using one_ne_zero)).add_const 1).fun_mul hv

/-- For a probability measure on a finite state space with measurable singletons, the entropy
of `(1 + t f)²` divided by `t²` tends to twice the variance of `f` as nonzero `t` tends to zero. -/
theorem tendsto_entropy_sq_affine_div_sq {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ : Measure S) [IsProbabilityMeasure μ] (f : S → ℝ) :
    Tendsto (fun t : ℝ => μ.entropy (fun x => (1 + t * f x) ^ 2) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (2 * Var[f; μ])) := by
  let := Fintype.ofFinite S
  let w (x : S) := μ.real {x}
  let g (x : S) (t : ℝ) := (1 + t * f x) ^ 2
  let dg (x : S) (t : ℝ) := 2 * (1 + t * f x) * f x
  let m (t : ℝ) := ∑ x, w x * g x t
  let dm (t : ℝ) := ∑ x, w x * dg x t
  let D (t : ℝ) :=
    (∑ x, w x * ((Real.log (g x t) + 1) * dg x t)) - (Real.log (m t) + 1) * dm t
  have hg0 (x : S) : g x 0 = 1 := by simp [g]
  have hm0 : m 0 = 1 := by simp [m, g, w, sum_measureReal_singleton]
  have hg (x : S) (t : ℝ) : HasDerivAt (g x) (dg x t) t := by
    simpa [g, dg] using (((hasDerivAt_id t).mul_const (f x)).const_add 1).fun_pow 2
  have hm (t : ℝ) : HasDerivAt m (dm t) t :=
    HasDerivAt.fun_sum fun x _ ↦ (hg x t).const_mul (w x)
  -- Write entropy as finite sums and differentiate near zero, where the log arguments are nonzero.
  have he (t : ℝ) : μ.entropy (fun x => g x t) =
      (∑ x, w x * (g x t * Real.log (g x t))) - m t * Real.log (m t) := by
    simp only [entropy_def, integral_fintype Integrable.of_finite, smul_eq_mul, w, m]
  have hD : ∀ᶠ t in 𝓝 0, HasDerivAt (fun t => μ.entropy (fun x => g x t)) (D t) t := by
    filter_upwards [eventually_all.2 fun x =>
      (hg x 0).continuousAt.eventually_ne (y := 0) (by simp [hg0]),
      (hm 0).continuousAt.eventually_ne (y := 0) (by simp [hm0])] with t hgt hmt
    simp_rw [he]
    exact (HasDerivAt.fun_sum fun x _ =>
      ((Real.hasDerivAt_mul_log (hgt x)).comp t (hg x t)).const_mul (w x)).sub
        ((Real.hasDerivAt_mul_log hmt).comp t (hm t))
  -- At zero the two log terms contribute six times the second moment and
  -- twice the second moment plus four times the square of the first moment, respectively.
  have hD0 : HasDerivAt D (2 * (2 * Var[f; μ])) 0 := by
    let firstMoment := ∑ x, w x * f x
    let secondMoment := ∑ x, w x * f x ^ 2
    have hvar : Var[f; μ] = secondMoment - firstMoment ^ 2 := by
      simp only [variance_eq_sub (MemLp.of_discrete : MemLp f 2 μ), integral_fintype
        Integrable.of_finite, Pi.pow_apply, smul_eq_mul, secondMoment, firstMoment, w]
    have sum_scale (c : ℝ) (p : S → ℝ) : ∑ x, w x * (c * p x) = c * ∑ x, w x * p x := by
      simp only [Finset.mul_sum, mul_left_comm (w _) c]
    have hdg0 (x : S) : dg x 0 = 2 * f x := by simp [dg]
    have hdm0 : dm 0 = 2 * firstMoment := by simpa only [dm, hdg0] using sum_scale 2 f
    have hdg (x : S) : HasDerivAt (dg x) (2 * f x ^ 2) 0 := by
      simpa only [dg, id_eq, one_mul, pow_two, mul_assoc] using
        ((((hasDerivAt_id (0 : ℝ)).mul_const (f x)).const_add 1).mul_const (f x)).const_mul 2
    have hdm : HasDerivAt dm (∑ x, w x * (2 * f x ^ 2)) 0 :=
      HasDerivAt.fun_sum fun x _ ↦ (hdg x).const_mul (w x)
    refine ((HasDerivAt.fun_sum (u := univ) fun x _ =>
      (hasDerivAt_log_add_one_mul_of_eq_one (hg x 0) (hdg x) (hg0 x)).const_mul (w x)).sub
        (hasDerivAt_log_add_one_mul_of_eq_one (hm 0) hdm hm0)).congr_deriv ?_
    have hlogSum : ∑ x, w x * ((2 * f x) * (2 * f x) + 2 * f x ^ 2) = 6 * secondMoment := by
      simp only [secondMoment, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp only [hdg0, hdm0, hlogSum, sum_scale 2 (fun x => f x ^ 2), hvar]
    ring
  -- The value and first derivative vanish, so the limit is half the second derivative.
  exact hD0.tendsto_div_sq_nhdsNE hD (by simp) (by simp [D, g, hm0, dm])

end MeasureTheory.Measure
