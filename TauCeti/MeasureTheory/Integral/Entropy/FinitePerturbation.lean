/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Analysis.SpecialFunctions.Log.Deriv

/-!
# Entropy at a constant function on a finite state space

The quadratic entropy limit at the constant function one turns log-Sobolev inequalities
into variance bounds. Entropy continuity for the separate strictly positive approximation
argument is available in `TauCeti.MeasureTheory.Integral.Entropy.Finite`.

The constant-function perturbation follows the strategy of Colin Defant's
[CycleCutoff proof](https://github.com/AxiomMath/CycleCutoff/blob/4e849131d4de455192aaae9ef510b90a1e81fb2b/CycleCutoff/Generator/LsiImpliesPoincare.lean#L60-L130).
This proof computes the coefficient by differentiation and uses the caller's probability measure.
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory

namespace MeasureTheory.Measure

private theorem variance_coefficient {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ : Measure S) [IsProbabilityMeasure μ] (f : S → ℝ) :
    2 * (2 * Var[f; μ]) =
      (∑ x, μ.real {x} * ((2 * f x) * (2 * f x) + 2 * f x ^ 2)) -
        ((∑ x, μ.real {x} * (2 * f x)) * (∑ x, μ.real {x} * (2 * f x)) +
          ∑ x, μ.real {x} * (2 * f x ^ 2)) := by
  have hf2 : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2 Integrable.of_finite
  have hvar : Var[f; μ] = (∑ x, μ.real {x} * f x ^ 2) - (∑ x, μ.real {x} * f x) ^ 2 := by
    simp only [variance_eq_sub hf2, integral_fintype Integrable.of_finite,
      Pi.pow_apply, smul_eq_mul]
  have hm : ∑ x, μ.real {x} * (2 * f x) = 2 * ∑ x, μ.real {x} * f x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hs (c : ℝ) : ∑ x, μ.real {x} * (c * f x ^ 2) = c * ∑ x, μ.real {x} * f x ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hpoly (x : ℝ) : (2 * x) * (2 * x) + 2 * x ^ 2 = 6 * x ^ 2 := by ring
  simp_rw [hvar, hpoly, hm, hs]
  ring

/-- For a probability measure on a finite state space, the entropy of `(1 + t f)²` divided by
`t²` tends to twice the variance of `f` as nonzero `t` tends to zero. -/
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
  have hw : ∑ x, w x = 1 := by simp [w, sum_measureReal_singleton]
  have hm0 : m 0 = 1 := by simpa [m, g] using hw
  have hg (x : S) (t : ℝ) : HasDerivAt (g x) (dg x t) t := by
    simpa [g, dg] using (((hasDerivAt_id t).mul_const (f x)).const_add 1).fun_pow 2
  have hm (t : ℝ) : HasDerivAt m (dm t) t :=
    HasDerivAt.fun_sum fun x _ ↦ (hg x t).const_mul (w x)
  have he (t : ℝ) :
      μ.entropy (fun x => g x t) =
        (∑ x, w x * (g x t * Real.log (g x t))) - m t * Real.log (m t) := by
    simp only [entropy_def, integral_fintype Integrable.of_finite, smul_eq_mul, w, m]
  have hg_ne (x : S) : ∀ᶠ t in 𝓝 (0 : ℝ), g x t ≠ 0 :=
    (hg x 0).continuousAt.eventually_ne (by simp [g])
  have hm_ne : ∀ᶠ t in 𝓝 (0 : ℝ), m t ≠ 0 :=
    (hm 0).continuousAt.eventually_ne (by simp [hm0])
  have hD : ∀ᶠ t in 𝓝 0, HasDerivAt (fun t => μ.entropy (fun x => g x t)) (D t) t := by
    filter_upwards [eventually_all.2 hg_ne, hm_ne] with t hgt hmt
    simp_rw [he]
    exact (HasDerivAt.fun_sum fun x _ =>
      ((Real.hasDerivAt_mul_log (hgt x)).comp t (hg x t)).const_mul (w x)).sub
        ((Real.hasDerivAt_mul_log hmt).comp t (hm t))
  refine HasDerivAt.tendsto_div_sq_nhdsNE (d := D) ?_ hD ?_ ?_
  · have hdg (x : S) : HasDerivAt (dg x) (2 * f x ^ 2) 0 := by
      have h := ((((hasDerivAt_id (0 : ℝ)).mul_const (f x)).const_add 1).const_mul 2).mul_const
        (f x)
      convert h using 1
      · simp only [dg, id_eq]
      · ring
    have hdm : HasDerivAt dm (∑ x, w x * (2 * f x ^ 2)) 0 :=
      HasDerivAt.fun_sum fun x _ ↦ (hdg x).const_mul (w x)
    have h := (HasDerivAt.fun_sum (u := univ) fun x _ =>
      ((hg x 0).log_add_one_mul_of_eq_one (hdg x) (by simp [g])).const_mul (w x)).sub
        ((hm 0).log_add_one_mul_of_eq_one hdm hm0)
    convert h using 1
    -- At zero the derivative sums reduce to the first and second moments of the observable.
    simpa only [dg, zero_mul, add_zero, mul_one, dm, w] using variance_coefficient μ f
  · simp
  · simp [D, g, hm0, dm]

end MeasureTheory.Measure
