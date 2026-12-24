/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.SizeBias

/-!
# Stein's characterization of the Poisson law

A probability law on `ℕ` is Poisson of rate `r` if and only if it annihilates the Stein
operator `f ↦ (k ↦ r f(k + 1) - k f(k))` on bounded functions. This includes rate zero.

The forward implication integrates `TauCeti.Probability.withDensity_natCast_poissonMeasure`.
For the converse it is enough to test indicators of positive singletons: their Stein integrals
measure exactly the defects in the recurrence of the masses. In particular these tests are
integrable even when the candidate distribution has infinite mean, so the convention that the
Bochner integral vanishes on nonintegrable functions introduces no extra solutions.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Lemma 4.1 (positive rate).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti.Probability

/-- The recurrence `(k + 1) μ{k + 1} = r μ{k}` characterizes the Poisson law among
probability measures on `ℕ`, including at rate zero. -/
theorem eq_poissonMeasure_iff_singleton_recurrence (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (r : ℝ≥0) :
    μ = poissonMeasure r ↔ ∀ k : ℕ, ((k : ℝ) + 1) * μ.real {k + 1} = r * μ.real {k} := by
  refine ⟨fun h ↦ h.symm ▸ add_one_mul_poissonMeasure_real_singleton_add_one r, fun h ↦ ?_⟩
  -- Compare the two mass functions up to a common factor, without dividing by the rate.
  let c := μ.real {0} / Po(r).real {0}
  have hmass (k : ℕ) : μ.real {k} = c * Po(r).real {k} := by
    induction k with
    | zero =>
      exact (div_mul_cancel₀ _ (by rw [poissonMeasure_real_singleton_zero]; positivity)).symm
    | succ k ih =>
      apply mul_left_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0)
      rw [h, ih, mul_left_comm ((k : ℝ) + 1), add_one_mul_poissonMeasure_real_singleton_add_one,
        mul_left_comm]
  have hsum : ∑' k : ℕ, μ.real {k} = 1 := by
    simpa using (integral_countable (μ := μ) (integrable_const (1 : ℝ))).symm
  simp_rw [hmass, poissonMeasure_real_singleton] at hsum
  rw [tsum_mul_left, (hasSum_one_poissonMeasure r).tsum_eq, mul_one] at hsum
  exact ext_iff_measureReal_singleton.mpr fun k ↦ by simpa [hsum] using hmass k

/-- The Stein integral of the indicator of `{j + 1}` is the discrepancy between the two
sides of the Poisson mass recurrence at `j`. No first moment is needed. -/
theorem integral_poissonStein_indicator_singleton (μ : Measure ℕ) [SigmaFinite μ]
    (r : ℝ≥0) (j : ℕ) :
    (∫ k, ((r : ℝ) * ({j + 1} : Set ℕ).indicator 1 (k + 1) -
      (k : ℝ) * ({j + 1} : Set ℕ).indicator 1 k) ∂μ) =
      r * μ.real {j} - ((j : ℝ) + 1) * μ.real {j + 1} := by
  have hshift (k : ℕ) : ({j + 1} : Set ℕ).indicator (1 : ℕ → ℝ) (k + 1) =
      ({j} : Set ℕ).indicator 1 k := by simp [indicator]
  simp_rw [hshift, ← indicator_mul_right _ (fun n : ℕ ↦ (n : ℝ)) (1 : ℕ → ℝ),
    Pi.one_apply, mul_one]
  have hi {f : ℕ → ℝ} {n : ℕ} : Integrable (({n} : Set ℕ).indicator f) μ :=
    (integrable_indicator_iff .of_discrete).2
      (integrableOn_singleton (hx := measure_singleton_lt_top))
  rw [integral_sub (hi.const_mul _) hi, integral_const_mul, integral_indicator_one .of_discrete,
    integral_indicator .of_discrete, integral_singleton]
  simp [mul_comm]

/-- Stein's characterization: a probability law on `ℕ` is Poisson of rate `r` precisely
when the Stein integral vanishes for every bounded real test function. -/
theorem eq_poissonMeasure_iff_integral_stein (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (r : ℝ≥0) :
    μ = poissonMeasure r ↔
      ∀ f : ℕ → ℝ, (∃ C, ∀ k, |f k| ≤ C) →
        ∫ k, ((r : ℝ) * f (k + 1) - (k : ℝ) * f k) ∂μ = 0 := by
  constructor
  · rintro rfl f ⟨C, hC⟩
    have hk : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure r) := by
      simpa using integrable_natCast_rpow_poissonMeasure r 1
    have hb (g : ℕ → ℕ) : ∀ᵐ k ∂poissonMeasure r, ‖f (g k)‖ ≤ C :=
      ae_of_all _ fun k ↦ by simpa using hC (g k)
    rw [integral_sub ((integrable_const _).mul_bdd (by fun_prop) (hb (· + 1)))
      (hk.mul_bdd (by fun_prop) (hb (fun k ↦ k))), integral_const_mul, sub_eq_zero]
    have h := congrArg (fun ν : Measure ℕ ↦ ∫ k, f k ∂ν) (withDensity_natCast_poissonMeasure r)
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp),
      integral_smul_measure, integral_map (by fun_prop) (by fun_prop)] at h
    simpa [smul_eq_mul] using h.symm
  · intro h
    apply (eq_poissonMeasure_iff_singleton_recurrence μ r).2
    intro j
    have htest := h (({j + 1} : Set ℕ).indicator 1) ⟨1, fun k ↦ by
      rw [← Real.norm_eq_abs]
      exact (norm_indicator_le_norm_self _ _).trans (by simp)⟩
    rw [integral_poissonStein_indicator_singleton, sub_eq_zero] at htest
    exact htest.symm

end TauCeti.Probability
