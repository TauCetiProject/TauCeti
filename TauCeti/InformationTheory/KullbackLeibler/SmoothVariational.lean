/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# The Donsker–Varadhan formula over smooth compactly supported functions

On a finite-dimensional real normed space the supremum in the Donsker–Varadhan variational formula
for the relative entropy of two probability measures,

  `klDiv μ ν = sup_f (∫ f dμ - log ∫ exp f dν)`,

is already reached along smooth compactly supported functions `f`. An inequality between relative
entropies that is dual to an inequality for functions can therefore be proved by testing it on
smooth compactly supported functions only, with no regularity assumption on the measures.

A bounded continuous function is the pointwise limit of a uniformly bounded sequence of smooth
compactly supported functions (`Continuous.exists_seq_contDiff_hasCompactSupport_tendsto`), and
both integrals pass to the limit by dominated convergence.

## Main statements

* `TauCeti.klDiv_eq_iSup_contDiff_hasCompactSupport_integral_sub_log_integral_exp`: the
  Donsker–Varadhan formula over smooth compactly supported functions.

## References

* M. D. Donsker and S. R. S. Varadhan, *Asymptotic evaluation of certain Markov process
  expectations for large time. IV*, Comm. Pure Appl. Math. 36 (1983), 183–212.
-/

public section

open Filter InformationTheory MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace TauCeti

variable [MeasurableSpace E] [BorelSpace E]

/-- The **Donsker–Varadhan variational formula over smooth compactly supported functions**: for
probability measures on a finite-dimensional real normed space, `klDiv μ ν` is the supremum of
`∫ f dμ - log ∫ exp f dν` over smooth compactly supported functions `f`. -/
theorem klDiv_eq_iSup_contDiff_hasCompactSupport_integral_sub_log_integral_exp
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv μ ν = ⨆ (f : E → ℝ) (_ : ContDiff ℝ ∞ f) (_ : HasCompactSupport f),
      ENNReal.ofReal (∫ x, f x ∂μ - Real.log (∫ x, Real.exp (f x) ∂ν)) := by
  have := FiniteDimensional.proper_real E
  refine le_antisymm ?_ (iSup₂_le fun f hf ↦ iSup_le fun hfc ↦ ?_)
  · rw [klDiv_eq_iSup_boundedContinuousFunction_integral_sub_log_integral_exp]
    refine iSup_le fun f ↦ ?_
    obtain ⟨g, hg, hgf, hlim⟩ := f.continuous.exists_seq_contDiff_hasCompactSupport_tendsto
    have hgC (n x) : ‖g n x‖ ≤ ‖f‖ + 1 :=
      (hgf n x).trans (add_le_add_left (f.norm_coe_le_norm x) 1)
    have h1 : Tendsto (fun n ↦ ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
      tendsto_integral_of_dominated_convergence _
        (fun n ↦ (hg n).1.continuous.aestronglyMeasurable) (integrable_const (‖f‖ + 1))
        (fun n ↦ ae_of_all _ (hgC n)) (ae_of_all _ hlim)
    have h2 : Tendsto (fun n ↦ ∫ x, Real.exp (g n x) ∂ν) atTop (𝓝 (∫ x, Real.exp (f x) ∂ν)) :=
      tendsto_integral_of_dominated_convergence _
        (fun n ↦ (hg n).1.continuous.rexp.aestronglyMeasurable)
        (integrable_const (Real.exp (‖f‖ + 1)))
        (fun n ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.2 (le_of_abs_le (hgC n x)))
        (ae_of_all _ fun x ↦ (Real.continuous_exp.tendsto _).comp (hlim x))
    have hpos : 0 < ∫ x, Real.exp (f x) ∂ν := integral_exp_pos <|
      integrable_exp_of_ae_abs_le f.continuous.aemeasurable (ae_of_all _ f.norm_coe_le_norm)
    refine le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp
      (h1.sub (h2.log hpos.ne'))) fun n ↦ ?_
    exact le_iSup₂_of_le (g n) (hg n).1 (le_iSup_of_le (hg n).2 le_rfl)
  · obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf.continuous
    exact ofReal_integral_sub_log_integral_exp_le_klDiv
      (.of_bound hf.continuous.aestronglyMeasurable C (ae_of_all _ hC))
      (integrable_exp_of_ae_abs_le hf.continuous.aemeasurable (ae_of_all _ hC))

end TauCeti
