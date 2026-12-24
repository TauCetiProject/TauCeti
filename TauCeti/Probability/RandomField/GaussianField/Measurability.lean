/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.RandomField.GaussianField.Law
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess

/-!
# Measurability of Gaussian field laws in the mean and the covariance

For a countable index set `D`, the Gaussian field law `TauCeti.gaussianFieldLaw m K` on `D → ℝ`
is a measurable function of its mean `m : D → ℝ` and its covariance `K : D → D → ℝ`. So a Gaussian
field with a random covariance can be formed as a mixture, without choosing a square root of the
covariance.

## Main results

* `TauCeti.IsGaussianFieldLaw.map_restrict`: the marginals of a Gaussian field law on finite index
  sets are `TauCeti.Probability.gaussianProjectiveFamily`.
* `TauCeti.measurable_gaussianFieldLaw`: for countable `D`, the map `(m, K) ↦ gaussianFieldLaw m K`
  is measurable.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {D : Type*} {m : D → ℝ} {K : D → D → ℝ} {μ : Measure (D → ℝ)}

/-- The marginal of a Gaussian field law on a finite index set `I` is the Gaussian law on `I → ℝ`
with the restricted mean and covariance. -/
theorem IsGaussianFieldLaw.map_restrict [DecidableEq D] (h : IsGaussianFieldLaw m K μ)
    (I : Finset D) : μ.map I.restrict = Probability.gaussianProjectiveFamily m K I := by
  have hlim := h.isGaussianProcess.isProjectiveLimit_map_multivariateGaussian aemeasurable_id I
  simpa only [id_eq, h.integral_eval, h.covariance_eval, Measure.map_id'] using hlim

/-- **The Gaussian field law depends measurably on its mean and covariance.** For a countable index
set `D`, the map `(m, K) ↦ gaussianFieldLaw m K` is measurable. It is defined for every `K`, with
the Dirac mass at `m` as its value where `K` is not positive semidefinite. -/
@[fun_prop]
theorem measurable_gaussianFieldLaw [Countable D] :
    Measurable fun p : (D → ℝ) × (D → D → ℝ) ↦ gaussianFieldLaw p.1 p.2 := by
  classical
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders fun t ht ↦ ?_
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders t).mp ht
  -- The marginal on `I` is an explicit measurable function of the restricted mean and covariance.
  have hfin : Measurable fun p : (D → ℝ) × (D → D → ℝ) ↦
      Probability.gaussianProjectiveFamily p.1 p.2 I := by
    simp only [Probability.gaussianProjectiveFamily_def]
    refine (Measure.measurable_map _ (EuclideanSpace.equiv I ℝ).continuous.measurable).comp
      (measurable_multivariateGaussian.comp (Measurable.prodMk ?_ ?_))
    · exact (WithLp.measurable_toLp 2 _).comp (by fun_prop)
    · exact Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ by
        simp only [Matrix.of_apply]; fun_prop
  have hpsd : MeasurableSet {p : (D → ℝ) × (D → D → ℝ) | (Matrix.of p.2).PosSemidef} :=
    (isClosed_setOfPred_posSemidef (n := D) (R := ℝ)).preimage
      (f := fun p : (D → ℝ) × (D → D → ℝ) ↦ Matrix.of p.2) (by fun_prop) |>.measurableSet
  have hlaw (p : (D → ℝ) × (D → D → ℝ)) : gaussianFieldLaw p.1 p.2 (cylinder I S) =
      if (Matrix.of p.2).PosSemidef then Probability.gaussianProjectiveFamily p.1 p.2 I S
      else Measure.dirac p.1 (cylinder I S) := by
    split_ifs with hp
    · rw [← (isGaussianFieldLaw_gaussianFieldLaw p.1 hp).map_restrict,
        Measure.map_apply I.measurable_restrict hS, cylinder]
    · rw [gaussianFieldLaw_of_not_posSemidef _ hp, gaussianFieldLaw_zero]
  simp only [hlaw]
  exact Measurable.ite hpsd ((Measure.measurable_coe hS).comp hfin)
    ((Measure.measurable_coe (.cylinder I hS)).comp (Measure.measurable_dirac.comp measurable_fst))

end TauCeti
