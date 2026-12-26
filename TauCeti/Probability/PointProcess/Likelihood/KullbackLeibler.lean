/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.PointProcess.Finite.Poisson.ConfigLaw
import TauCeti.InformationTheory.KullbackLeibler.WithDensity
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Probability.PointProcess.Finite.Poisson.AbsolutelyContinuous
import TauCeti.Probability.PointProcess.Finite.Poisson.Campbell
import TauCeti.Probability.PointProcess.Finite.Poisson.Density

/-!
# Relative entropy of Poisson configurations

For finite intensities on a window with diffuse reference intensity, passing to the Poisson
configuration laws preserves Kullback–Leibler divergence. The mass correction in Mathlib's
`InformationTheory.klDiv` for finite measures is exactly the constant term in the Poisson
log-likelihood ratio. Campbell's formula evaluates the remaining sum over the observed points.
The integrability criterion for this sum also detects infinite relative entropy.

* `TauCeti.llr_poissonConfigLaw` expresses the log-likelihood ratio as a sum over the points,
  using the Poisson density formula `TauCeti.poissonConfigLaw_withDensity_eq`.
* `TauCeti.klDiv_poissonConfigLaw_eq_klDiv_restrict` identifies the two divergences.
* `TauCeti.klDiv_poissonConfigLaw` gives the integral formula in terms of intensity densities
  and includes the case of infinite reference mass.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal NNReal TauCeti.FiniteConfiguration

namespace TauCeti

variable {S : Type*} [MeasurableSpace S] [MeasurableEq S]
  {μ ν : Measure S} {W : Set S}

/-- Under the Poisson law of `ν`, the log-likelihood ratio against the Poisson law of `μ`
is the difference of the window masses plus the sum of the intensity log-likelihood ratios.
Absolute continuity on the window suffices, even if the density vanishes on a set of positive
reference mass. -/
theorem llr_poissonConfigLaw [NullSingletonClass (μ.restrict W)]
    (hμ : μ W ≠ ∞) (hac : ν.restrict W ≪ μ.restrict W) :
    llr (poissonConfigLaw ν W) (poissonConfigLaw μ W) =ᵐ[poissonConfigLaw ν W]
      fun x ↦ μ.real W - ν.real W + ∑ u ∈ x, llr (ν.restrict W) (μ.restrict W) u := by
  rcases eq_or_ne (ν W) ∞ with hν | hν
  · simp [poissonConfigLaw_eq_zero_of_measure_eq_top ν hν, Filter.EventuallyEq]
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hμ
  have : IsFiniteMeasure (ν.restrict W) := isFiniteMeasure_restrict.2 hν
  have := isProbabilityMeasure_poissonConfigLaw μ hμ
  let ρ := fun u ↦ ((ν.restrict W).rnDeriv (μ.restrict W) u).toNNReal
  have hρ : Measurable ρ := (Measure.measurable_rnDeriv _ _).ennreal_toNNReal
  have heq : (μ.restrict W).withDensity (fun u ↦ (ρ u : ℝ≥0∞)) = ν.restrict W :=
    (withDensity_congr_ae (coe_toNNReal_ae_eq (Measure.rnDeriv_lt_top _ _))).trans
      (Measure.withDensity_rnDeriv_eq _ _ hac)
  have hmass : ∫⁻ u in Set.univ, ρ u ∂μ.restrict W = ν W := by
    rw [← withDensity_apply _ MeasurableSet.univ, heq, Measure.restrict_apply_univ]
  -- Use the restricted measures on the whole space, so the window need not be measurable.
  have hdens := poissonConfigLaw_withDensity_eq (μ.restrict W) (W := Set.univ)
    (measure_ne_top _ _) hρ.aemeasurable
  rw [heq, poissonConfigLaw_restrict_univ, poissonConfigLaw_restrict_univ] at hdens
  have hrn := Measure.rnDeriv_withDensity (poissonConfigLaw μ W)
    (measurable_poissonConfigDensity (μ.restrict W) Set.univ hρ)
  rw [← hdens] at hrn
  filter_upwards [(poissonConfigLaw_absolutelyContinuous_of_restrict hμ hac).ae_le hrn,
    ae_forall_mem_poissonConfigLaw ν W (Measure.toReal_rnDeriv_pos hac)] with x hx hpos
  have hn (u) (hu : u ∈ x) : ((ν.restrict W).rnDeriv (μ.restrict W) u).toReal ≠ 0 :=
    (hpos u hu).ne'
  simp only [llr_def]
  rw [hx, poissonConfigDensity_def, hmass, Measure.restrict_apply_univ,
    ENNReal.ofReal_exp_mul_expNeg _ hν]
  simp only [ρ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ENNReal.toReal_prod, ENNReal.coe_toReal, ENNReal.coe_toNNReal_eq_toReal, measureReal_def]
  rw [Real.log_mul (Real.exp_ne_zero _) (Finset.prod_ne_zero_iff.mpr hn), Real.log_exp,
    Real.log_prod hn]

/-- For intensities finite on a window, with diffuse reference intensity there, the divergence
of the Poisson configuration laws equals the divergence of the restricted intensities.
Both divergences are infinite if absolute continuity or log-integrability fails. -/
theorem klDiv_poissonConfigLaw_eq_klDiv_restrict [NullSingletonClass (μ.restrict W)]
    (hμ : μ W ≠ ∞) (hν : ν W ≠ ∞) :
    klDiv (poissonConfigLaw ν W) (poissonConfigLaw μ W) =
      klDiv (ν.restrict W) (μ.restrict W) := by
  by_cases hac : ν.restrict W ≪ μ.restrict W
  swap
  · rw [klDiv_of_not_ac (mt (absolutelyContinuous_restrict_of_poissonConfigLaw hν) hac),
      klDiv_of_not_ac hac]
  have := isProbabilityMeasure_poissonConfigLaw μ hμ
  have := isProbabilityMeasure_poissonConfigLaw ν hν
  have := NullSingletonClass.of_absolutelyContinuous hac
  have hllr := llr_poissonConfigLaw hμ hac
  have hint : Integrable (llr (poissonConfigLaw ν W) (poissonConfigLaw μ W))
      (poissonConfigLaw ν W) ↔ Integrable (llr (ν.restrict W) (μ.restrict W)) (ν.restrict W) := by
    rw [integrable_congr hllr, integrable_const_add_iff, integrable_sum_poissonConfigLaw_iff hν,
      IntegrableOn]
  by_cases hi : Integrable (llr (ν.restrict W) (μ.restrict W)) (ν.restrict W)
  · rw [klDiv_of_ac_of_integrable (poissonConfigLaw_absolutelyContinuous_of_restrict hμ hac)
      (hint.mpr hi), klDiv_of_ac_of_integrable hac hi, integral_congr_ae hllr,
      integral_add (integrable_const _) ((integrable_sum_poissonConfigLaw_iff hν).mpr hi),
      integral_const, integral_sum_poissonConfigLaw hν]
    simp [measureReal_def, add_sub_assoc, add_comm]
  · rw [klDiv_of_not_integrable (mt hint.mp hi), klDiv_of_not_integrable hi]

/-- **Kullback–Leibler divergence of Poisson laws.** For intensities `ρ₁ · μ` and `ρ₀ · μ`
on a measurable window with diffuse `μ`, the divergence is the integral of
`ρ₁ log (ρ₁ / ρ₀) - ρ₁ + ρ₀`. It suffices that `ρ₁` vanish almost everywhere on the zero set
of `ρ₀`, as happens for a strictly positive reference density. Only the first intensity
needs finite mass. For infinite reference mass the reference configuration law is zero and
both sides are infinite. -/
theorem klDiv_poissonConfigLaw (μ : Measure S) {W : Set S} [NullSingletonClass (μ.restrict W)]
    (hW : MeasurableSet W) {ρ₀ ρ₁ : S → ℝ≥0}
    (hρ₀ : AEMeasurable ρ₀ (μ.restrict W)) (hρ₁ : AEMeasurable ρ₁ (μ.restrict W))
    (hac : ∀ᵐ u ∂μ.restrict W, ρ₀ u = 0 → ρ₁ u = 0)
    (hρ₁W : ∫⁻ u in W, ρ₁ u ∂μ ≠ ∞) :
    klDiv (poissonConfigLaw (μ.withDensity fun u ↦ (ρ₁ u : ℝ≥0∞)) W)
        (poissonConfigLaw (μ.withDensity fun u ↦ (ρ₀ u : ℝ≥0∞)) W) =
      ∫⁻ u in W, ENNReal.ofReal
        ((ρ₁ u : ℝ) * Real.log ((ρ₁ u : ℝ) / ρ₀ u) - ρ₁ u + ρ₀ u) ∂μ := by
  let ν₀ := μ.withDensity fun u ↦ (ρ₀ u : ℝ≥0∞)
  let ν₁ := μ.withDensity fun u ↦ (ρ₁ u : ℝ≥0∞)
  have h₀ : ν₀ W = ∫⁻ u in W, ρ₀ u ∂μ := withDensity_apply _ hW
  have h₁ : ν₁ W ≠ ∞ := (withDensity_apply _ hW).trans_ne hρ₁W
  rcases eq_or_ne (ν₀ W) ∞ with htop | hfin
  · have := isProbabilityMeasure_poissonConfigLaw ν₁ h₁
    rw [poissonConfigLaw_eq_zero_of_measure_eq_top _ htop, klDiv_zero_right,
      lintegral_ofReal_mul_log_div_sub_add_eq_top hρ₁ hρ₁W (h₀.symm.trans htop)]
  · have : NullSingletonClass (ν₀.restrict W) := by
      rw [restrict_withDensity hW]
      exact NullSingletonClass.of_absolutelyContinuous (withDensity_absolutelyContinuous _ _)
    rw [klDiv_poissonConfigLaw_eq_klDiv_restrict hfin h₁, restrict_withDensity hW,
      restrict_withDensity hW]
    exact klDiv_withDensity_withDensity hρ₁ hρ₀ hac hρ₁W (h₀.symm.trans_ne hfin)

end TauCeti
