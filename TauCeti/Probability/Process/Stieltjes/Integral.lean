/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Stieltjes.Basic
public import TauCeti.Probability.Process.Predictable.Basic
public import TauCeti.Probability.Process.TimeIntegral
import TauCeti.MeasureTheory.Measure.Stieltjes.Basic

/-!
# Progressive signed Stieltjes integrals

Integrating a strongly progressive Banach-valued process against an adapted increasing
right-continuous process preserves strong progressivity on the original filtration.
The assertion concerns ordinary pathwise Bochner integrals, including their zero value
for nonintegrable sections; it requires no moment bounds or usual conditions.

On `ℝ≥0`, when the increasing paths are continuous after `a` and the integrand is pathwise locally
integrable, the accumulated integral has continuous paths. For almost-sure hypotheses, a predictable
indistinguishable representative is selected on the raw filtration. This gives measurable
continuous finite-variation terms for stochastic change-of-variables formulas without
requiring the signed integrand to be nonnegative or continuous.

Strong progressivity is proved for a process `A` with increasing right-continuous paths and the
measures `TauCeti.stieltjesMeasureOfMono (A · ω)`, on any time order with compact closed intervals
and a second-countable order topology, such as `ℕ`, `ℝ≥0` or `ℝ`. The increasing paths may instead
be supplied as native `StieltjesFunction`s, with the measures
`StieltjesFunction.toMeasure`, which are Mathlib's on a dense order. The
interval `(a,t]` excludes an initial atom and retains terminal jumps. Continuity of the integral
on `ℝ≥0` requires continuity of the integrator only on `(a,∞)`; the progressivity result permits
jumps everywhere.

## References

* P. Protter, *Stochastic Integration and Differential Equations*, second edition,
  Springer, 2005, Chapter I (finite-variation processes).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti TopologicalSpace
open scoped Topology NNReal

namespace MeasureTheory

variable {Ω R E : Type*} {mΩ : MeasurableSpace Ω}
  [LinearOrder R] [TopologicalSpace R] [OrderTopology R] [CompactIccSpace R]
  [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ℱ : Filtration R mΩ} {A : R → Ω → ℝ} {H : R → Ω → E}

/-- Pathwise Bochner integration over `(a, t]` against the Stieltjes measures of an adapted process
with increasing right-continuous paths preserves strong progressivity. The time order may have
gaps. Neither pathwise integrability nor sample moments are needed. -/
theorem IsStronglyProgressive.setIntegral_stieltjesMeasureOfMono
    (hH : IsStronglyProgressive ℱ H) (hA : Adapted ℱ A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (a : R) :
    IsStronglyProgressive ℱ
      (fun t ω ↦ ∫ u in Ioc a t, H u ω ∂(stieltjesMeasureOfMono (A · ω))) := by
  refine hH.integral_Ioc_kernel (fun ω ↦ stieltjesMeasureOfMono (A · ω)) a
    (hA.measurable_restrict_stieltjesMeasureOfMono_Ioc hA_mono hA_rc a) fun T ↦ ?_
  have (ω : Ω) : IsFiniteMeasure ((stieltjesMeasureOfMono (A · ω)).restrict (Ioc a T)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  exact Kernel.isSFiniteKernel_of_isFiniteMeasure _

/-- Pathwise Bochner integration against an adapted increasing right-continuous process
preserves strong progressivity. Neither pathwise integrability nor sample moments are
needed for this measurability assertion. -/
theorem IsStronglyProgressive.setIntegral_stieltjesFunction
    {f : Ω → StieltjesFunction R}
    (hH : IsStronglyProgressive ℱ H) (hf : Adapted ℱ (fun t ω ↦ f ω t)) (a : R) :
    IsStronglyProgressive ℱ (fun t ω ↦ ∫ u in Ioc a t, H u ω ∂(f ω).toMeasure) := by
  simpa only [StieltjesFunction.stieltjesMeasureOfMono_eq]
    using hH.setIntegral_stieltjesMeasureOfMono hf (fun ω ↦ (f ω).mono)
      (fun ω ↦ isRightContinuous_iff_continuousWithinAt_Ici.2 (f ω).right_continuous) a

end MeasureTheory

namespace MeasureTheory.IsStronglyProgressive

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Measure Ω} {f : Ω → StieltjesFunction ℝ≥0} {H : ℝ≥0 → Ω → E}

/-- With every increasing path continuous after `a` and pathwise local integrability, the
actual accumulated Stieltjes integral is predictable on the original filtration. -/
theorem isStronglyPredictable_setIntegral_stieltjesFunction
    (hH : IsStronglyProgressive ℱ H) (hf : Adapted ℱ (fun t ω ↦ f ω t))
    (a : ℝ≥0) (hc : ∀ ω, ContinuousOn (f ω) (Ioi a))
    (hi : ∀ ω T, IntegrableOn (H · ω) (Ioc a T) (f ω).measure) :
    IsStronglyPredictable ℱ (fun t ω ↦ ∫ u in Ioc a t, H u ω ∂(f ω).measure) := by
  have h := (hH.setIntegral_stieltjesFunction hf a).stronglyAdapted
  simp only [StieltjesFunction.toMeasure_eq_measure] at h
  exact h.isStronglyPredictable_of_continuous
    (fun ω ↦ (f ω).continuous_setIntegral_Ioc a (hc ω) (hi ω))

/-- Under almost-sure continuity after `a` and pathwise local integrability, an accumulated
Stieltjes integral admits a predictable, almost-surely continuous indistinguishable representative.
No completeness, right continuity, or moment hypothesis is imposed on the raw basis. -/
theorem exists_isStronglyPredictable_indist_setIntegral_stieltjesFunction
    (hH : IsStronglyProgressive ℱ H) (hf : Adapted ℱ (fun t ω ↦ f ω t))
    (a : ℝ≥0) (hc : ∀ᵐ ω ∂P, ContinuousOn (f ω) (Ioi a))
    (hi : ∀ᵐ ω ∂P, ∀ T, IntegrableOn (H · ω) (Ioc a T) (f ω).measure) :
    ∃ I : ℝ≥0 → Ω → E, IsStronglyPredictable ℱ I ∧
      (∀ᵐ ω ∂P, Continuous (I · ω)) ∧
      I ≡ᵐ[P] (fun t ω ↦ ∫ u in Ioc a t, H u ω ∂(f ω).measure) := by
  by_cases hE : CompleteSpace E
  · let := hE
    have hcont : ∀ᵐ ω ∂P,
        Continuous (fun t ↦ ∫ u in Ioc a t, H u ω ∂(f ω).measure) := by
      filter_upwards [hc, hi] with ω hc hi
      exact (f ω).continuous_setIntegral_Ioc a hc hi
    have h := (hH.setIntegral_stieltjesFunction hf a).stronglyAdapted
    simp only [StieltjesFunction.toMeasure_eq_measure] at h
    exact StronglyAdapted.exists_isStronglyPredictable_indist_of_ae_continuous h hcont
  · exact ⟨fun _ _ ↦ 0, stronglyMeasurable_const, .of_forall fun _ ↦ continuous_const,
      .of_forall fun _ _ ↦ (integral_of_not_completeSpace hE).symm⟩

end MeasureTheory.IsStronglyProgressive
