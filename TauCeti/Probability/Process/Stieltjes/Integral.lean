/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Stieltjes.Basic
public import TauCeti.Probability.Process.IntegrableVariation
public import TauCeti.Probability.Process.Predictable.Basic
public import TauCeti.Probability.Process.TimeIntegral
import TauCeti.MeasureTheory.Measure.Stieltjes.Variation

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
and a second-countable order topology, such as `ℕ`, `ℝ≥0` or `ℝ`. On a dense order the increasing
paths may instead be supplied as native `StieltjesFunction`s, and the measures are Mathlib's. The
interval `(a,t]` excludes an initial atom and retains terminal jumps. Continuity of the integral
on `ℝ≥0` requires continuity of the integrator only on `(a,∞)`; the progressivity result permits
jumps everywhere.

For a real process `W` and integrand paths which after `a` are a.e. strongly measurable and bounded
by a constant for `dW`, the integral over `(a, t]` has integrable variation if the expected mass of
`(a, ∞)` for `dW` is finite (`TauCeti.hasIntegrableVariation_setIntegral_stieltjesMeasureOfMono`),
in particular if `W` has integrable variation
(`TauCeti.HasIntegrableVariation.setIntegral_stieltjesMeasureOfMono`). This needs neither
adaptedness nor compact closed intervals, only a second-countable order topology. Here `dW(ω)` is
`TauCeti.stieltjesMeasureOfMono (W · ω)`, which is `0` unless the path is nondecreasing and
right-continuous: the result has content only for such paths, and does not concern signed Stieltjes
integrals against a general process of integrable variation.

## References

* P. Protter, *Stochastic Integration and Differential Equations*, second edition,
  Springer, 2005, Chapter I (finite-variation processes).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti TopologicalSpace
open scoped Topology NNReal ENNReal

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
theorem IsStronglyProgressive.setIntegral_stieltjesFunction [DenselyOrdered R]
    {f : Ω → StieltjesFunction R}
    (hH : IsStronglyProgressive ℱ H) (hf : Adapted ℱ (fun t ω ↦ f ω t)) (a : R) :
    IsStronglyProgressive ℱ (fun t ω ↦ ∫ u in Ioc a t, H u ω ∂(f ω).measure) := by
  simpa only [StieltjesFunction.stieltjesMeasureOfMono_eq, StieltjesFunction.toMeasure_eq_measure]
    using hH.setIntegral_stieltjesMeasureOfMono hf (fun ω ↦ (f ω).mono)
      (fun ω ↦ isRightContinuous_iff_continuousWithinAt_Ici.2 (f ω).right_continuous) a

end MeasureTheory

namespace TauCeti

variable {Ω R E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [LinearOrder R] [TopologicalSpace R] [OrderTopology R]
  [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {W : R → Ω → ℝ} {g : R → Ω → E}

/-- Suppose that the expected mass of `(a, ∞)` for the measures `stieltjesMeasureOfMono (W · ω)` is
finite, and that for every `ω` the path `g · ω` is a.e. strongly measurable and bounded by a
constant `C` almost everywhere on `(a, ∞)` for this measure. Then the process
`∫ s in Ioc a t, g s ω ∂dW(ω)` has integrable variation. Nothing is assumed about `W` before `a`,
and neither `W` nor `g` needs to be measurable in `ω`.

The measure `dW(ω)` is `0` unless the path `W · ω` is nondecreasing and right-continuous, so the
statement has content only for such paths: it is not about the signed Stieltjes integral against a
general path of bounded variation. For unbounded integrands, see
`TauCeti.hasIntegrableVariation_setIntegral_Ioc`. -/
theorem hasIntegrableVariation_setIntegral_stieltjesMeasureOfMono {a : R} {C : ℝ≥0}
    (hW : ∫⁻ ω, stieltjesMeasureOfMono (W · ω) (Ioi a) ∂P < ∞)
    (hg : ∀ ω, AEStronglyMeasurable (g · ω) ((stieltjesMeasureOfMono (W · ω)).restrict (Ioi a)))
    (hg_le : ∀ ω, ∀ᵐ s ∂(stieltjesMeasureOfMono (W · ω)).restrict (Ioi a), ‖g s ω‖ ≤ C) :
    HasIntegrableVariation
      (fun t ω ↦ ∫ s in Ioc a t, g s ω ∂stieltjesMeasureOfMono (W · ω)) P := by
  refine hasIntegrableVariation_setIntegral_Ioc (fun ω b ↦
    .of_bound (stieltjesMeasureOfMono_Ioc_ne_top _ _ _).lt_top
      ((hg ω).mono_set Ioc_subset_Ioi_self) C
      (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (hg_le ω))) ?_
  refine (lintegral_mono fun ω ↦ (lintegral_mono_ae (g := fun _ ↦ (C : ℝ≥0∞))
    ((hg_le ω).mono fun s hs ↦ eNorm_le_coe.2 (mod_cast hs))).trans_eq
      (setLIntegral_const _ _)).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hW

/-- Let `W` be a process of integrable variation, and suppose that for every `ω` the path `g · ω` is
a.e. strongly measurable and bounded by a constant `C` almost everywhere on `(a, ∞)` for the measure
`stieltjesMeasureOfMono (W · ω)`. Then the process `∫ s in Ioc a t, g s ω ∂dW(ω)` has integrable
variation. The integrand need not be measurable in `ω`.

The measure `dW(ω)` is `0` unless the path `W · ω` is nondecreasing and right-continuous, so the
statement has content only for such paths: it is not about the signed Stieltjes integral against a
general path of bounded variation. -/
theorem HasIntegrableVariation.setIntegral_stieltjesMeasureOfMono
    (hW : HasIntegrableVariation W P) {a : R} {C : ℝ≥0}
    (hg : ∀ ω, AEStronglyMeasurable (g · ω) ((stieltjesMeasureOfMono (W · ω)).restrict (Ioi a)))
    (hg_le : ∀ ω, ∀ᵐ s ∂(stieltjesMeasureOfMono (W · ω)).restrict (Ioi a), ‖g s ω‖ ≤ C) :
    HasIntegrableVariation
      (fun t ω ↦ ∫ s in Ioc a t, g s ω ∂stieltjesMeasureOfMono (W · ω)) P :=
  hasIntegrableVariation_setIntegral_stieltjesMeasureOfMono
    ((lintegral_mono fun ω ↦ (measure_mono (subset_univ _)).trans
      (stieltjesMeasureOfMono_univ_le_eVariationOn (W · ω))).trans_lt
        hW.lintegral_eVariationOn_lt_top) hg hg_le

end TauCeti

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
  exact (hH.setIntegral_stieltjesFunction hf a).stronglyAdapted.isStronglyPredictable_of_continuous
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
    exact StronglyAdapted.exists_isStronglyPredictable_indist_of_ae_continuous
      (hH.setIntegral_stieltjesFunction hf a).stronglyAdapted hcont
  · exact ⟨fun _ _ ↦ 0, stronglyMeasurable_const, .of_forall fun _ ↦ continuous_const,
      .of_forall fun _ _ ↦ (integral_of_not_completeSpace hE).symm⟩

end MeasureTheory.IsStronglyProgressive
