/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
public import TauCeti.Probability.Process.Predictable.Basic
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.Kernel.Finite
import TauCeti.Topology.Order.Cadlag

/-!
# Predictability of integrals against predictable increasing processes

Let `W` be a predictable process with nondecreasing right-continuous paths, and let `H` be a
predictable process with values in a normed space. The integral process
`t ↦ ∫ s in Ioc a t, H s ω ∂dW(ω)` is predictable, where `dW(ω)` is the Stieltjes measure of the
path of `W`. The time index is a linear order with a bottom element, a second-countable order
topology and compact closed intervals. It may have gaps, as `ℕ` has. The filtration need not be
complete or right-continuous.

Neither continuity of the paths nor integrability of `H` is assumed: at the points where `H · ω` is
not integrable on `(a, t]`, the Bochner integral is `0`.

## Main statements

* `MeasureTheory.IsStronglyPredictable.measurable_restrict_stieltjesMeasureOfMono_Ioc`: for `W` as
  above, the restriction of `dW(ω)` to `(a, t]` depends on `(t, ω)` in a predictable way.
* `MeasureTheory.IsStronglyPredictable.setIntegral_stieltjesMeasureOfMono`: the integral process is
  predictable.

## References

* C. Dellacherie, P.-A. Meyer, *Probabilities and Potential B*, North-Holland, 1982, Chapter VI.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §15.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti

namespace MeasureTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι]
  [MeasurableSpace ι] [BorelSpace ι] {𝓕 : Filtration ι mΩ} {W : ι → Ω → ℝ}

/-- For a predictable process `W` with nondecreasing right-continuous paths, the restriction to
`(a, t]` of the Stieltjes measure of the path `W · ω` is a predictable function of `(t, ω)`. -/
theorem IsStronglyPredictable.measurable_restrict_stieltjesMeasureOfMono_Ioc
    (hW : IsStronglyPredictable 𝓕 W) (hW_mono : ∀ ω, Monotone (W · ω))
    (hW_rc : ∀ ω, IsRightContinuous (W · ω)) (a : ι) :
    Measurable[𝓕.predictable] fun p : ι × Ω ↦
      (stieltjesMeasureOfMono (W · p.2)).restrict (Ioc a p.1) := by
  let : MeasurableSpace (ι × Ω) := 𝓕.predictable
  -- `(a, t]` is the part after `a` of the mass of the path stopped at `t`
  have h_eq (p : ι × Ω) : (stieltjesMeasureOfMono (W · p.2)).restrict (Ioc a p.1)
      = (stieltjesMeasureOfMono fun s ↦ W (min s p.1) p.2).restrict (Ioi a) := by
    rw [(hW_mono p.2).stieltjesMeasureOfMono_comp_min (hW_rc p.2),
      Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Iic]
  have h_min (c : ι) : Monotone fun s ↦ min s c := fun _ _ h ↦ min_le_min_right c h
  have h_meas : Measurable fun p : ι × Ω ↦ stieltjesMeasureOfMono fun s ↦ W (min s p.1) p.2 := by
    refine measurable_stieltjesMeasureOfMono (X := fun s (p : ι × Ω) ↦ W (min s p.1) p.2)
      (fun s ↦ ?_) (fun p ↦ (hW_mono p.2).comp (h_min p.1))
      fun p ↦ (hW_rc p.2).comp_monotone (h_min p.1)
        (continuous_id.min continuous_const).isRightContinuous
    exact hW.stronglyMeasurable_uncurry.measurable.comp
      (𝓕.measurable_min_prodMk_predictable.comp measurable_prodMk_right)
  simp_rw [h_eq]
  exact ((⟨_, h_meas⟩ : Kernel (ι × Ω) ι).restrict measurableSet_Ioi).measurable

/-- **Predictability of the integral process.** Let `W` be a predictable process with nondecreasing
right-continuous paths, and `H` a predictable process. Then the process
`∫ s in Ioc a t, H s ω ∂dW(ω)` is predictable. -/
theorem IsStronglyPredictable.setIntegral_stieltjesMeasureOfMono {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : ι → Ω → E} (hH : IsStronglyPredictable 𝓕 H)
    (hW : IsStronglyPredictable 𝓕 W) (hW_mono : ∀ ω, Monotone (W · ω))
    (hW_rc : ∀ ω, IsRightContinuous (W · ω)) (a : ι) :
    IsStronglyPredictable 𝓕 fun t ω ↦
      ∫ s in Ioc a t, H s ω ∂stieltjesMeasureOfMono (W · ω) := by
  let : MeasurableSpace (ι × Ω) := 𝓕.predictable
  let κ : Kernel (ι × Ω) ι := ⟨_, hW.measurable_restrict_stieltjesMeasureOfMono_Ioc hW_mono hW_rc a⟩
  have (p : ι × Ω) : IsFiniteMeasure (κ p) :=
    isFiniteMeasure_restrict.2 (stieltjesMeasureOfMono_Ioc_ne_top _ _ _)
  have : IsSFiniteKernel κ := κ.isSFiniteKernel_of_isFiniteMeasure
  -- on `(a, t]` the integrand is `H` stopped at `t`, which is jointly measurable
  have h := StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
    (hH.stronglyMeasurable_uncurry.comp_measurable 𝓕.measurable_min_prodMk_predictable)
  refine .of_stronglyMeasurable_uncurry ?_
  convert h using 1
  ext ⟨t, ω⟩
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
    simp only [Function.comp_apply, Function.uncurry_apply_pair, min_eq_left hs.2]

end MeasureTheory
