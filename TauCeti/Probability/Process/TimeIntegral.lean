/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Process.Stopping
import Mathlib.Probability.Kernel.Composition.MapComap

/-!
# Progressive time integrals

Time integration of a strongly progressive process remains strongly progressive on the
original filtration. The integrating measure may depend on the sample, provided its restriction
to each time horizon is an s-finite kernel measurable at that horizon. This applies to signed
and Banach-valued drift integrals, without integrability in the sample variable or usual
conditions on the filtration. The integrals run over all times up to `t`, or over `(a, t]`.
Stopping the integral over all times up to `t` at `τ`, for a measure that does not depend on the
sample, gives the integral over the times up to `t` and up to `τ`
(`MeasureTheory.stoppedProcess_setIntegral_Iic`). The time integral of a process dominated by an
integrable random variable is integrable
(`MeasureTheory.integrable_setIntegral_of_forall_norm_le`).

The integral is the ordinary Bochner integral, including its zero value for nonintegrable
sections. Path regularity requires pathwise integrability; measurability alone makes no
continuity assertion.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Chapter 1, for progressive measurability.
-/

public section

open Set MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-- The process `t ↦ ∫ s in Iic t, H s ∂μ` stopped at `τ` is at time `t` the integral of `H` over
the times `s` with `s ≤ t` and `s ≤ τ`. Neither `H` nor `τ` need be measurable. -/
theorem stoppedProcess_setIntegral_Iic {ι Ω E : Type*} [LinearOrder ι] [Nonempty ι]
    [MeasurableSpace ι] [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure ι) (H : ι → Ω → E)
    (τ : Ω → WithTop ι) (t : ι) (ω : Ω) :
    stoppedProcess (fun t ω ↦ ∫ s in Iic t, H s ω ∂μ) τ t ω =
      ∫ s in {s | s ≤ t ∧ (s : WithTop ι) ≤ τ ω}, H s ω ∂μ := by
  have hset : {s | s ≤ t ∧ (s : WithTop ι) ≤ τ ω} = Iic (min (t : WithTop ι) (τ ω)).untopA := by
    ext s
    rw [mem_Iic, WithTop.le_untopA_iff (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)),
      le_min_iff, WithTop.coe_le_coe, mem_ofPred_eq]
  rw [hset, stoppedProcess]

/-- The integral over a set of times of finite measure of a process dominated on this set by an
integrable random variable is integrable, provided it is almost everywhere strongly measurable. -/
theorem integrable_setIntegral_of_forall_norm_le {ι Ω E : Type*} [MeasurableSpace ι]
    [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {μ : Measure ι}
    {H : ι → Ω → E} {S : Set ι} (hS : μ S ≠ ⊤) {D : Ω → ℝ} (hD : Integrable D P)
    (hHD : ∀ᵐ ω ∂P, ∀ s ∈ S, ‖H s ω‖ ≤ D ω)
    (hm : AEStronglyMeasurable (fun ω ↦ ∫ s in S, H s ω ∂μ) P) :
    Integrable (fun ω ↦ ∫ s in S, H s ω ∂μ) P :=
  (hD.mul_const (μ.real S)).mono' hm
    (hHD.mono fun _ h ↦ norm_setIntegral_le_of_norm_le_const hS.lt_top h)

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Filtration ι ‹MeasurableSpace Ω›} {H : ι → Ω → E}

/-- Integration over all times up to `t` against a sample-dependent measure preserves strong
progressivity if each finite-horizon restriction is an s-finite kernel measurable at that
horizon. No pathwise or expected integrability is required. -/
theorem IsStronglyProgressive.integral_Iic_kernel (hH : IsStronglyProgressive F H)
    (μ : Ω → Measure ι)
    (hμ : ∀ T, Measurable[F T] fun ω ↦ (μ ω).restrict (Iic T))
    (hκ : ∀ T, letI : MeasurableSpace Ω := F T
      IsSFiniteKernel (⟨fun ω ↦ (μ ω).restrict (Iic T), hμ T⟩ : Kernel Ω ι)) :
    IsStronglyProgressive F (fun t ω ↦ ∫ s in Iic t, H s ω ∂μ ω) := by
  intro T
  let : MeasurableSpace Ω := F T
  let κ : Kernel Ω ι := ⟨fun ω ↦ (μ ω).restrict (Iic T), hμ T⟩
  have : IsSFiniteKernel κ := hκ T
  let η : Kernel (Iic T × Ω) ι := κ.prodMkLeft (Iic T)
  have hG : StronglyMeasurable
      ({p : (Iic T × Ω) × ι | p.2 ≤ (p.1.1 : ι)}.indicator
        (fun p ↦ H (min p.2 T) p.1.2)) := by
    have hinput : Measurable (fun p : (Iic T × Ω) × ι ↦
        (⟨min p.2 T, min_le_right _ _⟩, p.1.2) : (Iic T × Ω) × ι → Iic T × Ω) :=
      ((measurable_snd.min measurable_const).subtype_mk).prodMk measurable_fst.snd
    exact ((hH T).comp_measurable hinput).indicator
      (measurableSet_le measurable_snd measurable_fst.fst.subtypeVal)
  have hm := hG.integral_kernel_prod_right' (κ := η)
  convert hm using 1
  ext p
  simp only [η, Kernel.prodMkLeft_apply, κ, Kernel.coe_mk]
  have heq (s : ι) :
      {p : (Iic T × Ω) × ι | p.2 ≤ (p.1.1 : ι)}.indicator
          (fun p ↦ H (min p.2 T) p.1.2) (p, s) =
        (Iic (p.1 : ι)).indicator (fun s ↦ H (min s T) p.2) s :=
    Set.indicator_eq_indicator (by simp) rfl
  simp_rw [heq]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_eq_left.2 (Iic_subset_Iic.2 p.1.prop)]
  exact setIntegral_congr_fun measurableSet_Iic fun s hs ↦ by
    rw [min_eq_left (hs.trans p.1.prop)]

/-- Integration over `(a,t]` against a sample-dependent measure preserves strong
progressivity if each finite-horizon restriction is an s-finite kernel measurable at that
horizon. No pathwise or expected integrability is required. -/
theorem IsStronglyProgressive.integral_Ioc_kernel (hH : IsStronglyProgressive F H)
    (μ : Ω → Measure ι) (a : ι)
    (hμ : ∀ T, Measurable[F T] fun ω ↦ (μ ω).restrict (Ioc a T))
    (hκ : ∀ T, letI : MeasurableSpace Ω := F T
      IsSFiniteKernel (⟨fun ω ↦ (μ ω).restrict (Ioc a T), hμ T⟩ : Kernel Ω ι)) :
    IsStronglyProgressive F (fun t ω ↦ ∫ s in Ioc a t, H s ω ∂μ ω) := by
  have h (T : ι) (ω : Ω) :
      ((μ ω).restrict (Ioi a)).restrict (Iic T) = (μ ω).restrict (Ioc a T) := by
    rw [Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  simpa only [h] using hH.integral_Iic_kernel (fun ω ↦ (μ ω).restrict (Ioi a))
    (by simpa only [h] using hμ) (by simpa only [h] using hκ)

/-- Integrating a strongly progressive process over all times up to `t` preserves strong
progressivity. No pathwise or expected integrability is required for this measurability
assertion. -/
theorem IsStronglyProgressive.integral_Iic (hH : IsStronglyProgressive F H)
    (μ : Measure ι) [SFinite μ] :
    IsStronglyProgressive F (fun t ω ↦ ∫ s in Iic t, H s ω ∂μ) := by
  refine hH.integral_Iic_kernel (fun _ ↦ μ) (fun _ ↦ measurable_const) fun T ↦ ?_
  let : MeasurableSpace Ω := F T
  have heq : (⟨fun _ ↦ μ.restrict (Iic T), measurable_const⟩ : Kernel Ω ι) =
      Kernel.const Ω (μ.restrict (Iic T)) := by
    ext
    simp
  rw [heq]
  infer_instance

/-- Integrating a strongly progressive process over `(a,t]` preserves strong progressivity.
No pathwise or expected integrability is required for this measurability assertion. -/
theorem IsStronglyProgressive.integral_Ioc (hH : IsStronglyProgressive F H)
    (μ : Measure ι) [SFinite μ] (a : ι) :
    IsStronglyProgressive F (fun t ω => ∫ s in Ioc a t, H s ω ∂μ) := by
  have h (t : ι) : (μ.restrict (Ioi a)).restrict (Iic t) = μ.restrict (Ioc a t) := by
    rw [Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  simpa only [h] using hH.integral_Iic (μ.restrict (Ioi a))

end MeasureTheory
