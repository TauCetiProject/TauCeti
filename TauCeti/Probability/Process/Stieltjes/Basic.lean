/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Stieltjes.Basic
public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
public import TauCeti.Probability.Kernel.Finite
public import Mathlib.Probability.Process.Adapted

/-!
# Adapted random Stieltjes measures and integrals

An adapted increasing right-continuous real-valued process gives a random Stieltjes measure. Its
restriction to `(a,t]` is measurable for the original sigma algebra at time `t`. Integrating a
nonnegative progressive process against these measures preserves adaptation, without moment
bounds, completeness or right continuity of the filtration. Infinite integral values are
allowed. The open initial endpoint excludes any initial atom, while terminal jumps are retained.

The results are proved for a process `A` with increasing right-continuous paths and the measures
`TauCeti.stieltjesMeasureOfMono (A · ω)`, on any time order whose closed intervals are compact,
such as `ℕ`, `ℝ≥0` or `ℝ`. When the time order is dense, paths supplied as native Stieltjes
functions give Mathlib's `StieltjesFunction.measure`. Monotonicity and right continuity are assumed
on every path; no unproved repair on a future-measurable null event is used.
These positive random measures are the integrators for the increasing parts of finite-variation
processes.

## References

* P. Protter, *Stochastic Integration and Differential Equations*, second edition, Chapter I.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal

namespace MeasureTheory

variable {Ω R : Type*} {mΩ : MeasurableSpace Ω}
  [LinearOrder R] [TopologicalSpace R] [OrderTopology R] [CompactIccSpace R]
  [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]
  {ℱ : Filtration R mΩ} {A : R → Ω → ℝ}

/-- For an adapted process `A` with increasing right-continuous paths, the restriction to `(a, t]`
of the Stieltjes measure of its paths is measurable in the σ-algebra at time `t`. -/
theorem Adapted.measurable_restrict_stieltjesMeasureOfMono_Ioc (hA : Adapted ℱ A)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (a t : R) :
    Measurable[ℱ t] fun ω ↦ (stieltjesMeasureOfMono (A · ω)).restrict (Ioc a t) := by
  let : MeasurableSpace Ω := ℱ t
  have h_Ioc (c : R) (hc : c ≤ t) :
      Measurable fun ω ↦ stieltjesMeasureOfMono (A · ω) (Ioc a c) := by
    rcases le_or_gt a c with hac | hca
    · simp_rw [(hA_mono _).stieltjesMeasureOfMono_Ioc (hA_rc _)]
      exact ((hA.measurable_le hc).sub (hA.measurable_le (hac.trans hc))).ennreal_ofReal
    · simp [Ioc_eq_empty_of_le hca.le]
  have (ω : Ω) : IsFiniteMeasure ((stieltjesMeasureOfMono (A · ω)).restrict (Ioc a t)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  refine Measurable.measure_of_isPiSystem
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic R)) isPiSystem_Iic ?_ ?_
  · rintro _ ⟨c, rfl⟩
    simpa only [Measure.restrict_apply measurableSet_Iic, inter_comm (Iic c), Ioc_inter_Iic]
      using h_Ioc _ (min_le_left t c)
  · simpa only [Measure.restrict_apply_univ] using h_Ioc t le_rfl

/-- The lower integral over `(a, t]` of a progressive process against the Stieltjes measures of an
adapted process with increasing right-continuous paths is adapted. The time order may have gaps,
and the integral may be infinite. -/
theorem IsProgressive.adapted_setLIntegral_stieltjesMeasureOfMono {H : R → Ω → ℝ≥0∞}
    (hH : IsProgressive ℱ H) (hA : Adapted ℱ A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (a : R) :
    Adapted ℱ (fun t ω ↦ ∫⁻ u in Ioc a t, H u ω ∂(stieltjesMeasureOfMono (A · ω))) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  let κ : Kernel Ω R := ⟨fun ω ↦ (stieltjesMeasureOfMono (A · ω)).restrict (Ioc a t),
    hA.measurable_restrict_stieltjesMeasureOfMono_Ioc hA_mono hA_rc a t⟩
  have (ω : Ω) : IsFiniteMeasure (κ ω) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have : IsSFiniteKernel κ := κ.isSFiniteKernel_of_isFiniteMeasure
  have hmeas : Measurable fun p : R × Ω ↦ H (min p.1 t) p.2 :=
    (hH t).comp (((measurable_fst.min measurable_const).subtype_mk
      (h := fun p ↦ min_le_right p.1 t)).prodMk measurable_snd)
  convert hmeas.lintegral_kernel_prod_left' (κ := κ) using 1
  ext ω
  exact setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by simp only [min_eq_left hu.2]

variable [DenselyOrdered R] {f : Ω → StieltjesFunction R}

/-- The past restriction of an adapted Stieltjes measure is measurable in the current sigma
algebra. The measure has mass `f ω t - f ω a` on `(a,t]` when `a ≤ t`. -/
theorem Adapted.measurable_restrict_measure_Ioc
    (hf : Adapted ℱ (fun t ω ↦ f ω t)) (a t : R) :
    Measurable[ℱ t] (fun ω ↦ (f ω).measure.restrict (Ioc a t)) :=
  StieltjesFunction.measurable_restrict_measure_Ioc fun _ hu ↦ hf.measurable_le hu.2

/-- The nonnegative Stieltjes integral of a progressive process against an adapted increasing
right-continuous process is adapted. Neither a uniform mass bound nor integrability is needed. -/
theorem IsProgressive.adapted_setLIntegral_measure_stieltjesFunction {H : R → Ω → ℝ≥0∞}
    (hH : IsProgressive ℱ H) (hf : Adapted ℱ (fun t ω ↦ f ω t)) (a : R) :
    Adapted ℱ (fun t ω ↦ ∫⁻ u in Ioc a t, H u ω ∂(f ω).measure) := by
  simpa only [StieltjesFunction.stieltjesMeasureOfMono_eq, StieltjesFunction.toMeasure_eq_measure]
    using hH.adapted_setLIntegral_stieltjesMeasureOfMono hf (fun ω ↦ (f ω).mono)
      (fun ω ↦ isRightContinuous_iff_continuousWithinAt_Ici.2 (f ω).right_continuous) a

end MeasureTheory
