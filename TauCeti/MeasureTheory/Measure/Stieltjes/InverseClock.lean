/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.HittingTime
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps

import TauCeti.Probability.Process.HittingTime.InverseClock

/-!
# Substitution of the inverse clock in Stieltjes integrals

Let `f` be a Stieltjes function on a time axis with a least element `⊥`, for instance on `ℝ≥0`, and
let `T s = inf {t | s < f t}` be the first time at which `f` exceeds the level `s`. The levels that
the clock `f` passes are the `s ≥ f ⊥` with `T s ≠ ⊤`. The image of Lebesgue measure on these levels
under `T` is the Stieltjes measure of `f`, so integrals against `f` are Lebesgue integrals:
`∫ g df = ∫ g (T s) ds`. The clock `f` may have jumps and intervals on which it is constant, and the
time axis may have gaps. The Stieltjes measure is `StieltjesFunction.toMeasure`; on a densely
ordered time axis it is Mathlib's `StieltjesFunction.measure`, by
`StieltjesFunction.toMeasure_eq_measure`.

## Main results

* `StieltjesFunction.map_hittingAfter_Ioi`: the image of Lebesgue measure under the inverse clock.
* `StieltjesFunction.lintegral_toMeasure_eq_lintegral_hittingAfter_Ioi`,
  `StieltjesFunction.integral_toMeasure_eq_integral_hittingAfter_Ioi`: the substitution formulas.
* `StieltjesFunction.setIntegral_Ioc_toMeasure_eq_setIntegral_hittingAfter_Ioi`: the substitution
  formula on an interval `(a, b]`.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter 0, Proposition 4.9.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal

namespace StieltjesFunction

variable {R : Type*} [ConditionallyCompleteLinearOrder R] [OrderBot R] [TopologicalSpace R]
  [OrderTopology R]

/-- The levels `s ≥ f ⊥` with a finite inverse clock in `(a, b]` form the interval from `f a` to
`f b`, up to its endpoints. -/
private theorem preimage_hittingAfter_Ioi_Ioc_ae_eq (f : StieltjesFunction R) (a b : R) :
    ((fun s ↦ (hittingAfter f (Ioi s) ⊥).untopA) ⁻¹' Ioc a b ∩
      {s | f ⊥ ≤ s ∧ hittingAfter f (Ioi s) ⊥ ≠ ⊤} : Set ℝ) =ᵐ[volume] Ioc (f a) (f b) := by
  have hc := isRightContinuous_iff_continuousWithinAt_Ici.2 f.right_continuous
  filter_upwards [Ioo_ae_eq_Ioc (a := f a) (b := f b), Ioc_ae_eq_Icc (a := f a) (b := f b)]
    with s hIoo hIcc
  refine ⟨fun ⟨⟨ha, hb⟩, _, htop⟩ ↦ hIcc.2 ?_, fun hs ↦ ?_⟩
  · exact ⟨notMem_Ioi.1 (notMem_of_lt_hittingAfter bot_le ((WithTop.lt_untopA_iff htop).1 ha)),
      f.mono.le_apply_of_hittingAfter_Ioi_le hc ((WithTop.untopA_le_iff htop).1 hb)⟩
  · obtain ⟨has, hsb⟩ := hIoo.2 hs
    have hb : hittingAfter f (Ioi s) ⊥ ≤ b := hittingAfter_le_of_mem bot_le hsb
    have htop := ne_top_of_le_ne_top WithTop.coe_ne_top hb
    exact ⟨⟨(WithTop.lt_untopA_iff htop).2
      (not_le.1 fun h ↦ has.not_ge (f.mono.le_apply_of_hittingAfter_Ioi_le hc h)),
      (WithTop.untopA_le_iff htop).2 hb⟩, (f.mono bot_le).trans has.le, htop⟩

variable [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]

/-- The inverse clock `s ↦ inf {t | s < f t}` is measurable. -/
theorem measurable_untopA_hittingAfter_Ioi (f : StieltjesFunction R) :
    Measurable fun s ↦ (hittingAfter f (Ioi s) ⊥).untopA :=
  (monotone_hittingAfter_Ioi f ⊥).measurable.untopA

/-- **The image of Lebesgue measure under the inverse clock.** The levels `s ≥ f ⊥` that `f` exceeds
at some time, with Lebesgue measure, are mapped by `s ↦ inf {t | s < f t}` to the Stieltjes measure
of `f`. -/
theorem map_hittingAfter_Ioi (f : StieltjesFunction R) :
    (volume.restrict {s | f ⊥ ≤ s ∧ hittingAfter f (Ioi s) ⊥ ≠ ⊤}).map
      (fun s ↦ (hittingAfter f (Ioi s) ⊥).untopA) = f.toMeasure := by
  have hm := f.measurable_untopA_hittingAfter_Ioi
  refine f.eq_toMeasure_of_measure_Ioc (fun a b _ ↦ ?_) ?_
  · rw [Measure.map_apply hm measurableSet_Ioc, Measure.restrict_apply (hm measurableSet_Ioc),
      measure_congr (f.preimage_hittingAfter_Ioi_Ioc_ae_eq a b), Real.volume_Ioc]
  · have hbot := measurableSet_botSet (R := R)
    rw [Measure.map_apply hm hbot, Measure.restrict_apply (hm hbot),
      botSet_eq_singleton_of_isBot isBot_bot]
    refine measure_mono_null ?_ (Real.volume_singleton (a := f ⊥))
    rintro s ⟨hs, hs0, htop⟩
    exact hs0.antisymm' (f.mono.le_apply_of_hittingAfter_Ioi_le
      (isRightContinuous_iff_continuousWithinAt_Ici.2 f.right_continuous)
      ((WithTop.untopA_le_iff htop).1 hs.le))

/-- **Substitution of the inverse clock** for nonnegative functions: `∫ g df = ∫ g (T s) ds` over
the levels `s ≥ f ⊥` that `f` exceeds, with `T s = inf {t | s < f t}`. -/
theorem lintegral_toMeasure_eq_lintegral_hittingAfter_Ioi (f : StieltjesFunction R) {g : R → ℝ≥0∞}
    (hg : AEMeasurable g f.toMeasure) :
    ∫⁻ t, g t ∂f.toMeasure = ∫⁻ s in {s | f ⊥ ≤ s ∧ hittingAfter f (Ioi s) ⊥ ≠ ⊤},
      g (hittingAfter f (Ioi s) ⊥).untopA := by
  rw [← f.map_hittingAfter_Ioi] at hg ⊢
  exact lintegral_map' hg f.measurable_untopA_hittingAfter_Ioi.aemeasurable

/-- **Substitution of the inverse clock** for functions with values in a normed space:
`∫ g df = ∫ g (T s) ds` over the levels `s ≥ f ⊥` that `f` exceeds, with
`T s = inf {t | s < f t}`. -/
theorem integral_toMeasure_eq_integral_hittingAfter_Ioi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : StieltjesFunction R) {g : R → E}
    (hg : AEStronglyMeasurable g f.toMeasure) :
    ∫ t, g t ∂f.toMeasure = ∫ s in {s | f ⊥ ≤ s ∧ hittingAfter f (Ioi s) ⊥ ≠ ⊤},
      g (hittingAfter f (Ioi s) ⊥).untopA := by
  rw [← f.map_hittingAfter_Ioi] at hg ⊢
  exact integral_map f.measurable_untopA_hittingAfter_Ioi.aemeasurable hg

/-- **Substitution of the inverse clock** on an interval:
`∫ t in (a, b], g t df = ∫ s in (f a, f b], g (T s) ds`, with `T s = inf {t | s < f t}`. -/
theorem setIntegral_Ioc_toMeasure_eq_setIntegral_hittingAfter_Ioi {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : StieltjesFunction R) {g : R → E}
    (hg : AEStronglyMeasurable g f.toMeasure) (a b : R) :
    ∫ t in Ioc a b, g t ∂f.toMeasure =
      ∫ s in Ioc (f a) (f b), g (hittingAfter f (Ioi s) ⊥).untopA := by
  have hm := f.measurable_untopA_hittingAfter_Ioi
  rw [← f.map_hittingAfter_Ioi] at hg ⊢
  rw [setIntegral_map measurableSet_Ioc hg hm.aemeasurable,
    Measure.restrict_restrict (hm measurableSet_Ioc)]
  exact setIntegral_congr_set (f.preimage_hittingAfter_Ioi_Ioc_ae_eq a b)

end StieltjesFunction
