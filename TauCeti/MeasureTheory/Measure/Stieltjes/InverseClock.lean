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

Let `f` be a Stieltjes function on a conditionally complete time axis with a least element `⊥`, for
instance on `ℝ≥0`, and let `T s = inf {t | s < f t}` be the first time at which `f` exceeds the
level `s`. The levels that the clock `f` passes are the `s ≥ f ⊥` with `T s ≠ ⊤`. The image of
Lebesgue measure on these levels under `T` is the Stieltjes measure of `f`, so integrals against `f`
are Lebesgue integrals: `∫ g df = ∫ g (T s) ds`. The clock `f` may have jumps and intervals on which
it is constant, and the time axis may have gaps. The Stieltjes measure is
`StieltjesFunction.toMeasure`; on a densely ordered time axis it is Mathlib's
`StieltjesFunction.measure`, by `StieltjesFunction.toMeasure_eq_measure`.

## Main results

* `StieltjesFunction.preimage_hittingAfter_Ioi_Ioc_ae_eq`: the preimage of `(a, b]` under the
  inverse clock is `(f a, f b]`, up to a null set.
* `StieltjesFunction.map_hittingAfter_Ioi`: the image of Lebesgue measure under the inverse clock.
* `StieltjesFunction.lintegral_toMeasure_eq_lintegral_hittingAfter_Ioi`,
  `StieltjesFunction.integral_toMeasure_eq_integral_hittingAfter_Ioi`: the substitution formulas.
* `StieltjesFunction.setLIntegral_Ioc_toMeasure_eq_setLIntegral_hittingAfter_Ioi`,
  `StieltjesFunction.setIntegral_Ioc_toMeasure_eq_setIntegral_hittingAfter_Ioi`: the substitution
  formulas on an interval `(a, b]`.
* `StieltjesFunction.apply_eq_of_hittingAfter_Ioi_eq`: `f (T x) = x` for every level `x ≥ f ⊥` with
  `T x ≠ ⊤`, if `T x` is not an atom.
* `StieltjesFunction.ae_apply_of_ae_volume`: a property of almost every level holds at the level
  `f t`, and `T (f t) = t`, for `df`-almost every time `t` that is not an atom.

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

/-- **The preimage of an interval under the inverse clock.** The levels `s ≥ f ⊥` that `f` exceeds
at some time, and whose inverse `inf {t | s < f t}` is in `(a, b]`, form the interval `(f a, f b]`,
up to a Lebesgue null set. -/
theorem preimage_hittingAfter_Ioi_Ioc_ae_eq (f : StieltjesFunction R) (a b : R) :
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

/-- **The image of Lebesgue measure under the inverse clock.** The levels `s ≥ f ⊥` that `f` exceeds
at some time, with Lebesgue measure, are mapped by `s ↦ inf {t | s < f t}` to the Stieltjes measure
of `f`. -/
theorem map_hittingAfter_Ioi (f : StieltjesFunction R) :
    (volume.restrict {s | f ⊥ ≤ s ∧ hittingAfter f (Ioi s) ⊥ ≠ ⊤}).map
      (fun s ↦ (hittingAfter f (Ioi s) ⊥).untopA) = f.toMeasure := by
  have hm := measurable_untopA_hittingAfter_Ioi f ⊥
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
  exact lintegral_map' hg (measurable_untopA_hittingAfter_Ioi f ⊥).aemeasurable

/-- **Substitution of the inverse clock** for functions with values in a normed space:
`∫ g df = ∫ g (T s) ds` over the levels `s ≥ f ⊥` that `f` exceeds, with
`T s = inf {t | s < f t}`. -/
theorem integral_toMeasure_eq_integral_hittingAfter_Ioi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : StieltjesFunction R) {g : R → E}
    (hg : AEStronglyMeasurable g f.toMeasure) :
    ∫ t, g t ∂f.toMeasure = ∫ s in {s | f ⊥ ≤ s ∧ hittingAfter f (Ioi s) ⊥ ≠ ⊤},
      g (hittingAfter f (Ioi s) ⊥).untopA := by
  rw [← f.map_hittingAfter_Ioi] at hg ⊢
  exact integral_map (measurable_untopA_hittingAfter_Ioi f ⊥).aemeasurable hg

/-- **Substitution of the inverse clock** on an interval, for nonnegative functions:
`∫ t in (a, b], g t df = ∫ s in (f a, f b], g (T s) ds`, with `T s = inf {t | s < f t}`. The
integrals can be infinite. -/
theorem setLIntegral_Ioc_toMeasure_eq_setLIntegral_hittingAfter_Ioi (f : StieltjesFunction R)
    {g : R → ℝ≥0∞} {a b : R} (hg : AEMeasurable g (f.toMeasure.restrict (Ioc a b))) :
    ∫⁻ t in Ioc a b, g t ∂f.toMeasure =
      ∫⁻ s in Ioc (f a) (f b), g (hittingAfter f (Ioi s) ⊥).untopA := by
  have hm := measurable_untopA_hittingAfter_Ioi f ⊥
  rw [← f.map_hittingAfter_Ioi, Measure.restrict_map hm measurableSet_Ioc] at hg ⊢
  rw [lintegral_map' hg hm.aemeasurable, Measure.restrict_restrict (hm measurableSet_Ioc)]
  exact setLIntegral_congr (f.preimage_hittingAfter_Ioi_Ioc_ae_eq a b)

/-- **Substitution of the inverse clock** on an interval, for functions with values in a normed
space: `∫ t in (a, b], g t df = ∫ s in (f a, f b], g (T s) ds`, with `T s = inf {t | s < f t}`. -/
theorem setIntegral_Ioc_toMeasure_eq_setIntegral_hittingAfter_Ioi {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : StieltjesFunction R) {g : R → E} {a b : R}
    (hg : AEStronglyMeasurable g (f.toMeasure.restrict (Ioc a b))) :
    ∫ t in Ioc a b, g t ∂f.toMeasure =
      ∫ s in Ioc (f a) (f b), g (hittingAfter f (Ioi s) ⊥).untopA := by
  have hm := measurable_untopA_hittingAfter_Ioi f ⊥
  rw [← f.map_hittingAfter_Ioi, Measure.restrict_map hm measurableSet_Ioc] at hg ⊢
  rw [integral_map hm.aemeasurable hg, Measure.restrict_restrict (hm measurableSet_Ioc)]
  exact setIntegral_congr_set (f.preimage_hittingAfter_Ioi_Ioc_ae_eq a b)

/-- **Away from the atoms, `f` is a left inverse of its inverse clock**: if
`t = inf {t | x < f t}` is not an atom of the Stieltjes measure of `f`, then `f t = x`, for every
level `x ≥ f ⊥`. The time axis may have gaps. -/
theorem apply_eq_of_hittingAfter_Ioi_eq (f : StieltjesFunction R) {x : ℝ} {t : R} (hx : f ⊥ ≤ x)
    (ht : hittingAfter f (Ioi x) ⊥ = t) (h0 : f.toMeasure {t} = 0) : f t = x := by
  have hc := isRightContinuous_iff_continuousWithinAt_Ici.2 f.right_continuous
  refine le_antisymm (not_lt.1 fun hlt ↦ ?_) (hc.le_apply_of_hittingAfter_Ioi_eq ht)
  -- All levels in `(x, f t)` have the same inverse `t`, so `{t}` has positive measure.
  have hm := measurable_untopA_hittingAfter_Ioi f ⊥
  rw [← f.map_hittingAfter_Ioi, Measure.map_apply hm (measurableSet_singleton t),
    Measure.restrict_apply (hm (measurableSet_singleton t))] at h0
  refine (ENNReal.ofReal_pos.2 (sub_pos.2 hlt)).ne' (Real.volume_Ioo ▸ measure_mono_null ?_ h0)
  rintro y ⟨hxy, hyt⟩
  have hy : hittingAfter f (Ioi y) ⊥ = t :=
    (hittingAfter_le_of_mem bot_le hyt).antisymm (ht ▸ monotone_hittingAfter_Ioi f ⊥ hxy.le)
  exact ⟨by simp [hy], hx.trans hxy.le, by simp [hy]⟩

/-- **Transfer from levels to times.** A property that holds for Lebesgue-almost every level holds
at the level `f t`, for almost every time `t` of the Stieltjes measure of `f` that is not an atom.
Moreover `t` is then the inverse `inf {u | f t < f u}` of the clock at the level `f t`. -/
theorem ae_apply_of_ae_volume (f : StieltjesFunction R) {p : ℝ → Prop} (hp : ∀ᵐ x, p x) :
    ∀ᵐ t ∂f.toMeasure, f.toMeasure {t} = 0 →
      p (f t) ∧ hittingAfter f (Ioi (f t)) ⊥ = t := by
  have hm := measurable_untopA_hittingAfter_Ioi f ⊥
  have hT := (monotone_hittingAfter_Ioi f ⊥).measurable
  have hf : Measurable f := f.mono.measurable
  obtain ⟨N, hpN, hN, hN0⟩ := exists_measurable_superset_of_null hp
  have hS : MeasurableSet {t | f.toMeasure {t} = 0 →
      f t ∈ Nᶜ ∧ hittingAfter f (Ioi (f t)) ⊥ = t} := by
    have h1 : {t | f.toMeasure {t} ≠ 0}.Countable := by
      simpa only [pos_iff_ne_zero] using Measure.countable_meas_pos_of_disjoint_iUnion
        (μ := f.toMeasure) (fun t : R ↦ measurableSet_singleton t)
        fun _ _ h ↦ disjoint_singleton.2 h
    have h2 : MeasurableSet {t : R | hittingAfter f (Ioi (f t)) ⊥ = t} :=
      measurableSet_eq_fun (hT.comp hf) WithTop.measurable_coe
    convert h1.measurableSet.union ((hf hN.compl).inter h2) using 1
    ext t
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, imp_iff_not_or, ne_eq]
  suffices h : ∀ᵐ t ∂f.toMeasure, f.toMeasure {t} = 0 →
      f t ∈ Nᶜ ∧ hittingAfter f (Ioi (f t)) ⊥ = t by
    filter_upwards [h] with t ht h0
    exact ⟨not_not.1 fun hn ↦ (ht h0).1 (hpN hn), (ht h0).2⟩
  rw [← f.map_hittingAfter_Ioi, ae_map_iff hm.aemeasurable (by rwa [f.map_hittingAfter_Ioi]),
    f.map_hittingAfter_Ioi]
  have hSm : MeasurableSet {s | f ⊥ ≤ s ∧ hittingAfter f (Ioi s) ⊥ ≠ ⊤} :=
    measurableSet_Ici.inter (hT (measurableSet_singleton ⊤)).compl
  filter_upwards [ae_restrict_mem hSm, ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hN0)]
    with x ⟨hx, htop⟩ hxN h0
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 htop
  simp only [← ht, WithTop.untopD_coe] at h0 ⊢
  rw [f.apply_eq_of_hittingAfter_Ioi_eq hx ht.symm h0]
  exact ⟨hxN, ht.symm⟩

end StieltjesFunction
