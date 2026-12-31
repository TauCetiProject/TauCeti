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

The results on an interval `(a, b]`, and those at a single time, do not need a least element. They
hold for the inverse `T s = inf {t ≥ t₀ | s < f t}` started at any time `t₀ ≤ a`, for instance on
`ℝ`. The levels between `f a` and `f b` are then mapped to the restriction of the Stieltjes measure
to `(a, b]`.

## Main results

* `StieltjesFunction.preimage_hittingAfter_Ioi_Ioc_ae_eq`: the preimage of `(a, b]` under the
  inverse clock is `(f a, f b]`, up to a null set, for every measure on the levels without point
  masses.
* `StieltjesFunction.map_restrict_Ioc_hittingAfter_Ioi`, `StieltjesFunction.map_hittingAfter_Ioi`:
  the image of Lebesgue measure under the inverse clock, on the levels between `f a` and `f b`, and
  on all the levels `s ≥ f ⊥` that `f` exceeds at some time.
* `StieltjesFunction.lintegral_toMeasure_eq_lintegral_hittingAfter_Ioi`,
  `StieltjesFunction.integral_toMeasure_eq_integral_hittingAfter_Ioi`: the substitution formulas.
* `StieltjesFunction.setLIntegral_Ioc_toMeasure_eq_setLIntegral_hittingAfter_Ioi`,
  `StieltjesFunction.setIntegral_Ioc_toMeasure_eq_setIntegral_hittingAfter_Ioi`: the substitution
  formulas on an interval `(a, b]`.
* `StieltjesFunction.apply_eq_of_hittingAfter_Ioi_eq`: `f (T x) = x` for every level `x ≥ f t₀` with
  `T x ≠ ⊤`, if `T x` is not an atom.
* `StieltjesFunction.ae_apply_of_ae_volume`: a property of almost every level holds at the level
  `f t`, and `T (f t) = t`, for `df`-almost every time `t > t₀` that is not an atom.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter 0, Proposition 4.9.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal

namespace StieltjesFunction

variable {R : Type*} [ConditionallyCompleteLinearOrder R] [TopologicalSpace R] [OrderTopology R]

/-- **The preimage of an interval under the inverse clock.** Let `t₀ ≤ a`. The levels `s ≥ f t₀`
that `f` exceeds at some time after `t₀`, and whose inverse `inf {t ≥ t₀ | s < f t}` is in `(a, b]`,
form the interval `(f a, f b]`, up to a null set. This holds for Lebesgue measure and for every
measure without point masses. -/
theorem preimage_hittingAfter_Ioi_Ioc_ae_eq [Nonempty R] (f : StieltjesFunction R) {t₀ a : R}
    (h₀ : t₀ ≤ a) (b : R) {μ : Measure ℝ} [NullSingletonClass μ] :
    ((fun s ↦ (hittingAfter f (Ioi s) t₀).untopA) ⁻¹' Ioc a b ∩
      {s | f t₀ ≤ s ∧ hittingAfter f (Ioi s) t₀ ≠ ⊤} : Set ℝ) =ᵐ[μ] Ioc (f a) (f b) := by
  have hc := isRightContinuous_iff_continuousWithinAt_Ici.2 f.right_continuous
  filter_upwards [Ioo_ae_eq_Ioc (a := f a) (b := f b), Ioc_ae_eq_Icc (a := f a) (b := f b)]
    with s hIoo hIcc
  refine ⟨fun ⟨⟨ha, hb⟩, _, htop⟩ ↦ hIcc.2 ?_, fun hs ↦ ?_⟩
  · exact ⟨notMem_Ioi.1 (notMem_of_lt_hittingAfter h₀ ((WithTop.lt_untopA_iff htop).1 ha)),
      f.mono.le_apply_of_hittingAfter_Ioi_le hc ((WithTop.untopA_le_iff htop).1 hb)⟩
  · obtain ⟨has, hsb⟩ := hIoo.2 hs
    have hb : hittingAfter f (Ioi s) t₀ ≤ b :=
      hittingAfter_le_of_mem (h₀.trans (f.mono.reflect_lt (has.trans hsb)).le) hsb
    have htop := ne_top_of_le_ne_top WithTop.coe_ne_top hb
    exact ⟨⟨(WithTop.lt_untopA_iff htop).2
      (not_le.1 fun h ↦ has.not_ge (f.mono.le_apply_of_hittingAfter_Ioi_le hc h)),
      (WithTop.untopA_le_iff htop).2 hb⟩, (f.mono h₀).trans has.le, htop⟩

variable [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]

/-- **The image of Lebesgue measure on an interval under the inverse clock.** For `t₀ ≤ a`, Lebesgue
measure on the levels in `(f a, f b]` is mapped by `s ↦ inf {t ≥ t₀ | s < f t}` to the restriction
of the Stieltjes measure of `f` to `(a, b]`. -/
theorem map_restrict_Ioc_hittingAfter_Ioi [Nonempty R] (f : StieltjesFunction R) {t₀ a : R}
    (h₀ : t₀ ≤ a) (b : R) :
    (volume.restrict (Ioc (f a) (f b))).map (fun s ↦ (hittingAfter f (Ioi s) t₀).untopA) =
      f.toMeasure.restrict (Ioc a b) := by
  have hm := measurable_untopA_hittingAfter_Ioi f t₀
  refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc R))
    (isPiSystem_Ioc id id) ?_ ?_
  · rintro _ ⟨c, d, -, rfl⟩
    rw [Measure.map_apply hm measurableSet_Ioc, Measure.restrict_apply (hm measurableSet_Ioc),
      Measure.restrict_apply measurableSet_Ioc,
      measure_congr (.inter .rfl (f.preimage_hittingAfter_Ioi_Ioc_ae_eq h₀ b).symm),
      ← inter_assoc, ← preimage_inter, Ioc_inter_Ioc,
      measure_congr (f.preimage_hittingAfter_Ioi_Ioc_ae_eq (h₀.trans le_sup_right) _),
      Real.volume_Ioc, f.toMeasure_Ioc]
  · simp [Measure.map_apply hm, Real.volume_Ioc, f.toMeasure_Ioc]

section OrderBot

variable [OrderBot R]

/-- **The image of Lebesgue measure under the inverse clock.** The levels `s ≥ f ⊥` that `f` exceeds
at some time, with Lebesgue measure, are mapped by `s ↦ inf {t | s < f t}` to the Stieltjes measure
of `f`. -/
theorem map_hittingAfter_Ioi (f : StieltjesFunction R) :
    (volume.restrict {s | f ⊥ ≤ s ∧ hittingAfter f (Ioi s) ⊥ ≠ ⊤}).map
      (fun s ↦ (hittingAfter f (Ioi s) ⊥).untopA) = f.toMeasure := by
  have hm := measurable_untopA_hittingAfter_Ioi f ⊥
  refine f.eq_toMeasure_of_measure_Ioc (fun a b _ ↦ ?_) ?_
  · rw [Measure.map_apply hm measurableSet_Ioc, Measure.restrict_apply (hm measurableSet_Ioc),
      measure_congr (f.preimage_hittingAfter_Ioi_Ioc_ae_eq bot_le b), Real.volume_Ioc]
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

end OrderBot

/-- **Substitution of the inverse clock** on an interval, for nonnegative functions:
`∫ t in (a, b], g t df = ∫ s in (f a, f b], g (T s) ds`, with `T s = inf {t ≥ t₀ | s < f t}` for any
`t₀ ≤ a`. The integrals can be infinite. -/
theorem setLIntegral_Ioc_toMeasure_eq_setLIntegral_hittingAfter_Ioi [Nonempty R]
    (f : StieltjesFunction R) {g : R → ℝ≥0∞} {t₀ a b : R} (h₀ : t₀ ≤ a)
    (hg : AEMeasurable g (f.toMeasure.restrict (Ioc a b))) :
    ∫⁻ t in Ioc a b, g t ∂f.toMeasure =
      ∫⁻ s in Ioc (f a) (f b), g (hittingAfter f (Ioi s) t₀).untopA := by
  rw [← f.map_restrict_Ioc_hittingAfter_Ioi h₀] at hg ⊢
  exact lintegral_map' hg (measurable_untopA_hittingAfter_Ioi f t₀).aemeasurable

/-- **Substitution of the inverse clock** on an interval, for functions with values in a normed
space: `∫ t in (a, b], g t df = ∫ s in (f a, f b], g (T s) ds`, with
`T s = inf {t ≥ t₀ | s < f t}` for any `t₀ ≤ a`. -/
theorem setIntegral_Ioc_toMeasure_eq_setIntegral_hittingAfter_Ioi [Nonempty R] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : StieltjesFunction R) {g : R → E} {t₀ a b : R}
    (h₀ : t₀ ≤ a) (hg : AEStronglyMeasurable g (f.toMeasure.restrict (Ioc a b))) :
    ∫ t in Ioc a b, g t ∂f.toMeasure =
      ∫ s in Ioc (f a) (f b), g (hittingAfter f (Ioi s) t₀).untopA := by
  rw [← f.map_restrict_Ioc_hittingAfter_Ioi h₀] at hg ⊢
  exact integral_map (measurable_untopA_hittingAfter_Ioi f t₀).aemeasurable hg

/-- **Away from the atoms, `f` is a left inverse of its inverse clock**: if
`t = inf {t ≥ t₀ | x < f t}` is not an atom of the Stieltjes measure of `f`, then `f t = x`, for
every level `x ≥ f t₀`. The time axis may have gaps. -/
theorem apply_eq_of_hittingAfter_Ioi_eq (f : StieltjesFunction R) {x : ℝ} {t₀ t : R}
    (hx : f t₀ ≤ x) (ht : hittingAfter f (Ioi x) t₀ = t) (h0 : f.toMeasure {t} = 0) : f t = x := by
  have : Nonempty R := ⟨t⟩
  have hc := isRightContinuous_iff_continuousWithinAt_Ici.2 f.right_continuous
  refine le_antisymm (not_lt.1 fun hlt ↦ ?_) (hc.le_apply_of_hittingAfter_Ioi_eq ht)
  have h₀ : t₀ ≤ t := (f.mono.reflect_lt (hx.trans_lt hlt)).le
  -- All levels in `(x, f t)` have the same inverse `t`, so `{t}` has positive measure.
  have hm := measurable_untopA_hittingAfter_Ioi f t₀
  replace h0 := Measure.absolutelyContinuous_of_le (Measure.restrict_le_self (s := Ioc t₀ t)) h0
  rw [← f.map_restrict_Ioc_hittingAfter_Ioi le_rfl,
    Measure.map_apply hm (measurableSet_singleton t),
    Measure.restrict_apply (hm (measurableSet_singleton t))] at h0
  refine (ENNReal.ofReal_pos.2 (sub_pos.2 hlt)).ne' (Real.volume_Ioo ▸ measure_mono_null ?_ h0)
  rintro y ⟨hxy, hyt⟩
  have hy : hittingAfter f (Ioi y) t₀ = t :=
    (hittingAfter_le_of_mem h₀ hyt).antisymm (ht ▸ monotone_hittingAfter_Ioi f t₀ hxy.le)
  exact ⟨by simp [hy], hx.trans_lt hxy, hyt.le⟩

/-- **Transfer from levels to times.** A property that holds for Lebesgue-almost every level holds
at the level `f t`, for almost every time `t > t₀` of the Stieltjes measure of `f` that is not an
atom. Moreover `t` is then the inverse `inf {u ≥ t₀ | f t < f u}` of the clock at the level `f t`.
If `t₀` is a least element, the condition `t₀ < t` holds almost everywhere. -/
theorem ae_apply_of_ae_volume (f : StieltjesFunction R) (t₀ : R) {p : ℝ → Prop}
    (hp : ∀ᵐ x, p x) :
    ∀ᵐ t ∂f.toMeasure, t₀ < t → f.toMeasure {t} = 0 →
      p (f t) ∧ hittingAfter f (Ioi (f t)) t₀ = t := by
  have : Nonempty R := ⟨t₀⟩
  have hm := measurable_untopA_hittingAfter_Ioi f t₀
  have hT := (monotone_hittingAfter_Ioi f t₀).measurable
  have hf : Measurable f := f.mono.measurable
  obtain ⟨N, hpN, hN, hN0⟩ := exists_measurable_superset_of_null hp
  have hS : MeasurableSet {t | f.toMeasure {t} = 0 →
      f t ∈ Nᶜ ∧ hittingAfter f (Ioi (f t)) t₀ = t} := by
    have h1 : {t | f.toMeasure {t} ≠ 0}.Countable := by
      simpa only [pos_iff_ne_zero] using Measure.countable_meas_pos_of_disjoint_iUnion
        (μ := f.toMeasure) (fun t : R ↦ measurableSet_singleton t)
        fun _ _ h ↦ disjoint_singleton.2 h
    have h2 : MeasurableSet {t : R | hittingAfter f (Ioi (f t)) t₀ = t} :=
      measurableSet_eq_fun (hT.comp hf) WithTop.measurable_coe
    convert h1.measurableSet.union ((hf hN.compl).inter h2) using 1
    ext t
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, imp_iff_not_or, ne_eq]
  have key (b : R) : ∀ᵐ t ∂f.toMeasure.restrict (Ioc t₀ b), f.toMeasure {t} = 0 →
      f t ∈ Nᶜ ∧ hittingAfter f (Ioi (f t)) t₀ = t := by
    rw [← f.map_restrict_Ioc_hittingAfter_Ioi le_rfl, ae_map_iff hm.aemeasurable hS,
      ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hN0)] with x ⟨hx, hxb⟩ hxN h0
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top
      (hittingAfter_le_of_mem (A := Ioi x) (f.mono.reflect_lt (hx.trans hxb)).le hxb))
    simp only [← ht, WithTop.untopD_coe] at h0 ⊢
    rw [f.apply_eq_of_hittingAfter_Ioi_eq hx.le ht.symm h0]
    exact ⟨hxN, ht.symm⟩
  obtain ⟨b, -, hb⟩ := Filter.exists_seq_monotone_tendsto_atTop_atTop R
  filter_upwards [ae_all_iff.2 fun n ↦ (ae_restrict_iff' measurableSet_Ioc).1 (key (b n))]
    with t ht h₀ h0
  obtain ⟨n, hn⟩ := (hb.eventually_ge_atTop t).exists
  obtain ⟨h1, h2⟩ := ht n ⟨h₀, hn⟩ h0
  exact ⟨not_not.1 fun hn ↦ h1 (hpN hn), h2⟩

end StieltjesFunction
