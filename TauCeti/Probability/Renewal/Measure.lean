/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Sub
public import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
public import TauCeti.Probability.Renewal.Count
public import TauCeti.Probability.Renewal.Moments
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Independence.InfinitePi

/-!
# The renewal measure and the renewal function

For a measure `F` on an additive monoid, the renewal measure is the sum of its convolution powers,

```text
U = ∑ n, F^{∗n} = δ₀ + F + F ∗ F + ⋯,
```

where `F^{∗0} = δ₀` is `Measure.convolutionPower F 0`. It satisfies the renewal equation
`U = δ₀ + F ∗ U`. When `F` is the law of the increments of a renewal process, `F^{∗n}` is the law
of the `n`-th arrival time, so `U s` is the expected number of arrival times in `s`, counting the
artificial arrival at time zero. This file proves that identity for the intervals `[0, t]`.

On the half-line `ℝ≥0`, the renewal function is `m t = (F ∗ U) [0, t] = ∑_{n ≥ 1} F^{∗n} [0, t]`.
For independent increments with law `F`, it is the expected count `𝔼[N t]` of the renewal process,
and `U [0, t] = 1 + m t`; this holds also when `F` has an atom at zero. If `F` is a probability
measure with `F {0} < 1`, the finite moments of the renewal counts show that `m t` is finite. Hence
`U` is finite on bounded intervals, and `m` is nondecreasing and right-continuous. The renewal
measure and the renewal function are the objects of the renewal limit theorems and of the solution
`g = h ∗ U` of the renewal equation `g = h + g ∗ F`.

## Main definitions

* `MeasureTheory.Measure.renewalMeasure` — the renewal measure `∑ n, F^{∗n}`.
* `MeasureTheory.Measure.renewalFunction` — the renewal function `t ↦ (F ∗ U) [0, t]` on `ℝ≥0`.

## Main results

* `MeasureTheory.Measure.convolutionPower_le_renewalMeasure`,
  `MeasureTheory.Measure.summable_convolutionPower_real` — each `F^{∗n}` is dominated by `U`, and
  the masses `F^{∗n} s` are summable when `U s` is finite.
* `MeasureTheory.Measure.isLocallyFiniteMeasure_of_renewalMeasure` — `F` is locally finite when
  `U` is.
* `MeasureTheory.Measure.renewalMeasure_eq_dirac_add_conv` — the renewal equation
  `U = δ₀ + F ∗ U`, and `MeasureTheory.Measure.renewalMeasure_sub_dirac`, identifying
  `U - δ₀` with `F ∗ U`.
* `MeasureTheory.Measure.renewalFunction_eq_tsum` — `m t = ∑_{n ≥ 1} F^{∗n} [0, t]`.
* `MeasureTheory.Measure.renewalMeasure_Iic` — `U [0, t] = 1 + m t`.
* `TauCeti.Probability.lintegral_renewalCount` — `𝔼[N t] = m t` for i.i.d. increments, and
  `TauCeti.Probability.integral_renewalCountNat`, its real form for the natural-valued count.
* `MeasureTheory.Measure.renewalFunction_lt_top`,
  `MeasureTheory.Measure.isLocallyFiniteMeasure_renewalMeasure` — local finiteness when
  `F {0} < 1`.
* `MeasureTheory.Measure.continuousWithinAt_renewalFunction_Ici` — right continuity of `m`.

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, 2nd
  edition, Wiley, 1971, Chapter XI, §1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-! ### The renewal measure -/

section RenewalMeasure

variable {α : Type*} [MeasurableSpace α] [AddMonoid α]

/-- The renewal measure `∑ n, μ^{∗n}` of a measure `μ`: the sum of all its convolution powers,
including the point mass `μ^{∗0} = δ₀`. For the law `μ` of the increments of a renewal process,
its mass on `[0, t]` is one more than the expected number of arrivals in `[0, t]`
(`renewalMeasure_Iic` and `TauCeti.Probability.lintegral_renewalCount`). -/
def renewalMeasure (μ : Measure α) : Measure α :=
  Measure.sum μ.convolutionPower

theorem renewalMeasure_def (μ : Measure α) :
    μ.renewalMeasure = Measure.sum μ.convolutionPower := (rfl)

theorem renewalMeasure_apply (μ : Measure α) {s : Set α} :
    μ.renewalMeasure s = ∑' n, μ.convolutionPower n s := by
  rw [renewalMeasure_def, MeasureTheory.Measure.sum_apply_of_countable]

/-- A measurable additive homomorphism transports the renewal measure to the renewal measure
of the transported increment law. -/
theorem map_renewalMeasure {β : Type*} [MeasurableSpace β] [AddMonoid β]
    [MeasurableAdd₂ α] [MeasurableAdd₂ β] (μ : Measure α) [SFinite μ]
    (f : α →+ β) (hf : Measurable f) :
    μ.renewalMeasure.map f = (μ.map f).renewalMeasure := by
  simp only [renewalMeasure_def, map_sum hf.aemeasurable, map_convolutionPower μ f hf]

/-- Each convolution power is dominated by the renewal measure. -/
theorem convolutionPower_le_renewalMeasure (μ : Measure α) (n : ℕ) :
    μ.convolutionPower n ≤ μ.renewalMeasure :=
  le_sum _ n

/-- An s-finite measure is dominated by its renewal measure, of which it is the term `μ^{∗1}`. -/
theorem le_renewalMeasure [MeasurableAdd₂ α] (μ : Measure α) [SFinite μ] :
    μ ≤ μ.renewalMeasure :=
  (convolutionPower_one μ).ge.trans (convolutionPower_le_renewalMeasure μ 1)

/-- An s-finite measure whose renewal measure is locally finite is itself locally finite. -/
theorem isLocallyFiniteMeasure_of_renewalMeasure [MeasurableAdd₂ α] [TopologicalSpace α]
    (μ : Measure α) [SFinite μ] [IsLocallyFiniteMeasure μ.renewalMeasure] :
    IsLocallyFiniteMeasure μ :=
  isLocallyFiniteMeasure_of_le (le_renewalMeasure μ)

/-- The masses of a set `s` under the convolution powers are summable when the renewal measure
gives `s` finite mass. No measurability of `s` is needed. -/
theorem summable_convolutionPower_real {μ : Measure α} {s : Set α}
    (hU : μ.renewalMeasure s ≠ ∞) : Summable fun n ↦ (μ.convolutionPower n).real s :=
  ENNReal.summable_toReal (ne_top_of_le_ne_top hU (le_sum_apply _ s))

/-- The renewal measure of any measure is s-finite: each convolution power is s-finite. -/
instance sfinite_renewalMeasure (μ : Measure α) : SFinite μ.renewalMeasure := by
  rw [renewalMeasure_def]
  infer_instance

/-- Convolving the renewal measure with `μ` removes the term `μ^{∗0} = δ₀`:
`μ ∗ U = ∑ n, μ^{∗(n + 1)}`. -/
theorem conv_renewalMeasure [MeasurableAdd₂ α] (μ : Measure α) [SFinite μ] :
    μ ∗ μ.renewalMeasure = Measure.sum fun n ↦ μ.convolutionPower (n + 1) := by
  simp_rw [renewalMeasure_def, conv_sum, convolutionPower_succ']

/-- **The renewal equation** `U = δ₀ + μ ∗ U` for the renewal measure `U` of `μ`. -/
theorem renewalMeasure_eq_dirac_add_conv [MeasurableAdd₂ α] (μ : Measure α) [SFinite μ] :
    μ.renewalMeasure = dirac 0 + μ ∗ μ.renewalMeasure := by
  ext s hs
  rw [conv_renewalMeasure, _root_.add_apply, MeasureTheory.Measure.sum_apply _ hs,
    renewalMeasure_apply _,
    tsum_eq_zero_add' CompleteLattice.summable, convolutionPower_zero]

/-- Removing the artificial point mass at zero from the renewal measure leaves `μ ∗ U`. -/
theorem renewalMeasure_sub_dirac [MeasurableAdd₂ α] (μ : Measure α) [SFinite μ] :
    μ.renewalMeasure - dirac 0 = μ ∗ μ.renewalMeasure := by
  conv_lhs => rw [renewalMeasure_eq_dirac_add_conv, add_comm, Measure.add_sub_cancel]

end RenewalMeasure

/-! ### The renewal function on the half-line -/

section RenewalFunction

variable (μ : Measure ℝ≥0)

/-- The renewal function `t ↦ (μ ∗ U) [0, t]` of a measure `μ` on `ℝ≥0`, where `U` is the
renewal measure of `μ`. It equals `∑_{n ≥ 1} μ^{∗n} [0, t]` (`renewalFunction_eq_tsum`), and for
independent increments with law `μ` it is the expected count of the renewal process
(`TauCeti.Probability.lintegral_renewalCount`). -/
def renewalFunction (t : ℝ≥0) : ℝ≥0∞ :=
  (μ ∗ μ.renewalMeasure) (Iic t)

theorem renewalFunction_def (t : ℝ≥0) :
    μ.renewalFunction t = (μ ∗ μ.renewalMeasure) (Iic t) := (rfl)

/-- The renewal function is the sum of the masses of `[0, t]` under the positive convolution
powers. -/
theorem renewalFunction_eq_tsum [SFinite μ] (t : ℝ≥0) :
    μ.renewalFunction t = ∑' n, μ.convolutionPower (n + 1) (Iic t) := by
  rw [renewalFunction_def, conv_renewalMeasure, MeasureTheory.Measure.sum_apply _ measurableSet_Iic]

/-- The renewal measure of `[0, t]` is one more than the renewal function at `t`: the extra unit
is the point mass `μ^{∗0} = δ₀`. -/
theorem renewalMeasure_Iic [SFinite μ] (t : ℝ≥0) :
    μ.renewalMeasure (Iic t) = 1 + μ.renewalFunction t := by
  rw [renewalMeasure_eq_dirac_add_conv, _root_.add_apply,
    dirac_apply_of_mem (by simp : (0 : ℝ≥0) ∈ Iic t),
    renewalFunction_def]

/-- The renewal function is nondecreasing in time. -/
theorem monotone_renewalFunction : Monotone μ.renewalFunction :=
  fun _ _ h ↦ measure_mono (Iic_subset_Iic.2 h)

/-- The real increment of the renewal function between ordered times is its renewal mass.
The artificial arrival at zero is excluded, and genuine zero-time arrivals cancel. -/
theorem toReal_renewalFunction_sub [SFinite μ] [IsLocallyFiniteMeasure μ.renewalMeasure]
    {s t : ℝ≥0} (hst : s ≤ t) :
    (μ.renewalFunction t).toReal - (μ.renewalFunction s).toReal =
      μ.renewalMeasure.real (Ioc s t) := by
  have hmass (v : ℝ≥0) : μ.renewalMeasure.real (Iic v) =
      1 + (μ.renewalFunction v).toReal := by
    have hfinite : μ.renewalFunction v < ∞ := by
      have h := measure_Iic_lt_top (μ := μ.renewalMeasure) (a := v)
      rw [renewalMeasure_Iic] at h
      exact (ENNReal.add_lt_top.1 h).2
    simp [measureReal_def, renewalMeasure_Iic, ENNReal.toReal_add, hfinite.ne]
  have hset : Iic t \ Iic s = Ioc s t := by
    ext x
    simp [and_comm]
  have he := measureReal_sdiff (μ := μ.renewalMeasure)
    (Iic_subset_Iic.2 hst) measurableSet_Iic measure_Iic_lt_top.ne
  rw [hset, hmass, hmass] at he
  linarith

/-- The real increment of the renewal function over a window is its renewal mass.
The artificial arrival at zero is excluded, and genuine zero-time arrivals cancel. -/
theorem toReal_renewalFunction_add_sub [SFinite μ] [IsLocallyFiniteMeasure μ.renewalMeasure]
    (t u : ℝ≥0) :
    (μ.renewalFunction (t + u)).toReal - (μ.renewalFunction t).toReal =
      μ.renewalMeasure.real (Ioc t (t + u)) :=
  μ.toReal_renewalFunction_sub le_self_add

end RenewalFunction

end MeasureTheory.Measure

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0}

/-- **The renewal function is the expected count.** For independent, identically distributed
increments, the expected number of arrivals in `[0, t]` is the renewal function of the common law
of the increments. No assumption is made on the atom of the law at zero, and both sides may be
infinite. -/
theorem lintegral_renewalCount (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (t : ℝ≥0) :
    ∫⁻ ω, renewalCount T t ω ∂P = (P.map (T 0)).renewalFunction t := by
  have := hindep.isProbabilityMeasure
  have hS (n : ℕ) := hasLaw_arrival hindep hid n
  -- The `n`-th term of the series defining the count is the indicator of `{arrival ≤ t}`.
  have hterm (n : ℕ) (ω : Ω) : (if arrival T (n + 1) ω ≤ t then (1 : ℝ≥0∞) else 0) =
      (arrival T (n + 1) ⁻¹' Iic t).indicator (fun _ ↦ 1) ω := by
    by_cases h : arrival T (n + 1) ω ≤ t <;> simp [h]
  have hnull (n : ℕ) : NullMeasurableSet (arrival T (n + 1) ⁻¹' Iic t) P :=
    (hS (n + 1)).aemeasurable.nullMeasurableSet_preimage measurableSet_Iic
  simp only [renewalCount_def, hterm]
  rw [lintegral_tsum fun n ↦ aemeasurable_const.indicator₀ (hnull n),
    Measure.renewalFunction_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_indicator_const₀ (hnull n), one_mul, ← (hS (n + 1)).map_eq,
    Measure.map_apply_of_aemeasurable (hS (n + 1)).aemeasurable measurableSet_Iic]

/-- The real form of `TauCeti.Probability.lintegral_renewalCount`: for independent, identically
distributed increments that are not almost surely zero, the mean of the natural-valued count at
time `t` is the renewal function of the increment law. -/
theorem integral_renewalCountNat (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1) (t : ℝ≥0) :
    ∫ ω, (renewalCountNat T t ω : ℝ) ∂P = ((P.map (T 0)).renewalFunction t).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ by positivity)
    (by fun_prop), ← lintegral_renewalCount hindep hid t]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_natCast_renewalCountNat hindep hid hzero] with ω hω
  rw [ENNReal.ofReal_natCast, hω t]

end TauCeti.Probability

namespace MeasureTheory.Measure

variable (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]

/-- **The renewal function is finite.** For a probability measure `μ` on `ℝ≥0` that is not the
point mass at zero, the renewal function is finite at every time. No assumption is made on the
mean of `μ`. -/
theorem renewalFunction_lt_top (hμ : μ {0} < 1) (t : ℝ≥0) : μ.renewalFunction t < ∞ := by
  -- Realize i.i.d. increments with law `μ` as the coordinates of the product measure.
  set P := Measure.infinitePi fun _ : ℕ ↦ μ
  have hT : ∀ n, Measurable fun w : ℕ → ℝ≥0 ↦ w n := measurable_pi_apply
  have hindep : iIndepFun _ P := TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hid (n : ℕ) : IdentDistrib _ _ P P := μ.identDistrib_eval_infinitePi n 0
  have hmap : ∀ n, P.map (fun w ↦ w n) = μ := fun n ↦ infinitePi_map_eval _ n
  have hzero : P {w | w 0 = 0} < 1 := by
    rwa [← hmap 0, map_apply (hT 0) (measurableSet_singleton 0)] at hμ
  rw [← hmap 0, ← TauCeti.Probability.lintegral_renewalCount hindep hid t]
  simpa using TauCeti.Probability.lintegral_renewalCount_pow_lt_top hT hindep hid hzero t 1

/-- The real-valued renewal function is nondecreasing for a probability law not concentrated
at zero. -/
theorem monotone_toReal_renewalFunction (hμ : μ {0} < 1) :
    Monotone (fun t ↦ (μ.renewalFunction t).toReal) :=
  fun _ t h ↦ ENNReal.toReal_mono (μ.renewalFunction_lt_top hμ t).ne
    (μ.monotone_renewalFunction h)

/-- The renewal measure of a probability measure on `ℝ≥0` other than the point mass at zero is
finite on every bounded interval `[0, t]`. -/
theorem renewalMeasure_Iic_lt_top (hμ : μ {0} < 1) (t : ℝ≥0) : μ.renewalMeasure (Iic t) < ∞ := by
  rw [renewalMeasure_Iic]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, renewalFunction_lt_top μ hμ t⟩

/-- The cumulative real mass of the renewal measure tends to infinity for a probability law
that is not concentrated at zero. -/
theorem tendsto_renewalMeasure_real_Iic_atTop (hμ : μ {0} < 1) :
    Tendsto (fun t : ℝ≥0 ↦ μ.renewalMeasure.real (Iic t)) atTop atTop := by
  have hmass : μ.renewalMeasure univ = ∞ := by
    rw [renewalMeasure_apply]
    simp only [measure_univ, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
  have hreal (t : ℝ≥0) : ENNReal.ofReal (μ.renewalMeasure.real (Iic t)) =
      μ.renewalMeasure (Iic t) := ofReal_measureReal (μ.renewalMeasure_Iic_lt_top hμ t).ne
  apply ENNReal.tendsto_ofReal_nhds_top.mp
  simpa only [hreal, hmass] using tendsto_measure_Iic_atTop μ.renewalMeasure

/-- The renewal measure of a probability measure on `ℝ≥0` other than the point mass at zero is
locally finite. -/
theorem isLocallyFiniteMeasure_renewalMeasure (hμ : μ {0} < 1) :
    IsLocallyFiniteMeasure μ.renewalMeasure :=
  ⟨fun t ↦ ⟨Iic (t + 1), Iic_mem_nhds (lt_add_one t), renewalMeasure_Iic_lt_top μ hμ _⟩⟩

/-- **Right continuity of the renewal function** of a probability measure on `ℝ≥0`. For the point
mass at zero the renewal function is constantly infinite. -/
theorem continuousWithinAt_renewalFunction_Ici (t : ℝ≥0) :
    ContinuousWithinAt μ.renewalFunction (Ici t) t := by
  by_cases hμ : μ {0} < 1
  swap
  · -- the point mass at zero has infinite renewal function, which is constant
    have hdirac : μ = dirac 0 :=
      eq_dirac_of_measure_singleton_eq_one (le_antisymm prob_le_one (not_lt.1 hμ))
    have hinf : μ.renewalFunction = fun _ ↦ ∞ := by
      funext u
      simp [renewalFunction_eq_tsum, hdirac]
    rw [hinf]
    exact continuousWithinAt_const
  have hf : μ.renewalFunction = (μ ∗ μ.renewalMeasure) ∘ Iic :=
    funext fun t ↦ renewalFunction_def μ t
  have hinter : ⋂ r > t, Iic r = Iic t := by
    ext x
    simpa using forall_gt_imp_ge_iff_le_of_dense (a₁ := x) (a₂ := t)
  rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hf, Function.comp_apply, ← hinter]
  refine tendsto_measure_biInter_gt (fun r _ ↦ measurableSet_Iic.nullMeasurableSet)
    (fun _ _ _ h ↦ Iic_subset_Iic.2 h) ⟨t + 1, lt_add_one t, ?_⟩
  exact (renewalFunction_lt_top μ hμ (t + 1)).ne

end MeasureTheory.Measure
