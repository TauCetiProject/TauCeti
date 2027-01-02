/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Excess.Basic

/-!
# The last renewal before a fixed time

For a renewal process with increments `T`, the *last renewal* at or before `t` is the arrival
`G t = arrival T (N t)`, where `N t = renewalCountNat T t` is the count at `t`; the arrival
`arrival T 0 = 0` counts as a renewal. On a nonexplosive path it is the largest arrival which is at
most `t`, and there the excess `E t = renewalExcess T t` is the time from `t` to the next arrival,
so that `G t` and `E t` locate the interval between consecutive arrivals which contains `t`. On the
other paths `G t` is `0`.

Let `y ≤ t`. On every path, `G t ≤ y` and `x < E t` hold exactly when the excess at the earlier time
`y` exceeds `t - y + x`; on a nonexplosive path both say that no arrival falls in `(y, t + x]`. The
joint law of `(G t, E t)` for independent increments with common law `F` is therefore given by the
law of the excess: if `U = ∑ n, F^{∗n}` is the renewal measure, then

```text
P(G t ≤ y, x < E t) = ∫_{[0, y]} F((t - s + x, ∞)) U(ds),   y ≤ t.
```

At a point, `P(G t = s, x < E t) = U({s}) F((t - s + x, ∞))` for `s ≤ t`. When `F({0}) < 1`, almost
every path is nonexplosive, so that `E t > 0` almost surely, and the point masses of the law of
`G t` are `P(G t = s) = U({s}) F((t - s, ∞))`.

## Main results

* `TauCeti.Probability.arrival_renewalCountNat_le_and_lt_renewalExcess_iff`: the event
  `{G t ≤ y, x < E t}` in terms of the excess at `y`.
* `TauCeti.Probability.measureReal_lastRenewal_le_lt_renewalExcess`: the joint law of the last
  renewal and the excess.
* `TauCeti.Probability.measureReal_lastRenewal_eq_lt_renewalExcess`: the joint law at a point.
* `TauCeti.Probability.measureReal_lastRenewal_eq`: the point masses of the law of the last renewal.

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, 2nd
  edition, Wiley, 1971, Chapter XI.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {T : ℕ → Ω → ℝ≥0}

/-- For `y ≤ t`, the last renewal at or before `t` is at most `y` and the excess at `t` exceeds `x`
exactly when the excess at `y` exceeds `t - y + x`. This holds on every path. -/
theorem arrival_renewalCountNat_le_and_lt_renewalExcess_iff {ω : Ω} {t y : ℝ≥0} (hy : y ≤ t)
    (x : ℝ≥0) :
    arrival T (renewalCountNat T t ω) ω ≤ y ∧ x < renewalExcess T t ω ↔
      t - y + x < renewalExcess T y ω := by
  have hyx : y + (t - y + x) = t + x := by rw [← add_assoc, add_tsub_cancel_of_le hy]
  by_cases hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop
  · rw [lt_renewalExcess_iff (t := y) (x := t - y + x) hω, hyx]
    constructor
    · rintro ⟨hG, hx⟩
      exact ⟨_, hG, ((renewalCountNat_eq_and_lt_renewalExcess_iff hω).1 ⟨rfl, hx⟩).2⟩
    · rintro ⟨n, hn, hnx⟩
      obtain ⟨hN, hx⟩ := (renewalCountNat_eq_and_lt_renewalExcess_iff hω).2 ⟨hn.trans hy, hnx⟩
      exact ⟨hN ▸ hn, hx⟩
  · simp only [renewalExcess_def, renewalCountNat_eq_zero_of_not_tendsto T hω, zero_add]
    rw [lt_tsub_iff_left, lt_tsub_iff_left, hyx, arrival_zero]
    exact and_iff_right zero_le

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- **The joint law of the last renewal and the excess.** For independent increments with common law
`F`, renewal measure `U` and `y ≤ t`, the last renewal at or before `t` is at most `y` and the
excess at `t` exceeds `x` with probability `∫_{[0, y]} F((t - s + x, ∞)) U(ds)`. -/
theorem measureReal_lastRenewal_le_lt_renewalExcess (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) {t y : ℝ≥0} (hy : y ≤ t) (x : ℝ≥0) :
    P.real {ω | arrival T (renewalCountNat T t ω) ω ≤ y ∧ x < renewalExcess T t ω} =
      ∫ s in Iic y, (P.map (T 0)).real (Ioi (t - s + x)) ∂(P.map (T 0)).renewalMeasure := by
  simp only [arrival_renewalCountNat_le_and_lt_renewalExcess_iff hy]
  rw [measureReal_lt_renewalExcess hindep hid, renewalConv_def]
  refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
  rw [← add_assoc, add_comm (y - s), tsub_add_tsub_cancel hy hs]

/-- **The joint law of the last renewal and the excess, at a point.** For independent increments
with common law `F`, renewal measure `U` and `s ≤ t`, the last renewal at or before `t` is `s` and
the excess at `t` exceeds `x` with probability `U({s}) F((t - s + x, ∞))`. If the increments are
almost surely zero, both sides vanish. -/
theorem measureReal_lastRenewal_eq_lt_renewalExcess (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) {t s : ℝ≥0} (hs : s ≤ t) (x : ℝ≥0) :
    P.real {ω | arrival T (renewalCountNat T t ω) ω = s ∧ x < renewalExcess T t ω} =
      (P.map (T 0)).renewalMeasure.real {s} * (P.map (T 0)).real (Ioi (t - s + x)) := by
  have := hindep.isProbabilityMeasure
  have hT (i : ℕ) : AEMeasurable (T i) P := (hid i).aemeasurable_fst
  have hG := (aemeasurable_arrival_renewalCountNat hT t).restrict
    (s := {ω | x < renewalExcess T t ω})
  have hE : NullMeasurableSet {ω | x < renewalExcess T t ω} P :=
    (aemeasurable_renewalExcess hT t).nullMeasurableSet_preimage measurableSet_Ioi
  have hle (ω : Ω) : arrival T (renewalCountNat T t ω) ω ≤ t := by
    by_cases hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop
    · exact arrival_renewalCountNat_le hω t
    · simp [renewalCountNat_eq_zero_of_not_tendsto T hω]
  -- The law of `G t` on `{x < E t}` has density `F((t - · + x, ∞))` with respect to `U` on
  -- `[0, t]`, because the two measures agree on every `[0, y]`.
  have hlaw : (P.restrict {ω | x < renewalExcess T t ω}).map
        (fun ω ↦ arrival T (renewalCountNat T t ω) ω) =
      ((P.map (T 0)).renewalMeasure.restrict (Iic t)).withDensity
        fun s ↦ P.map (T 0) (Ioi (t - s + x)) := by
    refine Measure.ext_of_Iic _ _ fun y ↦ ?_
    have hy : min y t ≤ t := min_le_right y t
    have hset : (fun ω ↦ arrival T (renewalCountNat T t ω) ω) ⁻¹' Iic y ∩
        {ω | x < renewalExcess T t ω} = {ω | t - min y t + x < renewalExcess T (min y t) ω} := by
      ext ω
      simp [← arrival_renewalCountNat_le_and_lt_renewalExcess_iff hy, hle ω]
    rw [Measure.map_apply_of_aemeasurable hG measurableSet_Iic, Measure.restrict_apply₀' hE, hset,
      measure_lt_renewalExcess hindep hid, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Iic]
    refine setLIntegral_congr_fun measurableSet_Iic fun r hr ↦ ?_
    rw [← add_assoc, add_comm (min y t - r), tsub_add_tsub_cancel hy hr]
  have hmass := congrArg (· {s}) hlaw
  simp only [Measure.map_apply_of_aemeasurable hG (measurableSet_singleton s),
    Measure.restrict_apply₀' hE, withDensity_apply _ (measurableSet_singleton s),
    lintegral_singleton, Measure.restrict_apply (measurableSet_singleton s),
    inter_eq_left.2 (singleton_subset_iff.2 (mem_Iic.2 hs))] at hmass
  have hpoint : {ω | arrival T (renewalCountNat T t ω) ω = s ∧ x < renewalExcess T t ω} =
      (fun ω ↦ arrival T (renewalCountNat T t ω) ω) ⁻¹' {s} ∩ {ω | x < renewalExcess T t ω} := by
    ext ω
    simp
  rw [hpoint, measureReal_def, hmass, ENNReal.toReal_mul, mul_comm, measureReal_def,
    measureReal_def]

/-- **The point masses of the law of the last renewal.** For independent increments with common law
`F` that are not almost surely zero, renewal measure `U` and `s ≤ t`, the last renewal at or before
`t` is `s` with probability `U({s}) F((t - s, ∞))`. -/
theorem measureReal_lastRenewal_eq (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1) {t s : ℝ≥0}
    (hs : s ≤ t) :
    P.real {ω | arrival T (renewalCountNat T t ω) ω = s} =
      (P.map (T 0)).renewalMeasure.real {s} * (P.map (T 0)).real (Ioi (t - s)) := by
  rw [← add_zero (t - s), ← measureReal_lastRenewal_eq_lt_renewalExcess hindep hid hs 0]
  refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [ae_tendsto_arrival_atTop hindep hid hzero] with ω hω
  exact (and_iff_left (renewalExcess_pos hω t)).symm

end TauCeti.Probability
