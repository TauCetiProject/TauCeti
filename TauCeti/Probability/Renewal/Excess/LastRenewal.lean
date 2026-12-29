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
most `t`, and on the other paths it is `0`. Together with the excess `E t`, the time from `t` to the
next arrival, it locates the interval between consecutive arrivals which contains `t`.

For `y ≤ t`, no arrival falls in `(y, t + x]` exactly when `G t ≤ y` and `x < E t`, which says that
the excess at the earlier time `y` exceeds `t - y + x`. The joint law of `(G t, E t)` for
independent increments with common law `F` is therefore given by the law of the excess: if
`U = ∑ n, F^{∗n}` is the renewal measure, then

```text
P(G t ≤ y, x < E t) = ∫_{[0, y]} F((t - s + x, ∞)) U(ds),   y ≤ t.
```

## Main results

* `TauCeti.Probability.arrival_renewalCountNat_le_and_lt_renewalExcess_iff`: the event
  `{G t ≤ y, x < E t}` in terms of the excess at `y`.
* `TauCeti.Probability.measureReal_lastRenewal_le_lt_renewalExcess`: the joint law of the last
  renewal and the excess.
* `TauCeti.Probability.measurable_arrival_renewalCountNat`,
  `TauCeti.Probability.aemeasurable_arrival_renewalCountNat`: measurability of the last renewal.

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

/-- The last renewal at or before a fixed time is measurable. -/
@[fun_prop]
theorem measurable_arrival_renewalCountNat (hT : ∀ n, Measurable (T n)) (t : ℝ≥0) :
    Measurable fun ω ↦ arrival T (renewalCountNat T t ω) ω := by
  have harr : Measurable fun ω n ↦ arrival T n ω :=
    measurable_pi_iff.2 fun n ↦ measurable_arrival hT n
  exact harr.eval_index (measurable_renewalCountNat hT t)

/-- If every increment is almost-everywhere measurable, so is the last renewal at or before every
time `t`. -/
@[fun_prop]
theorem aemeasurable_arrival_renewalCountNat (hT : ∀ n, AEMeasurable (T n) P) (t : ℝ≥0) :
    AEMeasurable (fun ω ↦ arrival T (renewalCountNat T t ω) ω) P := by
  refine (measurable_arrival_renewalCountNat (fun n ↦ (hT n).measurable_mk) t).aemeasurable.congr ?_
  filter_upwards [arrival_congr_ae fun n ↦ (hT n).ae_eq_mk,
    renewalCountNat_congr_ae fun n ↦ (hT n).ae_eq_mk] with ω harr hcount
  rw [hcount, harr]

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

end TauCeti.Probability
