/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Indicator
import TauCeti.MeasureTheory.Measure.AEMeasurable

/-!
# Almost everywhere eventually constant sequences of maps

Let `F n : α → β` be almost everywhere measurable maps, and let `g : α → β` be a map such that,
for almost every `a`, the sequence `F n a` is eventually equal to `g a`. No topology on `β` is
necessary. Then `g` is almost everywhere measurable (`AEMeasurable.of_ae_eventually_eq`), and for
a finite measure, the measures of the preimages of a measurable set `A` under `F n` tend to the
measure of the preimage under `g`.

## Main results

* `MeasureTheory.tendsto_measure_preimage_of_ae_eventually_eq`: the measures of the preimages of
  a measurable set converge.
-/

public section

open MeasureTheory Filter Topology

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
  {F : ℕ → α → β} {g : α → β}

/-- If each `F n` is almost everywhere measurable and for almost every `a` the sequence `F n a`
is eventually equal to `g a`, then for a finite measure and a measurable set `A`, the measure of
`F n ⁻¹' A` tends to the measure of `g ⁻¹' A`. -/
theorem MeasureTheory.tendsto_measure_preimage_of_ae_eventually_eq [IsFiniteMeasure μ]
    (hF : ∀ n, AEMeasurable (F n) μ) (h : ∀ᵐ a ∂μ, ∀ᶠ n in atTop, F n a = g a) {A : Set β}
    (hA : MeasurableSet A) : Tendsto (fun n => μ (F n ⁻¹' A)) atTop (𝓝 (μ (g ⁻¹' A))) := by
  have hg := AEMeasurable.of_ae_eventually_eq hF h
  -- Pass to measurable representatives, whose preimages of `A` are measurable.
  have hlim : ∀ᵐ a ∂μ, ∀ᶠ n in atTop, a ∈ (hF n).mk (F n) ⁻¹' A ↔ a ∈ hg.mk g ⁻¹' A := by
    filter_upwards [h, ae_all_iff.2 fun n => (hF n).ae_eq_mk, hg.ae_eq_mk] with a ha hmk hgmk
    exact ha.mono fun n hn => by rw [Set.mem_preimage, Set.mem_preimage, ← hmk n, hn, hgmk]
  rw [measure_congr (hg.ae_eq_mk.preimage A)]
  exact (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    (hg.measurable_mk hA) (fun n => (hF n).measurable_mk hA) hlim).congr fun n =>
      measure_congr ((hF n).ae_eq_mk.preimage A).symm
