/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Indicator
import TauCeti.MeasureTheory.Measure.AEMeasurable

/-!
# Measures of almost surely eventual limits of events

Under a finite measure, an almost surely eventual limit of measurable events of constant
measure has the same measure. The limiting event need not itself be measurable: its measurable
representative is the `liminf` of the approximating events. This allows event identities to pass
to limits without completeness of the ambient sigma-algebra.

Under a finite measure, if almost every sequence `F n a` of values of almost everywhere
measurable maps is eventually equal to `g a`, then the measures of the preimages of a measurable
set under `F n` tend to the measure of its preimage under `g`
(`MeasureTheory.tendsto_measure_preimage_of_ae_eventually_eq`).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TauCeti

/-- An almost surely eventual limit of measurable events of constant measure has that measure.
The limiting event itself need not be measurable. -/
theorem measure_eq_of_ae_eventually_mem_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {E : ℕ → Set Ω} {F : Set Ω} {a : ℝ≥0∞}
    (hmE : ∀ n, MeasurableSet (E n)) (hE : ∀ n, P (E n) = a)
    (hlim : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ E n ↔ ω ∈ F) : P F = a := by
  -- Replace the possibly nonmeasurable limit by its measurable eventual-event version.
  let L := liminf E atTop
  have hmL : MeasurableSet L := MeasurableSet.measurableSet_liminf hmE
  have hLF : L =ᵐ[P] F := by
    filter_upwards [hlim] with ω hω
    exact mem_liminf_iff_eventually_mem.trans ((eventually_congr hω).trans eventually_const)
  have hconv : Tendsto (fun n => P (E n)) atTop (𝓝 (P L)) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hmL hmE
    filter_upwards [hlim, hLF] with ω hω hLFω
    simpa only [hLFω] using hω
  have heq : P L = a :=
    tendsto_nhds_unique hconv (by simpa only [hE] using tendsto_const_nhds)
  exact (measure_congr hLF).symm.trans heq

end TauCeti

/-- If each `F n` is almost everywhere measurable and for almost every `a` the sequence `F n a`
is eventually equal to `g a`, then for a finite measure and a measurable set `A`, the measure of
`F n ⁻¹' A` tends to the measure of `g ⁻¹' A`. -/
theorem MeasureTheory.tendsto_measure_preimage_of_ae_eventually_eq {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [IsFiniteMeasure μ]
    {F : ℕ → α → β} {g : α → β}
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
