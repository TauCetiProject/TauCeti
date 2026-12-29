/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Integrals over a half-plane

On a linearly ordered space `α`, the half-plane `{(s, t) | s < t}` and the closed half-plane
`{(s, t) | s ≤ t}` of `α × α` are measurable, and slicing them along either coordinate gives
half-lines. This file records the resulting order-exchange identities for lower integrals:

* integrating over `s < t` in either order gives the same result;
* for every set `S`, `∫_S μ (S ∩ [t, ∞)) dμ(t) = ∫_S μ (S ∩ (-∞, t]) dμ(t)`, both being the
  `μ ⊗ μ`-measure of the pairs `s ≤ t` in `S × S`;
* `μ(S)² ≤ 2 ∫_S μ (S ∩ (-∞, t]) dμ(t)`, the inequality `∫ F dF ≥ F² / 2` for a distribution
  function `F`.

## Main results

* `MeasureTheory.Measure.lintegral_lintegral_Ioi_eq_lintegral_lintegral_Iio`: Tonelli's theorem
  over the half-plane `s < t`.
* `MeasureTheory.Measure.setLIntegral_measure_inter_Ici_eq`
* `MeasureTheory.Measure.measure_sq_le_two_mul_setLIntegral_measure_inter_Iic`
-/

public section

open Function Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [TopologicalSpace α] [LinearOrder α] [OrderClosedTopology α]
  [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]

/-- **Tonelli's theorem over a half-plane.** Integrating over `{s < t}` in either order gives the
same result. -/
theorem lintegral_lintegral_Ioi_eq_lintegral_lintegral_Iio (μ ν : Measure α) [SFinite μ]
    [SFinite ν] {f : α → α → ℝ≥0∞} (hf : AEMeasurable (uncurry f) (μ.prod ν)) :
    ∫⁻ s, ∫⁻ t in Ioi s, f s t ∂ν ∂μ = ∫⁻ t, ∫⁻ s in Iio t, f s t ∂μ ∂ν := by
  set A : Set (α × α) := {p | p.1 < p.2}
  have hA : AEMeasurable (uncurry fun s t ↦ A.indicator (uncurry f) (s, t)) (μ.prod ν) :=
    hf.indicator (measurableSet_lt measurable_fst measurable_snd)
  calc ∫⁻ s, ∫⁻ t in Ioi s, f s t ∂ν ∂μ = ∫⁻ s, ∫⁻ t, A.indicator (uncurry f) (s, t) ∂ν ∂μ := by
        refine lintegral_congr fun s ↦ ?_
        rw [← lintegral_indicator measurableSet_Ioi]
        exact lintegral_congr fun t ↦ by simp [A, indicator_apply]
    _ = ∫⁻ t, ∫⁻ s, A.indicator (uncurry f) (s, t) ∂μ ∂ν := lintegral_lintegral_swap hA
    _ = ∫⁻ t, ∫⁻ s in Iio t, f s t ∂μ ∂ν := by
        refine lintegral_congr fun t ↦ ?_
        rw [← lintegral_indicator measurableSet_Iio]
        exact lintegral_congr fun s ↦ by simp [A, indicator_apply]

/-- For every set `S`, `∫_S μ (S ∩ [t, ∞)) dμ(t) = ∫_S μ (S ∩ (-∞, t]) dμ(t)`: both are the
`μ ⊗ μ`-measure of `{(s, t) ∈ S × S | s ≤ t}`. -/
theorem setLIntegral_measure_inter_Ici_eq (μ : Measure α) [SFinite μ] (S : Set α) :
    ∫⁻ t in S, μ (S ∩ Ici t) ∂μ = ∫⁻ t in S, μ (S ∩ Iic t) ∂μ := by
  have hle : MeasurableSet {z : α × α | z.1 ≤ z.2} :=
    measurableSet_le measurable_fst measurable_snd
  have h := (prod_apply (μ := μ.restrict S) (ν := μ.restrict S) hle).symm.trans
    (prod_apply_symm hle)
  change ∫⁻ x, μ.restrict S (Ici x) ∂μ.restrict S = ∫⁻ y, μ.restrict S (Iic y) ∂μ.restrict S at h
  simpa only [restrict_apply measurableSet_Ici, restrict_apply measurableSet_Iic,
    inter_comm _ S] using h

/-- **`∫ F dF ≥ F² / 2`.** For every set `S`, `μ(S)² ≤ 2 ∫_S μ (S ∩ (-∞, t]) dμ(t)`: the
square `S × S` is covered by the pairs `s ≤ t` and the pairs `t ≤ s`, and each of these has
`μ ⊗ μ`-measure `∫_S μ (S ∩ (-∞, t]) dμ(t)`. -/
theorem measure_sq_le_two_mul_setLIntegral_measure_inter_Iic (μ : Measure α) [SFinite μ]
    (S : Set α) :
    μ S ^ 2 ≤ 2 * ∫⁻ t in S, μ (S ∩ Iic t) ∂μ := by
  set ν := μ.restrict S
  have hA : ν.prod ν {z | z.1 ≤ z.2} = ∫⁻ t in S, μ (S ∩ Iic t) ∂μ := by
    rw [prod_apply_symm (measurableSet_le measurable_fst measurable_snd)]
    change ∫⁻ y, ν (Iic y) ∂ν = _
    simp only [ν, restrict_apply measurableSet_Iic, inter_comm _ S]
  have hB : ν.prod ν {z | z.2 ≤ z.1} = ∫⁻ t in S, μ (S ∩ Iic t) ∂μ := by
    rw [prod_apply (measurableSet_le measurable_snd measurable_fst)]
    change ∫⁻ x, ν (Iic x) ∂ν = _
    simp only [ν, restrict_apply measurableSet_Iic, inter_comm _ S]
  calc μ S ^ 2 = ν.prod ν univ := by
        rw [← univ_prod_univ, prod_prod, restrict_apply_univ, sq]
    _ ≤ ν.prod ν ({z | z.1 ≤ z.2} ∪ {z | z.2 ≤ z.1}) :=
        measure_mono fun z _ ↦ le_total z.1 z.2
    _ ≤ ν.prod ν {z | z.1 ≤ z.2} + ν.prod ν {z | z.2 ≤ z.1} := measure_union_le _ _
    _ = 2 * ∫⁻ t in S, μ (S ∩ Iic t) ∂μ := by rw [hA, hB, two_mul]

end MeasureTheory.Measure
