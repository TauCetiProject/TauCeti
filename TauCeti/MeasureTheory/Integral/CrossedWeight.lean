/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# Crossed-weight Cauchy–Schwarz bounds for Lebesgue integrals

This file collects two Cauchy–Schwarz estimates for Lebesgue integrals in which a weight `w` is
crossed between two factors along a map `T : α → α`:

* `TauCeti.sq_lintegral_le_of_crossed_weight`: if `f x ^ 2 ≤ K * (B x * w x) * (B' (T x) * w (T x))`
  wherever `f x ≠ 0`, then `(∫⁻ x, f x ∂μ) ^ 2` is bounded by `K * (D * D') * I * I'` from bounds
  on the crossed integrals `∫⁻ x, B' (T x) * w x ∂μ` and `∫⁻ x, B x * w (T x) ∂μ`.
* `TauCeti.sq_lintegral_le_of_crossed_div`: the corresponding division form
  `f x ^ 2 ≤ K * (B x / d x) * (B' (T x) / d (T x))` when `B` and `B'` vanish outside a set `S`,
  crossing `S.indicator (fun x ↦ (d x)⁻¹)`.

## Provenance

Adapted from the crossed-weight Cauchy–Schwarz step of
`New.Floors.Gauge.sq_lintegral_le_mul_lintegral` in `grh/src/New/Spanning/Frames/Gains.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1` (Apache 2.0, Copyright 2026
Anthropic, PBC), abstracted from `PlaceData` and `depthWeight` to arbitrary measurable spaces and
weight functions.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- Crossed-weight Cauchy–Schwarz bound for Lebesgue integrals: if
`f x ^ 2 ≤ K * (B x * w x) * (B' (T x) * w (T x))` wherever `f x ≠ 0`, and the crossed integrals
`∫⁻ x, B' (T x) * w x ∂μ` and `∫⁻ x, B x * w (T x) ∂μ` are bounded by `D' * I'` and `D * I`, then
`(∫⁻ x, f x ∂μ) ^ 2 ≤ K * (D * D') * I * I'`. -/
theorem sq_lintegral_le_of_crossed_weight {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : α → α} {f B B' w : α → ℝ≥0∞} {K D D' I I' : ℝ≥0∞}
    (hB'w : AEMeasurable (fun x ↦ B' (T x) * w x) μ)
    (hBw : AEMeasurable (fun x ↦ B x * w (T x)) μ)
    (hf : ∀ x, f x ≠ 0 → f x ^ 2 ≤ K * (B x * w x) * (B' (T x) * w (T x)))
    (h_first : ∫⁻ x, B' (T x) * w x ∂μ ≤ D' * I')
    (h_second : ∫⁻ x, B x * w (T x) ∂μ ≤ D * I) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ K * (D * D') * I * I' := by
  have h_cross : ∀ᵐ x ∂μ, f x ^ 2 ≤ B' (T x) * w x * (K * (B x * w (T x))) :=
    Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : f x = 0
      · simp [hx]
      · exact (hf x hx).trans_eq (by ring)
  calc (∫⁻ x, f x ∂μ) ^ 2
    _ ≤ (∫⁻ x, B' (T x) * w x ∂μ) * ∫⁻ x, K * (B x * w (T x)) ∂μ :=
      MeasureTheory.sq_lintegral_le hB'w (hBw.const_mul K) h_cross
    _ = (∫⁻ x, B' (T x) * w x ∂μ) * (K * ∫⁻ x, B x * w (T x) ∂μ) := by
      rw [lintegral_const_mul'' K hBw]
    _ ≤ (D' * I') * (K * (D * I)) := by gcongr
    _ = K * (D * D') * I * I' := by ring

/-- Division form of `TauCeti.sq_lintegral_le_of_crossed_weight`: if `B` and `B'` vanish outside a
set `S` and `f x ^ 2 ≤ K * (B x / d x) * (B' (T x) / d (T x))` wherever `f x ≠ 0`, then crossing
the truncated inverse weight `w x = S.indicator (fun x ↦ (d x)⁻¹) x` bounds `(∫⁻ x, f x ∂μ) ^ 2`. -/
theorem sq_lintegral_le_of_crossed_div {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {T : α → α} {f B B' d : α → ℝ≥0∞} {K D D' I I' : ℝ≥0∞}
    (hBS : ∀ x, x ∉ S → B x = 0) (hB'S : ∀ x, x ∉ S → B' x = 0)
    (hB'w : AEMeasurable (fun x ↦ B' (T x) * S.indicator (fun y ↦ (d y)⁻¹) x) μ)
    (hBw : AEMeasurable (fun x ↦ B x * S.indicator (fun y ↦ (d y)⁻¹) (T x)) μ)
    (hf : ∀ x, f x ≠ 0 → f x ^ 2 ≤ K * (B x / d x) * (B' (T x) / d (T x)))
    (h_first : ∫⁻ x, B' (T x) * S.indicator (fun y ↦ (d y)⁻¹) x ∂μ ≤ D' * I')
    (h_second : ∫⁻ x, B x * S.indicator (fun y ↦ (d y)⁻¹) (T x) ∂μ ≤ D * I) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ K * (D * D') * I * I' := by
  have h_eq {Φ : α → ℝ≥0∞} (hΦ : ∀ x, x ∉ S → Φ x = 0) (x : α) :
      Φ x / d x = Φ x * S.indicator (fun y ↦ (d y)⁻¹) x := by
    by_cases hx : x ∈ S
    · simp [hx, div_eq_mul_inv]
    · simp [hΦ x hx]
  refine sq_lintegral_le_of_crossed_weight hB'w hBw (fun x hx ↦ ?_) h_first h_second
  simpa only [← h_eq hBS x, ← h_eq hB'S (T x)] using hf x hx

end TauCeti
