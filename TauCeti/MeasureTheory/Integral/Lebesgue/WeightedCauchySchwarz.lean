/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# Weighted Cauchy–Schwarz with a change of variables

An overlap integral between two cutoffs is bounded by two weighted energies. A common density
can include both cutoff factors, so the cutoffs need not be indicators. A measure-preserving
equivalence puts the second energy in the coordinates of the second cutoff, where it carries
the reciprocal weight.

The change-of-variables formulation follows the weighted estimate in
`New.Filling.amplitudeMajorant_sq_le` of `grh/src/New/Spanning/RemainingTerms/SchurTest.lean` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh).

The file also has crossed-weight forms along a map `T : α → α`. If
`f x ^ 2 ≤ K * (B x * w x) * (B' (T x) * w (T x))`, regrouping pairs `B x` with the weight
`w (T x)` at the other point and `B' (T x)` with `w x`, so the two factors can be estimated
separately:

* `TauCeti.sq_lintegral_le_of_crossed_weight`:
  `(∫⁻ x, f x ∂μ) ^ 2 ≤ K * (∫⁻ x, B x * w (T x) ∂μ) * ∫⁻ x, B' (T x) * w x ∂μ`.
* `TauCeti.sq_lintegral_le_of_crossed_div`: the division form
  `f x ^ 2 ≤ K * (B x / d x) * (B' (T x) / d (T x))`, when `B` and `B'` vanish outside a set `S`,
  with the truncated inverse weight `w = S.indicator (fun x ↦ (d x)⁻¹)`.

They are adapted from the crossed-weight Cauchy–Schwarz step of
`New.Floors.Gauge.sq_lintegral_le_mul_lintegral` in `grh/src/New/Spanning/Frames/Gains.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1` (Apache 2.0, Copyright 2026
Anthropic, PBC), abstracted from `PlaceData` and `depthWeight` to arbitrary measurable spaces and
weight functions.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- Weighted Cauchy–Schwarz for an overlap along a measure-preserving equivalence.
All three integrals use the common density `d`. The second energy is over the reversed overlap,
with both the density and the reciprocal weight transported by the inverse equivalence. -/
theorem _root_.MeasureTheory.MeasurePreserving.setLIntegral_mul_comp_sq_le_weighted
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {e : α ≃ᵐ β} (he : MeasurePreserving e μ ν) {s : Set α} {t : Set β}
    {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} {d w : α → ℝ≥0∞}
    (hf : AEMeasurable f (μ.restrict (s ∩ e ⁻¹' t)))
    (hg : AEMeasurable g (ν.restrict (t ∩ e.symm ⁻¹' s)))
    (hd : AEMeasurable d (μ.restrict (s ∩ e ⁻¹' t)))
    (hw : AEMeasurable w (μ.restrict (s ∩ e ⁻¹' t)))
    (hw' : ∀ᵐ x ∂(μ.restrict (s ∩ e ⁻¹' t)).withDensity d,
      f x * g (e x) ≠ 0 → w x ≠ 0 ∧ w x ≠ ∞) :
    (∫⁻ x in s ∩ e ⁻¹' t, d x * (f x * g (e x)) ∂μ) ^ 2 ≤
      (∫⁻ x in s ∩ e ⁻¹' t, d x * (f x ^ 2 * w x) ∂μ) *
      (∫⁻ y in t ∩ e.symm ⁻¹' s, d (e.symm y) * (g y ^ 2 / w (e.symm y)) ∂ν) := by
  have hs : e ⁻¹' (t ∩ e.symm ⁻¹' s) = s ∩ e ⁻¹' t := by
    ext x
    simp [and_comm]
  have hp := he.restrict_preimage_emb e.measurableEmbedding (t ∩ e.symm ⁻¹' s)
  rw [hs] at hp
  have hg' : AEMeasurable (fun x ↦ g (e x)) (μ.restrict (s ∩ e ⁻¹' t)) :=
    (hp.aemeasurable_comp_iff e.measurableEmbedding).2 hg
  have hac := withDensity_absolutelyContinuous (μ.restrict (s ∩ e ⁻¹' t)) d
  have h := lintegral_mul_sq_le_weighted (hf.mono_ac hac) (hg'.mono_ac hac) (hw.mono_ac hac) hw'
  have hdensity {k : α → ℝ≥0∞} (hk : AEMeasurable k (μ.restrict (s ∩ e ⁻¹' t))) :
      ∫⁻ x, k x ∂(μ.restrict (s ∩ e ⁻¹' t)).withDensity d =
        ∫⁻ x in s ∩ e ⁻¹' t, d x * k x ∂μ := by
    simpa only [Pi.mul_apply] using lintegral_withDensity_eq_lintegral_mul₀ hd hk
  rw [hdensity (k := fun x ↦ f x * g (e x)) (hf.mul hg'),
    hdensity (k := fun x ↦ f x ^ 2 * w x) ((hf.pow_const (2 : ℕ)).mul hw),
    hdensity (k := fun x ↦ g (e x) ^ 2 / w x) ((hg'.pow_const (2 : ℕ)).div hw)] at h
  have hcomp := hp.lintegral_comp_emb e.measurableEmbedding
    (fun y ↦ d (e.symm y) * (g y ^ 2 / w (e.symm y)))
  simp only [e.symm_apply_apply] at hcomp
  rwa [← hcomp]

/-- Crossed-weight Cauchy–Schwarz bound for Lebesgue integrals: if `x ↦ B' (T x) * w x` and
`x ↦ B x * w (T x)` are a.e. measurable and `f x ^ 2 ≤ K * (B x * w x) * (B' (T x) * w (T x))`
for almost every `x` with `f x ≠ 0`, then
`(∫⁻ x, f x ∂μ) ^ 2 ≤ K * (∫⁻ x, B x * w (T x) ∂μ) * ∫⁻ x, B' (T x) * w x ∂μ`. -/
theorem sq_lintegral_le_of_crossed_weight {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : α → α} {f B B' w : α → ℝ≥0∞} {K : ℝ≥0∞}
    (hB'w : AEMeasurable (fun x ↦ B' (T x) * w x) μ)
    (hBw : AEMeasurable (fun x ↦ B x * w (T x)) μ)
    (hf : ∀ᵐ x ∂μ, f x ≠ 0 → f x ^ 2 ≤ K * (B x * w x) * (B' (T x) * w (T x))) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ K * (∫⁻ x, B x * w (T x) ∂μ) * ∫⁻ x, B' (T x) * w x ∂μ := by
  have h_cross : ∀ᵐ x ∂μ, f x ^ 2 ≤ B' (T x) * w x * (K * (B x * w (T x))) :=
    hf.mono fun x hx ↦ by
      by_cases h0 : f x = 0
      · simp [h0]
      · exact (hx h0).trans_eq (by ring)
  calc (∫⁻ x, f x ∂μ) ^ 2
    _ ≤ (∫⁻ x, B' (T x) * w x ∂μ) * ∫⁻ x, K * (B x * w (T x)) ∂μ :=
      MeasureTheory.sq_lintegral_le hB'w (hBw.const_mul K) h_cross
    _ = K * (∫⁻ x, B x * w (T x) ∂μ) * ∫⁻ x, B' (T x) * w x ∂μ := by
      rw [lintegral_const_mul'' K hBw]
      ring

/-- Division form of `TauCeti.sq_lintegral_le_of_crossed_weight`: if `B` and `B'` vanish outside
`S`, the two crossed products with `w = S.indicator (fun y ↦ (d y)⁻¹)` are a.e. measurable, and
`f x ^ 2 ≤ K * (B x / d x) * (B' (T x) / d (T x))` for almost every `x` with `f x ≠ 0`, then
`(∫⁻ x, f x ∂μ) ^ 2 ≤ K * (∫⁻ x, B x * w (T x) ∂μ) * ∫⁻ x, B' (T x) * w x ∂μ`. -/
theorem sq_lintegral_le_of_crossed_div {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {T : α → α} {f B B' d : α → ℝ≥0∞} {K : ℝ≥0∞}
    (hBS : ∀ x, x ∉ S → B x = 0) (hB'S : ∀ x, x ∉ S → B' x = 0)
    (hB'w : AEMeasurable (fun x ↦ B' (T x) * S.indicator (fun y ↦ (d y)⁻¹) x) μ)
    (hBw : AEMeasurable (fun x ↦ B x * S.indicator (fun y ↦ (d y)⁻¹) (T x)) μ)
    (hf : ∀ᵐ x ∂μ, f x ≠ 0 → f x ^ 2 ≤ K * (B x / d x) * (B' (T x) / d (T x))) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ K * (∫⁻ x, B x * S.indicator (fun y ↦ (d y)⁻¹) (T x) ∂μ) *
      ∫⁻ x, B' (T x) * S.indicator (fun y ↦ (d y)⁻¹) x ∂μ := by
  have h_eq {Φ : α → ℝ≥0∞} (hΦ : ∀ x, x ∉ S → Φ x = 0) (x : α) :
      Φ x / d x = Φ x * S.indicator (fun y ↦ (d y)⁻¹) x := by
    by_cases hx : x ∈ S
    · simp [hx, div_eq_mul_inv]
    · simp [hΦ x hx]
  refine sq_lintegral_le_of_crossed_weight hB'w hBw (hf.mono fun x hx h0 ↦ ?_)
  simpa only [← h_eq hBS x, ← h_eq hB'S (T x)] using hx h0

end TauCeti
