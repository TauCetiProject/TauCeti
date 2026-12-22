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

end TauCeti
