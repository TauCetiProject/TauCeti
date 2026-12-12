/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Harris.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.OuterMeasure.AE
import TauCeti.Probability.Moments.Covariance
import Mathlib.Probability.IdentDistrib

/-!
# Strict variance reduction for antithetic pairs

On a totally preordered probability space, monotonicity fixes the sign of increments
evaluated on the same pair of independent draws. For a monotone square-integrable
observable and a measure-preserving antitone transformation, strict variance reduction
is equivalent both to strict opposite signs with positive probability and to failure
of almost everywhere constancy.
-/

public section

open MeasureTheory ProbabilityTheory Filter

namespace Monotone

private theorem antivary_of_total {α : Type*} [Preorder α] [@Std.Total α (· ≤ ·)]
    {f g : α → ℝ} (hf : Monotone f) (hg : Antitone g) : Antivary f g := by
  intro i j h
  exact hf ((total_of (· ≤ ·) j i).resolve_right (fun hij ↦ h.not_ge (hg hij)))

/-- For a monotone square-integrable observable on a total preorder, the antithetic pair
improves strictly on the independent-pair variance exactly when the two increments
have opposite signs with positive probability. -/
theorem variance_add_comp_antitone_div_two_lt_iff {α : Type*} [Preorder α]
    [@Std.Total α (· ≤ ·)]
    [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} {T : α → α}
    (hfm : Monotone f) (hf : MemLp f 2 μ) (hTm : Antitone T) (hT : MeasurePreserving T μ μ) :
    variance (fun x ↦ (f x + f (T x)) / 2) μ < variance f μ / 2 ↔
      0 < (μ.prod μ) {z : α × α | (f z.1 - f z.2) * (f (T z.1) - f (T z.2)) < 0} := by
  let g := f ∘ T
  let D := fun z : α × α ↦ (f z.1 - f z.2) * (g z.2 - g z.1)
  have hg : MemLp g 2 μ := hf.comp_measurePreserving hT
  have hgm : Antitone g := hfm.comp_antitone hTm
  have hD (z : α × α) : 0 ≤ D z := by
    have hn := (antivary_of_total hfm hgm).sub_mul_sub_nonpos z.2 z.1
    rw [← neg_sub (g z.2), mul_neg, neg_nonpos] at hn
    exact hn
  obtain ⟨hI, he⟩ := integrable_two_copy_sub_mul_sub hf hg
  have hs : Function.support D =
      {z : α × α | (f z.1 - f z.2) * (f (T z.1) - f (T z.2)) < 0} := by
    ext z
    change D z ≠ 0 ↔ (f z.1 - f z.2) * (g z.1 - g z.2) < 0
    rw [show (f z.1 - f z.2) * (g z.1 - g z.2) = -D z by dsimp [D]; ring,
      neg_lt_zero, lt_iff_le_and_ne]
    simp [hD z, ne_comm]
  have hc := integral_pos_iff_support_of_nonneg hD hI
  rw [hs] at hc
  change (∫ z, D z ∂μ.prod μ) = _ at he
  rw [he] at hc
  rw [variance_add_comp_div_two hT hf]
  exact (by constructor <;> intro h <;> linarith : _ ↔ 0 < -2 * covariance f (f ∘ T) μ).trans hc

/-- For a monotone square-integrable observable and a measure-preserving antitone
transformation on a total preorder, an antithetic pair
improves strictly on the independent-pair variance exactly when the observable is not
almost everywhere constant. -/
theorem variance_add_comp_antitone_div_two_lt_iff_not_ae_const {α : Type*} [Preorder α]
    [@Std.Total α (· ≤ ·)]
    [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} {T : α → α}
    (hfm : Monotone f) (hf : MemLp f 2 μ) (hTm : Antitone T) (hT : MeasurePreserving T μ μ) :
    variance (fun x ↦ (f x + f (T x)) / 2) μ < variance f μ / 2 ↔
      ¬ ∃ c : ℝ, ∀ᵐ x ∂μ, f x = c := by
  constructor
  · intro h ⟨c, hc⟩
    have hv := variance_congr (Y := fun _ ↦ c) hc
    have hzero : variance (fun _ : α ↦ c) μ = 0 := by
      simp [variance_eq_integral]
    rw [hv, hzero, zero_div] at h
    exact (variance_nonneg _ _).not_gt h
  · intro h
    rw [variance_add_comp_antitone_div_two_lt_iff hfm hf hTm hT]
    by_contra! hnull
    have hae : ∀ᵐ z ∂μ.prod μ, ¬ (f z.1 - f z.2) * (f (T z.1) - f (T z.2)) < 0 := by
      rw [ae_iff]
      simpa only [not_not] using (nonpos_iff_eq_zero.mp hnull)
    have hxy : ∀ᵐ z ∂μ.prod μ, (f z.1 - f z.2) * (f (T z.1) - f (T z.2)) = 0 := by
      filter_upwards [hae] with z hz
      have hn : ¬ (f z.1 - f z.2) * (f (T z.1) - f (T z.2)) < 0 := by simpa using hz
      apply le_antisymm _ (le_of_not_gt hn)
      exact (antivary_of_total hfm (hfm.comp_antitone hTm)).sub_mul_sub_nonpos z.2 z.1
    have hor : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, f x = f y ∨ f (T x) = f (T y) := by
      simpa only [mul_eq_zero, sub_eq_zero] using Measure.ae_ae_of_ae_prod hxy
    rcases ae_const_or_ae_const (g := f ∘ T) hor with he | ⟨c, hc⟩
    · exact h he
    · have h0 : IdentDistrib T id μ μ :=
        ⟨hT.measurable.aemeasurable, measurable_id.aemeasurable, by rw [hT.map_eq, Measure.map_id]⟩
      have h1 := h0.comp_of_aemeasurable (u := f) (by rw [hT.map_eq]; exact hf.aemeasurable)
      exact h ⟨c, h1.ae_snd (measurableSet_singleton c) hc⟩

end Monotone
