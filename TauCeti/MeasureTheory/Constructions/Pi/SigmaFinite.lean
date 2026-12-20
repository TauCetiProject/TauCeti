/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi

-- Access the outer-measure construction of `Measure.pi`, for product measures of non-σ-finite
-- factors.
import all Mathlib.MeasureTheory.Constructions.Pi

/-!
# Finite powers of a measure and σ-finiteness

Mathlib computes the product measure `Measure.pi` on boxes when the factors are σ-finite. For the
powers of one measure this hypothesis is automatic as soon as the total mass of the power is
finite: a measure with a finite power of positive exponent is σ-finite
(`MeasureTheory.Measure.sigmaFinite_of_pi_univ_ne_top`). Hence a measure with a power of positive
exponent that is a probability measure is itself one
(`MeasureTheory.Measure.isProbabilityMeasure_of_pi`).
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {ι α : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace α] {μ : Measure α}

/-- If a power `Measure.pi fun _ : ι ↦ μ` with at least one factor has finite total mass, then `μ`
is σ-finite. -/
theorem sigmaFinite_of_pi_univ_ne_top (h : Measure.pi (fun _ : ι ↦ μ) univ ≠ ∞) :
    SigmaFinite μ := by
  rw [Measure.pi, toMeasure_apply _ _ .univ, OuterMeasure.pi, OuterMeasure.boundedBy_apply] at h
  obtain ⟨t, ht, hsum⟩ : ∃ t : ℕ → Set (ι → α), ∃ _ : univ ⊆ iUnion t, _ < ∞ := by
    simpa only [iInf_lt_iff] using h.lt_top
  -- The projections of finite mass of the covering sets cover `α`: a point `y` lies in every
  -- projection of a covering set containing the constant family `y`, and the product of the masses
  -- of these projections is finite, so they are not all infinite.
  refine sigmaFinite_of_countable (S := range (fun p : ℕ × ι ↦ Function.eval p.2 '' t p.1) ∩
    {s | μ s < ∞}) ((countable_range _).mono inter_subset_left) (fun s hs ↦ hs.2) ?_
  refine eq_univ_of_forall fun y ↦ ?_
  obtain ⟨n, hn⟩ := mem_iUnion.1 (ht (mem_univ fun _ : ι ↦ y))
  have hprod : ∏ i, μ (Function.eval i '' t n) ≠ ∞ := by
    have hn' := ne_top_of_tsum_ne_top hsum.ne n
    rw [iSup_pos ⟨_, hn⟩] at hn'
    exact hn'
  obtain ⟨i, hi⟩ : ∃ i, μ (Function.eval i '' t n) < ∞ := by
    by_contra! hall
    exact hprod (by simp [top_le_iff.1 (hall _)])
  exact mem_sUnion.2 ⟨_, ⟨⟨(n, i), rfl⟩, hi⟩, mem_image_of_mem _ hn⟩

/-- If a power `Measure.pi fun _ : ι ↦ μ` with at least one factor is a probability measure, then
so is `μ`. -/
theorem isProbabilityMeasure_of_pi (h : IsProbabilityMeasure (Measure.pi fun _ : ι ↦ μ)) :
    IsProbabilityMeasure μ := by
  have := sigmaFinite_of_pi_univ_ne_top (measure_ne_top (Measure.pi fun _ : ι ↦ μ) univ)
  have hpow := h.measure_univ
  rw [pi_univ, Finset.prod_const, Finset.card_univ] at hpow
  exact ⟨(ENNReal.pow_right_strictMono Fintype.card_ne_zero).injective
    (hpow.trans (one_pow _).symm)⟩

end MeasureTheory.Measure
