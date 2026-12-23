/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Descriptive.RestrictedVariation
import TauCeti.Analysis.Normed.Group.Pointwise
import Mathlib.Data.Nat.Pairing

/-!
# Sums and differences in the restricted variation classes

Restricted variation is subadditive, and the classes VB*, VBG*, AC* and ACG* of
Bruckner, *Differentiation of Real Functions*, Chapter V, pp. 82–83, are stable under
addition and subtraction. In particular `TauCeti.IsACGStarOn.sub` reduces uniqueness
questions for two primitives to the case of zero derivative.

The oscillation estimate uses the whole interval between each pair of endpoints.
For the generalized classes we intersect the pieces of the two countable covers.
-/

public section

namespace TauCeti

open Set
open scoped ENNReal

variable {F G : ℝ → ℝ} {E : Set ℝ}

private lemma sum_ediam_add_le (p : ℕ × (ℕ → ℝ × ℝ)) :
    ∑ i ∈ Finset.range p.1, Metric.ediam ((F + G) '' Icc (p.2 i).1 (p.2 i).2) ≤
      (∑ i ∈ Finset.range p.1, Metric.ediam (F '' Icc (p.2 i).1 (p.2 i).2)) +
      ∑ i ∈ Finset.range p.1, Metric.ediam (G '' Icc (p.2 i).1 (p.2 i).2) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ ediam_image_add_le F G _

/-- Restricted variation is subadditive, including for infinite variation. -/
theorem eVariationStarOn_add_le :
    eVariationStarOn (F + G) E ≤ eVariationStarOn F E + eVariationStarOn G E :=
  eVariationStarOn_le_iff.2 fun p hp ↦ (sum_ediam_add_le p).trans
    (add_le_add (sum_ediam_le_eVariationStarOn hp) (sum_ediam_le_eVariationStarOn hp))

/-- The sum of two AC* functions on a set is AC* there. -/
theorem AbsContStarOn.add (hF : AbsContStarOn F E) (hG : AbsContStarOn G E) :
    AbsContStarOn (F + G) E := by
  intro ε hε
  have hh := half_pos hε
  obtain ⟨δ, hδ, h₁⟩ := hF _ hh
  obtain ⟨η, hη, h₂⟩ := hG _ hh
  refine ⟨min δ η, lt_min hδ hη, fun p hp hl ↦ ?_⟩
  obtain ⟨hl₁, hl₂⟩ := lt_min_iff.mp hl
  refine (sum_ediam_add_le p).trans_lt ((ENNReal.add_lt_add (h₁ p hp hl₁)
    (h₂ p hp hl₂)).trans_eq ?_)
  rw [← ENNReal.ofReal_add hh.le hh.le, add_halves]

/-- The sum of two VBG* functions on a set is VBG* there. -/
theorem IsVBGStarOn.add (hF : IsVBGStarOn F E) (hG : IsVBGStarOn G E) :
    IsVBGStarOn (F + G) E := by
  obtain ⟨S, hS, h₁⟩ := hF
  obtain ⟨T, hT, h₂⟩ := hG
  refine ⟨fun n ↦ S n.unpair.1 ∩ T n.unpair.2, ?_, fun n ↦ ?_⟩
  · rw [iUnion_unpair (fun i j ↦ S i ∩ T j), ← iUnion_inter_iUnion, hS, hT, inter_self]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h₁ n.unpair.1, h₂ n.unpair.2⟩)
    (eVariationStarOn_add_le.trans
      (add_le_add (eVariationStarOn_mono inter_subset_left)
        (eVariationStarOn_mono inter_subset_right)))

/-- The sum of two ACG* functions on a set is ACG* there. -/
theorem IsACGStarOn.add (hF : IsACGStarOn F E) (hG : IsACGStarOn G E) :
    IsACGStarOn (F + G) E := by
  obtain ⟨hc, S, hS, h₁⟩ := hF
  obtain ⟨hd, T, hT, h₂⟩ := hG
  refine ⟨hc.add hd, fun n ↦ S n.unpair.1 ∩ T n.unpair.2, ?_, fun n ↦ ?_⟩
  · rw [iUnion_unpair (fun i j ↦ S i ∩ T j), ← iUnion_inter_iUnion, hS, hT, inter_self]
  exact ((h₁ _).mono inter_subset_left).add ((h₂ _).mono inter_subset_right)

/-- Negation preserves restricted variation. -/
@[simp] theorem eVariationStarOn_neg : eVariationStarOn (-F) E = eVariationStarOn F E := by
  simp only [eVariationStarOn, ediam_image_neg]

/-- Negation preserves AC*. -/
theorem AbsContStarOn.neg (hF : AbsContStarOn F E) : AbsContStarOn (-F) E := by
  simpa only [AbsContStarOn, ediam_image_neg] using hF

/-- A function is AC* on a set exactly when its negation is. -/
@[simp] theorem absContStarOn_neg_iff : AbsContStarOn (-F) E ↔ AbsContStarOn F E :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, AbsContStarOn.neg⟩

/-- Negation preserves VBG*. -/
theorem IsVBGStarOn.neg (hF : IsVBGStarOn F E) : IsVBGStarOn (-F) E := by
  simpa only [IsVBGStarOn, eVariationStarOn_neg] using hF

/-- A function is VBG* on a set exactly when its negation is. -/
@[simp] theorem isVBGStarOn_neg_iff : IsVBGStarOn (-F) E ↔ IsVBGStarOn F E :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsVBGStarOn.neg⟩

/-- Negation preserves ACG*. -/
theorem IsACGStarOn.neg (hF : IsACGStarOn F E) : IsACGStarOn (-F) E := by
  obtain ⟨hc, S, hS, h⟩ := hF
  exact ⟨hc.neg, S, hS, fun n ↦ (h n).neg⟩

/-- A function is ACG* on a set exactly when its negation is. -/
@[simp] theorem isACGStarOn_neg_iff : IsACGStarOn (-F) E ↔ IsACGStarOn F E :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsACGStarOn.neg⟩

/-- The restricted variation of a difference is bounded by the sum of the variations. -/
theorem eVariationStarOn_sub_le :
    eVariationStarOn (F - G) E ≤ eVariationStarOn F E + eVariationStarOn G E := by
  simpa only [sub_eq_add_neg, eVariationStarOn_neg] using
    (eVariationStarOn_add_le (F := F) (G := -G) (E := E))

/-- The difference of two AC* functions on a set is AC* there. -/
theorem AbsContStarOn.sub (hF : AbsContStarOn F E) (hG : AbsContStarOn G E) :
    AbsContStarOn (F - G) E := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

/-- The difference of two VBG* functions on a set is VBG* there. -/
theorem IsVBGStarOn.sub (hF : IsVBGStarOn F E) (hG : IsVBGStarOn G E) :
    IsVBGStarOn (F - G) E := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

/-- The difference of two ACG* functions on a set is ACG* there. -/
theorem IsACGStarOn.sub (hF : IsACGStarOn F E) (hG : IsACGStarOn G E) :
    IsACGStarOn (F - G) E := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

end TauCeti
