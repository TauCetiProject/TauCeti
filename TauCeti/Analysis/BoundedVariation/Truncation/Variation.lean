/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.BoundedVariation.Truncation
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Exact variation splitting under clipping

Clipping a locally integrable function splits its total variation into the variation of the
clipped function and that of the discarded part. For integer-valued functions, clipping to
a unit interval shows that removing a superlevel indicator subtracts exactly its perimeter.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {W : Opens E}

/-- Total variation splits into the variation retained by clipping and the variation of the
discarded part. The identity also holds for infinite variation and for reversed thresholds. -/
theorem totalVariationOn_sub_max_min_const_add_max_min_const {u : E → ℝ}
    (hu : LocallyIntegrableOn u W μ) (a b : ℝ) :
    totalVariationOn μ W (fun x ↦ u x - max a (min (u x) b)) +
        totalVariationOn μ W (fun x ↦ max a (min (u x) b)) = totalVariationOn μ W u := by
  by_cases hab : a ≤ b
  · have hmin : LocallyIntegrableOn (fun x ↦ min (u x) b) W μ :=
      hu.inf (locallyIntegrableOn_const b)
    have hclip : LocallyIntegrableOn (fun x ↦ max a (min (u x) b)) W μ :=
      (locallyIntegrableOn_const a).sup hmin
    have hlow : LocallyIntegrableOn (fun x ↦ min (u x) a) W μ :=
      hu.inf (locallyIntegrableOn_const a)
    have hsplit : totalVariationOn μ W (fun x ↦ min (u x) a) +
        totalVariationOn μ W (fun x ↦ max a (min (u x) b)) =
        totalVariationOn μ W (fun x ↦ min (u x) b) := by
      simpa only [min_assoc, min_eq_right hab, max_comm a] using
        totalVariationOn_min_const_add_max_const hmin a
    have htails : (fun x ↦ u x - max a (min (u x) b)) =
        fun x ↦ ((fun y ↦ min (u y) a) + (fun y ↦ max (u y) b)) x + -(a + b) := by
      funext x
      simp only [Pi.add_apply]
      rcases le_or_gt (u x) a with ha | ha
      · rw [min_eq_left (ha.trans hab), max_eq_left ha, min_eq_left ha,
          max_eq_right (ha.trans hab)]
        ring
      · rcases le_or_gt (u x) b with hb | hb
        · rw [min_eq_left hb, max_eq_right ha.le, min_eq_right ha.le, max_eq_right hb]
          ring
        · rw [min_eq_right hb.le, max_eq_right hab, min_eq_right ha.le, max_eq_left hb.le]
          ring
    refine le_antisymm ?_ ?_
    · rw [htails, totalVariationOn_add_const]
      refine (add_le_add (totalVariationOn_add_le hlow) le_rfl).trans_eq ?_
      rw [add_right_comm, hsplit, totalVariationOn_min_const_add_max_const hu]
    · have hsum : (fun x ↦ u x - max a (min (u x) b)) + (fun x ↦ max a (min (u x) b)) = u :=
        funext fun _ ↦ sub_add_cancel _ _
      calc
        totalVariationOn μ W u = totalVariationOn μ W
            ((fun x ↦ u x - max a (min (u x) b)) + (fun x ↦ max a (min (u x) b))) :=
          congrArg (totalVariationOn μ W) hsum.symm
        _ ≤ _ := totalVariationOn_add_le (hu.sub hclip)
  · have hconst (x : E) : max a (min (u x) b) = a :=
      max_eq_left ((min_le_right _ _).trans (le_of_not_ge hab))
    simp only [hconst, sub_eq_add_neg, totalVariationOn_add_const, totalVariationOn_const, add_zero]

/-- Removing the indicator of an integer superlevel set splits off exactly that set's
perimeter from the total variation. -/
theorem totalVariationOn_sub_indicator_add_perimeter_setOf_lt_int {m : E → ℤ}
    (hm : LocallyIntegrableOn (fun x ↦ (m x : ℝ)) W μ) (j : ℤ) :
    totalVariationOn μ W (fun x ↦ (m x : ℝ) - {y | j < m y}.indicator (1 : E → ℝ) x) +
        perimeter μ W {y | j < m y} = totalVariationOn μ W (fun x ↦ (m x : ℝ)) := by
  let L : Set E := {x | j < m x}
  have hclip (x : E) : max (j : ℝ) (min (m x : ℝ) ((j : ℝ) + 1)) =
      L.indicator (1 : E → ℝ) x + j := by
    by_cases hx : x ∈ L
    · have h : (j : ℝ) + 1 ≤ (m x : ℝ) := by
        exact_mod_cast (Int.add_one_le_iff.2 (show j < m x from hx))
      rw [min_eq_right h, max_eq_right (le_add_of_nonneg_right zero_le_one), indicator_of_mem hx,
        Pi.one_apply, add_comm]
    · have h : (m x : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast (le_of_not_gt (show ¬j < m x from hx))
      rw [min_eq_left (h.trans (le_add_of_nonneg_right zero_le_one)), max_eq_left h,
        indicator_of_notMem hx, zero_add]
  have hrem : (fun x ↦ (m x : ℝ) - (L.indicator (1 : E → ℝ) x + j)) =
      fun x ↦ ((m x : ℝ) - L.indicator (1 : E → ℝ) x) + -(j : ℝ) := by
    funext x
    ring
  simpa only [hclip, hrem, totalVariationOn_add_const, perimeter_def] using
    totalVariationOn_sub_max_min_const_add_max_min_const hm (j : ℝ) ((j : ℝ) + 1)

end TauCeti
