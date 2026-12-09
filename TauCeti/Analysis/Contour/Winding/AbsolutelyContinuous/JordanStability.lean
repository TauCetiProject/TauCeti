/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Proximity
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.JordanCurve

/-!
# Orientation of nearby Jordan curves

Uniformly close parametrizations of Jordan curves have the same orientation. A point
of the original bounded complementary component, separated from the trace, keeps
its nonzero index under the perturbation.
-/

public section

open Set Metric

namespace TauCeti.Contour

/-- The orientation of a simple closed absolutely continuous curve is constant in a
uniform neighborhood among simple closed absolutely continuous curves. -/
theorem exists_pos_jordanSign_eq_of_forall_dist_lt {γ : ℝ → ℂ} {a b : ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b)) :
    ∃ ε > 0, ∀ {η : ℝ → ℂ}, AbsolutelyContinuousOnInterval η a b → η a = η b →
      InjOn η (Ico a b) → (∀ t ∈ uIcc a b, dist (η t) (γ t) < ε) →
      jordanSign η a b = jordanSign γ a b := by
  let C := γ '' uIcc a b
  have hc : IsClosed C := (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed
  obtain ⟨z, hz⟩ := (hγ.isJordanCurve_image_uIcc hab hclosed hinj).nonempty_filledHull_sdiff
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl z hz.2
  have hdist (t : ℝ) (ht : t ∈ uIcc a b) : ε ≤ dist (γ t) z := by
    exact le_of_not_gt fun h ↦ hball (mem_ball.mpr h) ⟨t, ht, rfl⟩
  refine ⟨ε, hε, fun {η} hη hηclosed hηinj hnear ↦ ?_⟩
  have heq := hγ.windingNumber_eq_of_dist_lt_dist hη hclosed hηclosed (z := z)
    (fun t ht ↦ (hnear t ht).trans_le (hdist t ht))
  have hγindex := hγ.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hab hclosed hinj hz
  have hzη : z ∉ η '' uIcc a b := by
    rintro ⟨t, ht, rfl⟩
    exact (not_lt_of_ge (hdist t ht)) (by simpa only [dist_comm] using hnear t ht)
  have hzηfill : z ∈ filledHull (η '' uIcc a b) := by
    by_contra hm
    rw [hη.windingNumber_eq_zero_of_notMem_filledHull hηclosed hm, hγindex] at heq
    rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with h | h <;> norm_num [h] at heq
  rw [hη.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hab hηclosed hηinj ⟨hzηfill, hzη⟩,
    hγindex] at heq
  exact_mod_cast heq

end TauCeti.Contour
