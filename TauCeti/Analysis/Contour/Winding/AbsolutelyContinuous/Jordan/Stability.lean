/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Proximity
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.JordanCurve

/-!
# Orientation of nearby Jordan curves

Each fixed simple closed absolutely continuous parametrization has a uniform neighborhood
in which simple closed absolutely continuous parametrizations on the same interval have the
same orientation. The tolerance depends on the original parametrization.

A point of the original bounded complementary component, separated from the trace, keeps its
nonzero index by `AbsolutelyContinuousOnInterval.windingNumber_eq_of_dist_lt_dist`.
The Jordan index theorem
`AbsolutelyContinuousOnInterval.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff`
then identifies the orientation of the perturbed curve.
-/

public section

open Set Metric TauCeti TauCeti.Contour

namespace AbsolutelyContinuousOnInterval

/-- The orientation of a simple closed absolutely continuous curve is constant in a
uniform neighborhood among simple closed absolutely continuous curves. -/
theorem exists_pos_jordanSign_eq_of_forall_dist_lt {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hab : a < b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b)) :
    ∃ ε > 0, ∀ {η : ℝ → ℂ}, AbsolutelyContinuousOnInterval η a b → η a = η b →
      InjOn η (Ico a b) → (∀ t ∈ uIcc a b, dist (η t) (γ t) < ε) →
      jordanSign η a b = jordanSign γ a b := by
  let C := γ '' uIcc a b
  have hC := hγ.isJordanCurve_image_uIcc hab hclosed hinj
  obtain ⟨z, hz⟩ := hC.nonempty_filledHull_sdiff
  have hε : 0 < infDist z C := (hC.isClosed.notMem_iff_infDist_pos hC.nonempty).mp hz.2
  have hdist (t : ℝ) (ht : t ∈ uIcc a b) : infDist z C ≤ dist (γ t) z := by
    simpa only [dist_comm] using infDist_le_dist_of_mem (x := z) (s := C) ⟨t, ht, rfl⟩
  refine ⟨infDist z C, hε, fun {η} hη hηclosed hηinj hnear ↦ ?_⟩
  have heq := hγ.windingNumber_eq_of_dist_lt_dist hη hclosed hηclosed (z := z)
    (fun t ht ↦ (hnear t ht).trans_le (hdist t ht))
  have hγindex := hγ.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hab hclosed hinj hz
  have hzη : z ∉ η '' uIcc a b := by
    rintro ⟨t, ht, rfl⟩
    exact (not_lt_of_ge (hdist t ht)) (by simpa only [dist_comm] using hnear t ht)
  have hzηfill : z ∈ filledHull (η '' uIcc a b) := by
    by_contra hm
    rw [hη.windingNumber_eq_zero_of_notMem_filledHull hηclosed hm, hγindex] at heq
    apply hγ.jordanSign_ne_zero hab hclosed hinj
    exact_mod_cast heq.symm
  rw [hη.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hab hηclosed hηinj ⟨hzηfill, hzη⟩,
    hγindex] at heq
  exact_mod_cast heq

end AbsolutelyContinuousOnInterval
