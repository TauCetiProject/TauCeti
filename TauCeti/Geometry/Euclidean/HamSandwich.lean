/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.HalfSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Topology.BorsukUlam

/-!
# The ham sandwich theorem

`TauCeti.ham_sandwich` gives one affine hyperplane bisecting a finite family of finite measures
on a nontrivial real inner product space, provided they vanish on hyperplanes and the size of
the family does not exceed the dimension of the space.

The unit sphere in `E × ℝ` parametrizes oriented cuts. Antipodal points exchange the two open
sides, so `TauCeti.borsuk_ulam` applied to their masses gives simultaneous bisection. At a pole
the normal vanishes, and the two sides are the empty set and the whole space. Equality there
forces all measures to vanish, in which case every hyperplane works.

On the line a hyperplane is a point, and the theorem gives a point with equal mass on its two sides,
`MeasureTheory.Measure.exists_measure_Iio_eq_measure_Ioi`.

## References

* E. Roldán-Pensado and P. Soberón, *A survey of mass partitions*, arXiv:2010.00478v3,
  Theorem 1.2.2 and its proof, pp. 4–5.
-/

public section

open MeasureTheory Module

namespace TauCeti

/-- **The ham sandwich theorem.** In a nontrivial real inner product space, a finite
family of finite measures vanishing on affine hyperplanes admits a common bisecting hyperplane
if the space is infinite-dimensional or its dimension is at least the size of the family.
The two open sides have equal mass for every measure. -/
theorem ham_sandwich {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [Nontrivial E] [Fintype ι]
    (μ : ι → Measure E) [∀ i, IsFiniteMeasure (μ i)]
    (hμ : ∀ i (a : E), a ≠ 0 → ∀ b : ℝ, μ i {x | inner ℝ a x = b} = 0)
    (hcard : FiniteDimensional ℝ E → Fintype.card ι ≤ finrank ℝ E) :
    ∃ a : E, a ≠ 0 ∧ ∃ b : ℝ, ∀ i, μ i {x | inner ℝ a x < b} = μ i {x | b < inner ℝ a x} := by
  have hdim : FiniteDimensional ℝ (E × ℝ) → finrank ℝ (ι → ℝ) < finrank ℝ (E × ℝ) := by
    intro h
    have hE := FiniteDimensional.of_surjective (LinearMap.fst ℝ E ℝ) Prod.fst_surjective
    simpa [finrank_prod, finrank_pi] using Nat.lt_succ_of_le (hcard hE)
  have offset_ne_zero (p : Metric.sphere (0 : E × ℝ) 1) (ha : p.val.1 = 0) : p.val.2 ≠ 0 :=
    fun hb ↦ ne_zero_of_mem_sphere one_ne_zero p (Prod.ext ha hb)
  let f (p : Metric.sphere (0 : E × ℝ) 1) (i : ι) :=
    (μ i).real {x | p.val.2 < inner ℝ p.val.1 x}
  have hf : Continuous f := by
    refine continuous_pi fun i ↦ continuous_iff_continuousAt.2 fun p ↦ ?_
    have hnull : μ i {x | inner ℝ p.val.1 x = p.val.2} = 0 := by
      by_cases ha : p.val.1 = 0
      · simp [ha, (offset_ne_zero p ha).symm]
      exact hμ i _ ha _
    have hc := (μ i).continuousAt_measure_setOf_lt_inner (p := p.val) hnull
    simp only [f, measureReal_def]
    refine ContinuousAt.comp' (ENNReal.continuousAt_toReal ?_) ?_
    · exact measure_ne_top _ _
    exact hc.comp continuous_subtypeVal.continuousAt
  obtain ⟨p, hp⟩ := borsuk_ulam hdim zero_le_one hf
  have heq (i : ι) :
      μ i {x | inner ℝ p.val.1 x < p.val.2} = μ i {x | p.val.2 < inner ℝ p.val.1 x} := by
    rw [← measureReal_eq_measureReal_iff]
    simpa [f, coe_neg_sphere, inner_neg_left] using congrFun hp i
  by_cases ha : p.val.1 = 0
  · -- A pole can balance the two sides only for the zero measures.
    obtain ⟨a, ha'⟩ := exists_ne (0 : E)
    refine ⟨a, ha', 0, fun i ↦ ?_⟩
    have hz : μ i = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      rcases lt_or_gt_of_ne (offset_ne_zero p ha) with h | h
      · simpa [ha, h, h.not_gt] using (heq i).symm
      · simpa [ha, h, h.not_gt] using heq i
    simp [hz]
  exact ⟨p.val.1, ha, p.val.2, heq⟩

end TauCeti

/-- In dimension one the ham sandwich theorem gives a median: a finite measure on the line that
vanishes on points has equal mass on the two sides of some point. For measures with atoms see
`TauCeti.exists_measure_univ_le_two_mul_measure_setOf_le_and_ge`. -/
theorem MeasureTheory.Measure.exists_measure_Iio_eq_measure_Ioi (μ : Measure ℝ)
    [IsFiniteMeasure μ] [NullSingletonClass μ] : ∃ m, μ (Set.Iio m) = μ (Set.Ioi m) := by
  obtain ⟨a, ha, b, h⟩ := TauCeti.ham_sandwich (fun _ : Unit ↦ μ)
    (fun _ a ha b ↦ Set.Subsingleton.measure_zero (fun x hx y hy ↦ by
      simpa [ha] using (show inner ℝ a x = inner ℝ a y from hx.trans hy.symm)) μ) (by simp)
  exact ⟨b / a, (μ.measure_setOf_inner_lt_eq_iff_Iio_eq_Ioi ha b).1 (h ())⟩
