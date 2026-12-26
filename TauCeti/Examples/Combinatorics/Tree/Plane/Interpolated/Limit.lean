/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Interpolated.Limit
public import TauCeti.Probability.GaltonWatson.ConditionedTree

/-!
# Height and contour functions of conditioned Bienaymé–Galton–Watson trees

For Bienaymé–Galton–Watson trees conditioned to have `n` vertices, tightness of the contour
functions divided by `√n` on `[0, a]`, for one `a ≥ 1/2`, gives the uniform comparison with the
height functions on the whole of `[0, 1]`. The condition that the number of vertices times the
scaling factor tends to infinity is needed: a tree that does not grow keeps the same distance
between its two functions.
-/

public section

open Filter MeasureTheory Set TauCeti.PlaneTree unitInterval

namespace TauCeti.Examples.InterpolatedLimit

/-- The comparison for conditioned Bienaymé–Galton–Watson trees, for every offspring law. -/
example (ν : Measure ℕ) {a : I} (ha : (1 / 2 : ℝ) ≤ a)
    (h : IsTightMeasureSet (range fun n : ℕ ↦
      (ν.sizeConditionedLaw n).map fun t ↦ stopAt a ((√n)⁻¹ • t.contourFunction))) :
    TendstoInProbability (fun n : ℕ ↦ ν.sizeConditionedLaw n)
      (fun n t ↦ dist ((√n)⁻¹ • t.heightFunction) ((√n)⁻¹ • t.contourFunction)) atTop 0 := by
  refine tendstoInProbability_dist_smul_heightFunction_smul_contourFunction (n := id)
    (.of_forall fun n ↦ measurable_from_top.aemeasurable)
    (isTightMeasureSet_range_map_smul_contourFunction_of_stopAt (by simp) ha h)
    (.of_forall fun n ↦ (ν.ae_size_eq_sizeConditionedLaw n).mono fun t ht ↦ ht.ge) ?_
  simpa [← div_eq_mul_inv, Real.div_sqrt, Function.comp_def] using
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- For the constant sequence of the line with three vertices and scaling factors `1`, the distance
between the height function and the contour function does not tend to `0`: at the time `2 / 3`, the
height function is at the last vertex, at height `2`, and the contour function is already below. -/
example : ¬ TendstoInProbability (fun _ : ℕ ↦ Measure.dirac ())
    (fun _ _ ↦ dist ((1 : ℝ) • (node () [node () [leaf ()]]).heightFunction)
      ((1 : ℝ) • (node () [node () [leaf ()]]).contourFunction)) atTop 0 := by
  have hne : (node () [node () [leaf ()]]).heightFunction ≠
      (node () [node () [leaf ()]]).contourFunction := by
    intro h
    have h := DFunLike.congr_fun h ⟨2 / 3, by norm_num, by norm_num⟩
    rw [heightFunction_apply_of_mul_eq (k := 2) _ (by norm_num), contourFunction_eq_interpolate,
      interpolate_apply_of_mem_Icc (k := 2) _ (by constructor <;> norm_num)] at h
    norm_num at h
  intro h
  have hd := dist_pos.2 hne
  have := tendstoInProbability_iff_dist.1 h _ hd
  simp [abs_of_pos hd] at this

/-- The laws of the contour functions of this constant sequence are tight, so only the condition on
the scaling factors fails. -/
example : IsTightMeasureSet (range fun _ : ℕ ↦ (Measure.dirac ()).map fun _ ↦
    (1 : ℝ) • (node () [node () [leaf ()]]).contourFunction) := by
  rw [range_const]
  exact isTightMeasureSet_singleton

end TauCeti.Examples.InterpolatedLimit
