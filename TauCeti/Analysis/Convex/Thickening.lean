/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Thickenings of convex sets containing a ball

If a convex set `C` in a real normed space contains the open ball of radius `w > 0` about the
origin, then its open `h`-thickening is contained in the dilate `(1 + h / w) • C`
(`Convex.thickening_subset_smul`): a point within `h` of `c ∈ C` is `c` plus `h / w` times a point
of the ball. For `h ≥ 0` the closed `h`-thickening lies in `(1 + h' / w) • C` for every `h' > h`
(`Convex.cthickening_subset_smul`).

Comparing measures along these inclusions bounds the growth of a finite measure `μ` under
thickening by its growth under dilation: if `h ↦ μ (cthickening h C)` has right derivative `D` at
`0` and `t ↦ μ (t • C)` has right derivative `D'` at `1`, then `w * D ≤ D'`
(`Convex.mul_le_of_hasDerivWithinAt_measureReal_cthickening`). For the standard Gaussian measure,
`D` is the outer Gaussian Minkowski content of `C`; with `w` the inradius of a symmetric convex
set, this comparison of its boundary measure with the derivative of its dilations is the step
from perimeter bounds to dilation inequalities for Gaussian measures of symmetric convex sets.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, proof of Theorem 1.
-/

public section

open Filter Metric MeasureTheory Set Topology
open scoped Pointwise

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {w : ℝ}

namespace Convex

/-- A convex set containing the ball of radius `w > 0` about the origin contains its open
`h`-thickening after dilation by `1 + h / w`. -/
theorem thickening_subset_smul (hC : Convex ℝ C) (hw : 0 < w) (hball : ball (0 : E) w ⊆ C)
    (h : ℝ) : Metric.thickening h C ⊆ (1 + h / w) • C := by
  intro x hx
  obtain ⟨c, hc, hxc⟩ := mem_thickening_iff.1 hx
  have hh : 0 < h := dist_nonneg.trans_lt hxc
  have hy : (w / h) • (x - c) ∈ C := hball <| by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
    calc w / h * dist x c < w / h * h := by gcongr
      _ = w := div_mul_cancel₀ w hh.ne'
  rw [hC.add_smul zero_le_one (by positivity), one_smul]
  refine Set.mem_add.2 ⟨c, hc, (h / w) • (w / h) • (x - c), Set.smul_mem_smul_set hy, ?_⟩
  have hhw : h / w * (w / h) = 1 := by field_simp
  rw [smul_smul, hhw, one_smul, add_sub_cancel]

/-- A convex set containing the ball of radius `w > 0` about the origin contains its closed
`h`-thickening, `h ≥ 0`, after dilation by `1 + h' / w`, for every `h' > h`. -/
theorem cthickening_subset_smul (hC : Convex ℝ C) (hw : 0 < w) (hball : ball (0 : E) w ⊆ C)
    {h h' : ℝ} (hh : 0 ≤ h) (hh' : h < h') : Metric.cthickening h C ⊆ (1 + h' / w) • C :=
  (cthickening_subset_thickening' (hh.trans_lt hh') hh' C).trans
    (hC.thickening_subset_smul hw hball h')

/-- **Thickening against dilation.** Let `C` be a convex set containing the ball of radius
`w > 0` about the origin and `μ` a finite measure. If `h ↦ μ (cthickening h C)` has right
derivative `D` at `0` and `t ↦ μ (t • C)` has right derivative `D'` at `1`, then `w * D ≤ D'`. -/
theorem mul_le_of_hasDerivWithinAt_measureReal_cthickening [MeasurableSpace E] (hC : Convex ℝ C)
    (hw : 0 < w) (hball : ball (0 : E) w ⊆ C) (μ : Measure E) [IsFiniteMeasure μ] {D D' : ℝ}
    (hD : HasDerivWithinAt (fun h ↦ μ.real (Metric.cthickening h C)) D (Ici 0) 0)
    (hD' : HasDerivWithinAt (fun t : ℝ ↦ μ.real (t • C)) D' (Ici 1) 1) :
    w * D ≤ D' := by
  -- For each `ε > 0`, compare slopes along `cthickening h C ⊆ (1 + (1 + ε) * h / w) • C`.
  have key : ∀ ε > 0, w * D ≤ (1 + ε) * D' := by
    intro ε hε
    set k : ℝ → ℝ := fun h ↦ (1 + ε) * h / w with hk
    have hD_t : Tendsto (slope (fun h ↦ μ.real (Metric.cthickening h C)) 0) (𝓝[>] 0) (𝓝 D) := by
      simpa [Ici_sdiff_left] using hasDerivWithinAt_iff_tendsto_slope.1 hD
    have hk_t : Tendsto (fun h ↦ 1 + k h) (𝓝[>] 0) (𝓝[Ici 1 \ {1}] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Continuous fun h ↦ 1 + k h := by fun_prop
        simpa [hk] using this.continuousWithinAt.tendsto (x := 0) (s := Ioi 0)
      · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        have : 0 < k h := by positivity
        exact ⟨by simp only [mem_Ici]; linarith, by simp only [mem_singleton_iff]; linarith⟩
    have hD'_t : Tendsto (fun h ↦ (1 + ε) / w * slope (fun t : ℝ ↦ μ.real (t • C)) 1 (1 + k h))
        (𝓝[>] 0) (𝓝 ((1 + ε) / w * D')) :=
      ((hasDerivWithinAt_iff_tendsto_slope.1 hD').comp hk_t).const_mul _
    have hle : D ≤ (1 + ε) / w * D' := by
      refine le_of_tendsto_of_tendsto hD_t hD'_t ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have h0 : μ.real C ≤ μ.real (Metric.cthickening 0 C) := by
        rw [cthickening_zero]
        exact measureReal_mono subset_closure
      have h1 : μ.real (Metric.cthickening h C) ≤ μ.real ((1 + k h) • C) :=
        measureReal_mono (hC.cthickening_subset_smul hw hball hh.le (h' := (1 + ε) * h)
          (by nlinarith [mul_pos hε hh]))
      rw [slope_def_field, slope_def_field, one_smul, add_sub_cancel_left, sub_zero]
      calc (μ.real (Metric.cthickening h C) - μ.real (Metric.cthickening 0 C)) / h
          ≤ (μ.real ((1 + k h) • C) - μ.real C) / h := by gcongr
        _ = (1 + ε) / w * ((μ.real ((1 + k h) • C) - μ.real C) / k h) := by
          simp only [hk]
          field_simp
    calc w * D ≤ w * ((1 + ε) / w * D') := by gcongr
      _ = (1 + ε) * D' := by field_simp
  -- Let `ε → 0`.
  have hlim : Tendsto (fun ε : ℝ ↦ (1 + ε) * D') (𝓝[>] 0) (𝓝 D') := by
    have : Continuous fun ε : ℝ ↦ (1 + ε) * D' := by fun_prop
    simpa using this.continuousWithinAt.tendsto (x := 0) (s := Ioi 0)
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

end Convex
