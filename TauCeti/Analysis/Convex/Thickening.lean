/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Thickenings of convex sets containing a ball

If a convex set `C` in a real normed space contains the open ball of radius `w > 0` about the
origin, then its open `h`-thickening is contained in the dilate `(1 + h / w) • C`
(`Convex.thickening_subset_smul`): a point within `h` of `c ∈ C` is `c` plus `h / w` times a point
of the ball. The closed `h`-thickening lies in `(1 + h' / w) • C` for every `h' > max h 0`
(`Convex.cthickening_subset_smul`).

Comparing measures along these inclusions bounds the growth of a measure `μ`, finite on nearby
dilates, under thickening by its growth under dilation: if `h ↦ μ (cthickening h C)` has right
derivative `D` at `0` and `t ↦ μ (t • C)` has right derivative `D'` at `1`, then `w * D ≤ D'`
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
open scoped ENNReal Pointwise

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {w : ℝ}

namespace Convex

/-- **Thickening against dilation.** Let `C` be a convex set containing the ball of radius
`w > 0` about the origin and `μ` a measure finite on nearby dilates `t • C` for `t > 1`. If
`h ↦ μ (cthickening h C)` has right derivative `D` at `0` and `t ↦ μ (t • C)` has right derivative
`D'` at `1`, then `w * D ≤ D'`. -/
theorem mul_le_of_hasDerivWithinAt_measureReal_cthickening [MeasurableSpace E] (hC : Convex ℝ C)
    (hw : 0 < w) (hball : ball (0 : E) w ⊆ C) (μ : Measure E)
    (hfin : ∀ᶠ t in 𝓝[>] (1 : ℝ), μ (t • C) ≠ ∞) {D D' : ℝ}
    (hD : HasDerivWithinAt (fun h ↦ μ.real (Metric.cthickening h C)) D (Ici 0) 0)
    (hD' : HasDerivWithinAt (fun t : ℝ ↦ μ.real (t • C)) D' (Ici 1) 1) :
    w * D ≤ D' := by
  let k : ℝ → ℝ := fun h ↦ 1 + (h + h ^ 2) / w
  have hk : HasDerivAt k (1 / w) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).add (hasDerivAt_pow 2 0)).div_const w).const_add 1 using 1 <;>
      norm_num [k]
  have hk_mem : ∀ h > 0, 1 < k h := fun h hh ↦ by
    have : 0 < (h + h ^ 2) / w := div_pos (by positivity) hw
    dsimp [k]
    linarith
  have hk_t : Tendsto k (𝓝[>] 0) (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa [k] using hk.continuousAt.continuousWithinAt.tendsto (s := Ioi 0)
    · exact eventually_nhdsWithin_of_forall hk_mem
  have hcomp := hD'.comp_of_eq 0 (hk.hasDerivWithinAt (s := Ici 0))
    (fun h (hh : 0 ≤ h) ↦ by dsimp [k]; exact le_add_of_nonneg_right (by positivity)) (by simp [k])
  have hfin_k := hk_t.eventually hfin
  have hzero_fin : μ (Metric.cthickening 0 C) ≠ ∞ := by
    obtain ⟨h, hf, hh⟩ := (hfin_k.and self_mem_nhdsWithin).exists
    exact ne_top_of_le_ne_top hf (measure_mono
      (hC.cthickening_subset_smul hw hball (h := 0) (h' := h + h ^ 2) (by positivity)
        (by nlinarith [sq_pos_of_pos hh])))
  have hle : D ≤ D' * (1 / w) := by
    apply le_of_tendsto_of_tendsto
      (by simpa [Ici_sdiff_left] using hasDerivWithinAt_iff_tendsto_slope.1 hD)
      (by simpa [Ici_sdiff_left] using hasDerivWithinAt_iff_tendsto_slope.1 hcomp)
    filter_upwards [self_mem_nhdsWithin, hfin_k] with h (hh : 0 < h) hf
    have h0 := measureReal_mono (μ := μ) (self_subset_cthickening (δ := 0) C) hzero_fin
    have h1 := measureReal_mono (μ := μ)
      (hC.cthickening_subset_smul hw hball (h := h) (h' := h + h ^ 2) (by positivity)
        (by nlinarith [sq_pos_of_pos hh])) hf
    simp only [slope_def_field, Function.comp_apply, k, zero_pow two_ne_zero,
      zero_div, add_zero, one_smul, sub_zero]
    exact div_le_div_of_nonneg_right (sub_le_sub h1 h0) hh.le
  calc w * D ≤ w * (D' * (1 / w)) := mul_le_mul_of_nonneg_left hle hw.le
    _ = D' := by field_simp

end Convex
