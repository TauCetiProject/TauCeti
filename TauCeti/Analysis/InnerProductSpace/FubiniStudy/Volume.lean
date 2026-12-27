/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.InnerProductSpace.FubiniStudy.Chart
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# The volume density of the Fubini–Study metric in an affine chart

In the affine chart `t ↦ [1 : t]` of real projective space of dimension `n`, the Riemannian volume
density of the Fubini–Study metric `M(t)` (`TauCeti.fubiniStudyMetric`) is
`(det M(t))^{1/2} = (1 + ‖t‖²)^{-(n+1)/2}`. Its integral over `ℝⁿ` is `π^{(n+1)/2} / Γ((n+1)/2)`,
half the area of the unit sphere of `ℝ^{n+1}`. Since the chart misses only a hyperplane, this is
the volume of real projective space.

The Shub–Smale intensity of the common real zeros of a system of independent Kostlan polynomials,
as many as there are variables, is a constant multiple of this density.

## Main results

* `EuclideanSpace.sqrt_det_fubiniStudyMetric`: the volume density is `(1 + ‖t‖²)^{-(n+1)/2}`.
* `TauCeti.integrable_sqrt_det_fubiniStudyMetric` and
  `TauCeti.integral_sqrt_det_fubiniStudyMetric`: it is integrable, with integral
  `π^{(n+1)/2} / Γ((n+1)/2)`.
-/

public section

open MeasureTheory Real

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The volume density of the Fubini–Study metric in the affine chart is
`(1 + ‖t‖²)^{-(n+1)/2}`, `n` being the dimension. -/
theorem _root_.EuclideanSpace.sqrt_det_fubiniStudyMetric (t : EuclideanSpace ℝ ι) :
    √(fubiniStudyMetric t).det = (1 + ‖t‖ ^ 2) ^ (-((Fintype.card ι : ℝ) + 1) / 2) := by
  have h : 0 ≤ 1 + ‖t‖ ^ 2 := by positivity
  rw [det_fubiniStudyMetric, sqrt_eq_rpow, ← rpow_natCast, ← rpow_neg h, ← rpow_mul h]
  push_cast
  ring_nf

/-- The volume density of the Fubini–Study metric in the affine chart is integrable. -/
theorem integrable_sqrt_det_fubiniStudyMetric :
    Integrable fun t : EuclideanSpace ℝ ι ↦ √(fubiniStudyMetric t).det := by
  simp_rw [EuclideanSpace.sqrt_det_fubiniStudyMetric]
  exact integrable_rpow_neg_one_add_norm_sq (by simp)

/-- **The total volume of the Fubini–Study metric** in the affine chart `t ↦ [1 : t]`: the volume
density has integral `π^{(n+1)/2} / Γ((n+1)/2)`, `n` being the dimension. -/
theorem integral_sqrt_det_fubiniStudyMetric :
    ∫ t : EuclideanSpace ℝ ι, √(fubiniStudyMetric t).det =
      π ^ (((Fintype.card ι : ℝ) + 1) / 2) / Gamma (((Fintype.card ι : ℝ) + 1) / 2) := by
  simp_rw [EuclideanSpace.sqrt_det_fubiniStudyMetric]
  rw [integral_rpow_neg_one_add_norm_sq (by simp), finrank_euclideanSpace, add_sub_cancel_left,
    Gamma_one_half_eq, sqrt_eq_rpow, ← rpow_add pi_pos, add_div]

end TauCeti
