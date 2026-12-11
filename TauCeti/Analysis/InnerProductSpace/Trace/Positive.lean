/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.Analysis.InnerProductSpace.BilinearForm.End
import TauCeti.Analysis.InnerProductSpace.Positive.Trace

/-!
# Metric trace of positive semidefinite forms

A bilinear form on a finite-dimensional real inner product space that is nonnegative on the
diagonal has nonnegative metric trace, and its diagonal values are bounded by the trace:
`B u u ≤ tr B ‖u‖²`. So it vanishes on the diagonal when its metric trace is zero, and it is zero
when it is moreover symmetric.

## Main results

* `LinearMap.BilinMap.metricTrace_nonneg`: a form that is nonnegative on the diagonal has
  nonnegative metric trace.
* `LinearMap.BilinMap.apply_self_le_metricTrace_mul_norm_sq`: its diagonal values are bounded by
  the trace, `B u u ≤ tr B ‖u‖²`.
* `LinearMap.BilinMap.apply_self_eq_zero_of_metricTrace_eq_zero`: such a form with zero metric
  trace vanishes on the diagonal.
* `LinearMap.BilinMap.eq_zero_of_isSymm_of_metricTrace_eq_zero`: a symmetric form that is
  nonnegative on the diagonal and has zero metric trace is zero.
-/

public section

namespace LinearMap.BilinMap

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {B : LinearMap.BilinForm ℝ W}

/-- A bilinear form that is nonnegative on the diagonal has nonnegative metric trace. -/
theorem metricTrace_nonneg (hB : ∀ u, 0 ≤ B u u) : 0 ≤ metricTrace B := by
  have h := LinearMap.re_trace_nonneg_of_re_inner_nonneg (TauCeti.bilinFormToEnd B)
    (fun x => by simpa using hB x)
  rwa [LinearMap.BilinForm.trace_bilinFormToEnd] at h

/-- A bilinear form that is nonnegative on the diagonal is bounded on the diagonal by its metric
trace: `B u u ≤ tr B ‖u‖²`. Symmetry is not required. -/
theorem apply_self_le_metricTrace_mul_norm_sq (hB : ∀ u, 0 ≤ B u u) (u : W) :
    B u u ≤ metricTrace B * ‖u‖ ^ 2 := by
  have h := LinearMap.re_inner_le_re_trace_mul_norm_sq (TauCeti.bilinFormToEnd B)
    (fun x => by simpa using hB x) u
  rw [LinearMap.BilinForm.trace_bilinFormToEnd] at h
  simpa using h

/-- A bilinear form that is nonnegative on the diagonal and has zero metric trace vanishes on the
diagonal: its diagonal values are bounded by the trace. -/
theorem apply_self_eq_zero_of_metricTrace_eq_zero (hB : ∀ u, 0 ≤ B u u)
    (htr : metricTrace B = 0) (u : W) : B u u = 0 :=
  le_antisymm (by simpa [htr] using apply_self_le_metricTrace_mul_norm_sq hB u) (hB u)

/-- A symmetric bilinear form that is nonnegative on the diagonal and has zero metric trace is
zero. -/
theorem eq_zero_of_isSymm_of_metricTrace_eq_zero (hsymm : B.IsSymm) (hB : ∀ u, 0 ≤ B u u)
    (htr : metricTrace B = 0) : B = 0 :=
  LinearMap.BilinForm.ext_of_isSymm hsymm LinearMap.BilinForm.isSymm_zero fun u => by
    simpa using apply_self_eq_zero_of_metricTrace_eq_zero hB htr u

end LinearMap.BilinMap
