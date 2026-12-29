/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import TauCeti.MeasureTheory.Measure.WithDensity
public import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Topological support of the gamma distribution

This file identifies the support of a gamma law with positive shape and rate, together with the
interior of its convex hull. Although the law is almost surely strictly positive, every
neighbourhood of zero has positive mass, so the support is the closed nonnegative half-line
`[0, ∞)`, whose convex hull has interior `(0, ∞)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

/-- A gamma law with positive shape and rate has topological support `[0, ∞)`. -/
@[simp]
theorem support_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (gammaMeasure a r).support = Ici 0 := by
  rw [gammaMeasure]
  calc
    (volume.withDensity (gammaPDF a r)).support = closure (Ioi 0) :=
      Measure.support_withDensity_eq_closure_of_subset
        (measurable_gammaPDF a r) isOpen_Ioi
        (fun x hx ↦ by
          rw [Function.mem_support, gammaPDF, ENNReal.ofReal_ne_zero_iff]
          exact gammaPDFReal_pos ha hr hx)
        (fun x hx ↦ by
          rw [closure_Ioi (0 : ℝ)]
          by_contra h
          exact hx (gammaPDF_of_neg (lt_of_not_ge h)))
    _ = Ici 0 := closure_Ioi (0 : ℝ)

/-- The interior of the convex hull of the support of a gamma law with positive shape and rate is
the open positive half-line `Ioi 0`. -/
theorem interior_convexHull_support_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    interior (convexHull ℝ (gammaMeasure a r).support) = Ioi 0 := by
  rw [support_gammaMeasure ha hr, (convex_Ici (0 : ℝ)).convexHull_eq, interior_Ici]

end TauCeti.Probability
