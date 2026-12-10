/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.UniformOn
public import TauCeti.Geometry.Convex.ConvexSpace.NNReal
public import TauCeti.Probability.Distributions.Categorical.Basic

/-!
# The categorical law with equal weights

On a nonempty finite measurable space, the categorical law of the barycenter of the
standard simplex is the uniform law `ProbabilityTheory.uniformOn Set.univ`.

## Main statements

* `TauCeti.Probability.categoricalMeasure_toNNReal_barycenter`: the categorical law with equal
  weights is the uniform law.
-/

public section

open Convexity MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {I : Type*} [Fintype I] [Nonempty I] [MeasurableSpace I]

/-- The categorical law with equal weights is the uniform law. -/
theorem categoricalMeasure_toNNReal_barycenter :
    categoricalMeasure (StdSimplex.barycenter : StdSimplex ℝ I).toNNReal =
      uniformOn Set.univ := by
  classical
  ext s hs
  simp [categoricalMeasure_def, Measure.dirac_apply' _ hs, uniformOn_univ,
    Measure.count_apply_finite' s.toFinite hs, Set.indicator_apply, Finset.sum_ite,
    div_eq_mul_inv]

end TauCeti.Probability
