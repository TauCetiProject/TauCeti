/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.MeasureTheory.Constructions.BorelSpace.StdSimplex

/-!
# Simplex points as Euclidean vectors

The weight vector `p.weightVector` of a point `p` of the standard simplex `StdSimplex ℝ≥0 ι` is the
vector of its weights in `EuclideanSpace ℝ ι`. The passage back is
`p₀.extendWeights fun c => (x c).toNNReal`, which reads a Euclidean vector `x` as the simplex point
whose weights are the nonnegative parts `(x c).toNNReal` of its coordinates, and falls back to `p₀`
when these are not the weights of a simplex point, for finite `ι` when they do not sum to `1`. It
is a left inverse of `weightVector`. This connects laws on Euclidean space that are carried by the
simplex, such as the Dirichlet law, with random simplex points, the parameters of categorical laws.

## Main definitions

* `Convexity.StdSimplex.weightVector`: the weight vector of a simplex point, in
  `EuclideanSpace ℝ ι`.

## Main results

* `Convexity.StdSimplex.extendWeights_weightVector`: a simplex point is recovered from its weight
  vector.
* `Convexity.StdSimplex.measurable_weightVector`: the weight vector depends measurably on the
  simplex point.
-/

public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Convexity.StdSimplex

variable {ι : Type*}

/-- The weight vector of a point of the standard simplex, with real coordinates, as a point of
Euclidean space. -/
def weightVector (p : StdSimplex ℝ≥0 ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun c => (p.weights c : ℝ)

/-- The coordinates of the weight vector are the weights. -/
@[simp]
theorem weightVector_apply (p : StdSimplex ℝ≥0 ι) (c : ι) : p.weightVector c = p.weights c := by
  simp [weightVector]

/-- Reading the weight vector of a simplex point back as a simplex point recovers the point,
whatever the fallback point `p₀`. -/
theorem extendWeights_weightVector (p₀ p : StdSimplex ℝ≥0 ι) :
    p₀.extendWeights (fun c => (p.weightVector c).toNNReal) = p := by
  simp

/-- A simplex point is determined by its weight vector. -/
theorem weightVector_injective :
    Function.Injective (weightVector : StdSimplex ℝ≥0 ι → EuclideanSpace ℝ ι) := fun p q h => by
  rw [← extendWeights_weightVector p p, h, extendWeights_weightVector]

/-- The weight vector depends measurably on the simplex point. -/
@[fun_prop]
theorem measurable_weightVector :
    Measurable (weightVector : StdSimplex ℝ≥0 ι → EuclideanSpace ℝ ι) :=
  (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp <| measurable_pi_iff.2 fun c =>
    measurable_coe_nnreal_real.comp <| (measurable_pi_apply c).comp measurable_toFun_comp_weights

end Convexity.StdSimplex
