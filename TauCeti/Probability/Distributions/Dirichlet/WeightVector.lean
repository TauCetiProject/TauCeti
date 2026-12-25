/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.MeasureTheory.Constructions.BorelSpace.StdSimplex
import TauCeti.Probability.Distributions.Dirichlet.Measurability

/-!
# Simplex points as Euclidean vectors, and the Dirichlet law

The Dirichlet law `dirichletMeasure a` lives on `EuclideanSpace ℝ ι`, while categorical laws are
parameterized by points of the standard simplex `StdSimplex ℝ≥0 ι`. The weight vector
`p.weightVector` of a simplex point `p` is the passage from the second to the first, so that a
random simplex point `Θ` is Dirichlet distributed when `fun ω => (Θ ω).weightVector` has law
`dirichletMeasure a`. The passage back is `p₀.extendWeights fun c => (x c).toNNReal`, which reads
a Euclidean vector `x` as a simplex point and falls back to `p₀` off the simplex. It is a left
inverse of `weightVector`, and a right inverse almost everywhere for a Dirichlet law.

## Main definitions

* `Convexity.StdSimplex.weightVector`: the weight vector of a simplex point, in
  `EuclideanSpace ℝ ι`.

## Main results

* `Convexity.StdSimplex.extendWeights_weightVector`: a simplex point is recovered from its weight
  vector.
* `TauCeti.Probability.ae_weightVector_extendWeights_dirichletMeasure`: almost every point for a
  Dirichlet law is the weight vector of the simplex point it is read as.
-/

public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Convexity.StdSimplex

variable {ι : Type*}

/-- The weight vector of a point of the standard simplex, as a point of the Euclidean space on
which the Dirichlet law `TauCeti.Probability.dirichletMeasure` lives. -/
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

namespace TauCeti.Probability

open Convexity

variable {ι : Type*} [Fintype ι]

/-- Almost every point `x` for a Dirichlet law is the weight vector of the simplex point that `x`
is read as, whatever the fallback point `p₀`. -/
theorem ae_weightVector_extendWeights_dirichletMeasure (p₀ : StdSimplex ℝ≥0 ι) (a : ι → ℝ) :
    ∀ᵐ x ∂dirichletMeasure a,
      (p₀.extendWeights fun c => (x c).toNNReal).weightVector = x := by
  filter_upwards [ae_extendWeights_dirichletMeasure (a := a) p₀] with x hx
  ext c
  rw [StdSimplex.weightVector_apply, hx]

end TauCeti.Probability
