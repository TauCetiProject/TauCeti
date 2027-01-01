/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Distributions.Steinhaus.Basic
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Independent phases on an arbitrary product torus

The product of unit additive circles realizes a family of independent phases on a
single probability space, so finite partial sums of a randomized series use the
same phases on overlapping index sets.
-/

public section

open MeasureTheory

namespace TauCeti

/-- The coordinate phases of the product of arbitrarily many unit additive circles
are independent and uniformly distributed on the multiplicative circle. -/
theorem independentPhases_infinitePi_addCircle {ι : Type*} :
    IndependentPhases (Measure.infinitePi fun _ : ι ↦ (volume : Measure (AddCircle (1 : ℝ))))
      (fun i ω ↦ (ω i).toCircle) where
  measurable i := by fun_prop
  independent := ProbabilityTheory.iIndepFun_infinitePi
    (X := fun _ (z : AddCircle (1 : ℝ)) ↦ z.toCircle) (by fun_prop)
  map_mul i a := (measurePreserving_eval_infinitePi
    (fun _ : ι ↦ (volume : Measure (AddCircle (1 : ℝ)))) i).map_mul_toCircle a

end TauCeti
