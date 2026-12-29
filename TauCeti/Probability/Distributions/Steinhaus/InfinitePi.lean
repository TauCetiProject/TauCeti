/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Steinhaus.Basic
public import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Independent phases indexed by an arbitrary type

Product Haar probability on the power of the unit torus realizes an entire family of
independent phases on a single space. This allows finite subsums of a randomized series
to be compared in the same Bochner space.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

/-- Coordinate phases on an arbitrary product of period-one circles are independent
and uniformly distributed. -/
theorem independentPhases_infinitePi_addCircle {ι : Type*} :
    IndependentPhases (Measure.infinitePi fun _ : ι ↦ (volume : Measure (AddCircle (1 : ℝ))))
      (fun i ω ↦ (ω i).toCircle) where
  measurable i := by fun_prop
  independent := iIndepFun_infinitePi (X := fun _ (z : AddCircle (1 : ℝ)) ↦ z.toCircle)
    (fun _ ↦ by fun_prop)
  map_mul i a := (measurePreserving_eval_infinitePi
    (fun _ : ι ↦ (volume : Measure (AddCircle (1 : ℝ)))) i).map_mul_toCircle a

end TauCeti
