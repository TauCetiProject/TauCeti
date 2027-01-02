/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Matrix.Transition
public import TauCeti.Probability.MarkovChain.Examples.TwoState

/-!
# The transition matrix of the two-state chain

The chain `twoStateChain a b` on `Bool` moves from `false` to `true` with probability `a` and back
with probability `b`. This file computes one step of its transition matrix `P` on functions, and
the determinant of `1 - P + Π`, where every row of `Π` is the mass vector of a finite measure `π`.

* `TauCeti.Probability.twoStateChain_transitionMatrix_mulVec_false`,
  `TauCeti.Probability.twoStateChain_transitionMatrix_mulVec_true`: the values of `P g`.
* `TauCeti.Probability.det_one_sub_transitionMatrix_twoStateChain_add_stationaryMatrix`: the
  matrix `1 - P + Π` has determinant `a + b` times the total mass of `π`, for every finite measure
  `π`, invariant or not.
* `TauCeti.Probability.isUnit_one_sub_transitionMatrix_twoStateChain_add_stationaryMatrix_iff`:
  for `π ≠ 0` this matrix is invertible exactly when `a + b ≠ 0`, that is, unless the chain is the
  identity. This includes the reducible chains with one of `a`, `b` zero, which have a unique
  invariant law.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace TauCeti.Probability

variable (a b : unitInterval)

/-- One step of the two-state chain from `false`: `(P g) false = (1 - a) g false + a g true`. -/
@[simp]
theorem twoStateChain_transitionMatrix_mulVec_false (g : Bool → ℝ) :
    ((twoStateChain a b).transitionMatrix *ᵥ g) false = (1 - a) * g false + a * g true := by
  simp [Kernel.transitionMatrix_mulVec_apply]
  ring

/-- One step of the two-state chain from `true`: `(P g) true = b g false + (1 - b) g true`. -/
@[simp]
theorem twoStateChain_transitionMatrix_mulVec_true (g : Bool → ℝ) :
    ((twoStateChain a b).transitionMatrix *ᵥ g) true = b * g false + (1 - b) * g true := by
  simp [Kernel.transitionMatrix_mulVec_apply]
  ring

/-- The matrix `1 - P + Π` of the two-state chain and any finite measure `π`, invariant or not, has
determinant `a + b` times the total mass of `π`. -/
theorem det_one_sub_transitionMatrix_twoStateChain_add_stationaryMatrix {π : Measure Bool}
    [IsFiniteMeasure π] :
    (1 - (twoStateChain a b).transitionMatrix + π.stationaryMatrix).det =
      (a + b) * π.real Set.univ := by
  rw [← Matrix.det_reindex_self finTwoEquiv.symm, Matrix.det_fin_two]
  simp [finTwoEquiv, measureReal_singleton_false]
  ring

/-- The matrix `1 - P + Π` of the two-state chain and any nonzero finite measure `π`, invariant or
not, is invertible exactly when `a + b ≠ 0`, that is, unless the chain is the identity. -/
theorem isUnit_one_sub_transitionMatrix_twoStateChain_add_stationaryMatrix_iff {π : Measure Bool}
    [IsFiniteMeasure π] [NeZero π] :
    IsUnit (1 - (twoStateChain a b).transitionMatrix + π.stationaryMatrix) ↔
      (a : ℝ) + b ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_one_sub_transitionMatrix_twoStateChain_add_stationaryMatrix,
    isUnit_iff_ne_zero, mul_ne_zero_iff_right measureReal_univ_ne_zero]

end TauCeti.Probability
