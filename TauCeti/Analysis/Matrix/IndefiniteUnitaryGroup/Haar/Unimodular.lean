/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.Basic
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# Unitary groups of hermitian forms are unimodular

Let `A` be an invertible hermitian matrix over `ℂ`. Every left Haar measure on its unitary group
`U(A) = {g | gᴴ A g = A}` is also right invariant, since it is proportional to the Cayley measure,
which is invariant on both sides.

## Main results

* `Matrix.unitaryGroupOf.isMulRightInvariant_of_isHaarMeasure`: a Haar measure on `U(A)` is right
  invariant.
-/

public section

open MeasureTheory Measure

namespace Matrix.unitaryGroupOf

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
  [MeasurableSpace (unitaryGroupOf A)] [BorelSpace (unitaryGroupOf A)]

/-- **The unitary group of an invertible hermitian matrix is unimodular**: every left Haar measure
on it is right invariant. -/
theorem isMulRightInvariant_of_isHaarMeasure (hA : A.IsHermitian) (hA' : IsUnit A)
    (ν : Measure (unitaryGroupOf A)) [ν.IsHaarMeasure] : ν.IsMulRightInvariant := by
  have := (isClosedEmbedding_val hA').locallyCompactSpace
  let μ : Measure (skewAdjoint.submodule ℝ (Matrix n n ℂ)) := addHaar
  have := isHaarMeasure_cayleyMeasure μ hA hA'
  have := isMulRightInvariant_cayleyMeasure μ hA hA'
  exact isMulRightInvariant_of_isHaarMeasure_of_isMulRightInvariant ν (cayleyMeasure A μ)

end Matrix.unitaryGroupOf
