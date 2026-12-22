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
* `Matrix.unitaryGroupOf.regular_of_isHaarMeasure_of_isClosed`: for invertible `A`, a Haar measure
  on a closed subgroup of `U(A)` is regular.
-/

public section

open MeasureTheory Measure

namespace Matrix.unitaryGroupOf

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

/-- Haar measures on a closed subgroup `V` of the unitary group of an invertible complex matrix `A`
are regular, as `V` is metrizable and σ-compact. -/
theorem regular_of_isHaarMeasure_of_isClosed (hA : IsUnit A) {V : Subgroup (unitaryGroupOf A)}
    [IsClosed (V : Set (unitaryGroupOf A))] [MeasurableSpace V] [BorelSpace V] (ν : Measure V)
    [ν.IsHaarMeasure] : ν.Regular := by
  have : TopologicalSpace.PseudoMetrizableSpace (unitaryGroupOf A) :=
    .subtype (X := GL n ℂ) (unitaryGroupOf A)
  have : TopologicalSpace.PseudoMetrizableSpace V := .subtype (X := unitaryGroupOf A) V
  have hV := (isClosedEmbedding_val hA).comp
    (IsClosed.isClosedEmbedding_subtypeVal ‹IsClosed (V : Set (unitaryGroupOf A))›)
  have : LocallyCompactSpace V := hV.locallyCompactSpace
  have : SigmaCompactSpace V := hV.sigmaCompactSpace
  infer_instance

variable [MeasurableSpace (unitaryGroupOf A)] [BorelSpace (unitaryGroupOf A)]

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
