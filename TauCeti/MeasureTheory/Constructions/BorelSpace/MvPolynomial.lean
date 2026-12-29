/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Topology.Algebra.MvPolynomial.SignSets

/-!
# Measurability of the sign sets and zero sets of multivariate polynomials

When open sets of `σ → R` are measurable, the sign sets `MvPolynomial.posSet f` and
`MvPolynomial.negSet f` of a multivariate polynomial `f` are measurable, being open, and so is
its zero set `MvPolynomial.zeroSet f`, being closed. The sign classes `MvPolynomial.signClass f ε`
of a countable family of polynomials are measurable, being countable intersections of sign sets.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R]
  [MeasurableSpace (σ → R)] [OpensMeasurableSpace (σ → R)]

@[simp, measurability]
theorem measurableSet_posSet [LinearOrder R] [OrderClosedTopology R] (f : MvPolynomial σ R) :
    MeasurableSet (posSet f) :=
  (isOpen_posSet f).measurableSet

@[simp, measurability]
theorem measurableSet_negSet [LinearOrder R] [OrderClosedTopology R] (f : MvPolynomial σ R) :
    MeasurableSet (negSet f) :=
  (isOpen_negSet f).measurableSet

@[simp, measurability]
theorem measurableSet_zeroSet [T1Space R] (f : MvPolynomial σ R) : MeasurableSet (zeroSet f) :=
  (isClosed_zeroSet f).measurableSet

@[measurability]
theorem measurableSet_signClass [LinearOrder R] [OrderClosedTopology R] {ι : Type*} [Countable ι]
    (f : ι → MvPolynomial σ R) (ε : ι → Bool) : MeasurableSet (signClass f ε) :=
  signClass_eq_iInter f ε ▸ MeasurableSet.iInter fun j => by
    split_ifs
    exacts [measurableSet_posSet _, measurableSet_negSet _]

end MvPolynomial
