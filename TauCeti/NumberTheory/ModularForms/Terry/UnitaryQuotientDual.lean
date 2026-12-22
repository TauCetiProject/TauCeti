/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.FunctionTransport
public import TauCeti.Analysis.InnerProductSpace.Conjugation
public import TauCeti.RepresentationTheory.Continuous.Conjugate
public import TauCeti.RepresentationTheory.Continuous.InvariantComplement
public import TauCeti.RepresentationTheory.Continuous.Subrepresentation

/-!
# Unitary quotients, conjugate duals, and automorphic-function transport

This umbrella module gathers the general interfaces used to transport vector-valued automorphic
functions through invariant complements, stable quotients, and conjugate-dual equivalences.

* `ContRepresentation.IsUnitary.quotientEquivOrthogonal` identifies a stable unitary quotient
  with the orthogonal complement and proves the native descended representation unitary.
* `ContRepresentation.quotientMap` is the canonical quotient projection as a continuous
  intertwiner.
* `OrthonormalBasis.conjugateToDualLinearEquiv` and
  `ContRepresentation.IsUnitary.conjugateEquivContragredient` identify the conjugate
  representation—not the original representation—with its contragredient.
* `ContRepresentation.IsCovariant.comp_intertwiner` and the analytic transport lemmas preserve
  covariance, holomorphy, exponential comparison, boundedness, and vanishing under bounded
  intertwiners.

The declarations live in the corresponding inner-product and representation-theory modules so
that unrelated consumers do not need to import a roadmap-specific implementation file.

Primary Roadmap: TauCetiRoadmap/ModularFormsPartII/README.md
Accepted Roadmap PR: https://github.com/TauCetiProject/TauCetiRoadmap/pull/4974
-/
