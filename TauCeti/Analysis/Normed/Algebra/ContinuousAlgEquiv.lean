/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Algebra.Equiv
public import Mathlib.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Operator.ContinuousLinearEquiv

/-!
# Bounded sets under continuous algebra equivalences

`ContinuousAlgEquiv.isBounded_image_iff` transports norm-boundedness using
`ContinuousLinearEquiv.isBounded_image_iff`.
-/

public section

/-- A continuous equivalence of seminormed algebras over a nontrivially normed field preserves
and reflects norm-bounded sets. -/
theorem ContinuousAlgEquiv.isBounded_image_iff {K A B : Type*} [NontriviallyNormedField K]
    [SeminormedRing A] [NormedAlgebra K A] [SeminormedRing B] [NormedAlgebra K B]
    (e : A ≃A[K] B) {s : Set A} : Bornology.IsBounded (e '' s) ↔ Bornology.IsBounded s := by
  simpa only [ContinuousAlgEquiv.coe_coeCLE] using
    (e : A ≃L[K] B).isBounded_image_iff (s := s)
