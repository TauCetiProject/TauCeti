/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.RingTheory.HopfAlgebra.Basic
import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Topology.Algebra.PointTopology.RealComponents
import TauCeti.Topology.ConnectedComponents

/-!
# Examples of connected components of real points

* The discrete group `ℤ` has infinitely many connected components, so it is not isomorphic, as a
  topological group, to the group of real points of an affine group of finite type over `ℝ`,
  although it is a closed subgroup of `ℝ`.
-/

namespace TauCeti.PointTopology

/-- The discrete group `ℤ` has infinitely many connected components, so it is not isomorphic, as
a topological group, to the group of real points of an affine group of finite type over `ℝ`. -/
example (H : Type*) [CommRing H] [HopfAlgebra ℝ H] [Algebra.FiniteType ℝ H] :
    IsEmpty (WithConv (H →ₐ[ℝ] ℝ) ≃ₜ* Multiplicative ℤ) := by
  refine ⟨fun e ↦ ?_⟩
  have : Finite (ConnectedComponents (Multiplicative ℤ)) :=
    .of_equiv _ e.toHomeomorph.connectedComponentsCongr.toEquiv
  have hinj : ((↑) : Multiplicative ℤ → ConnectedComponents (Multiplicative ℤ)).Injective :=
    fun a b h ↦ by
      simpa [connectedComponent_eq_singleton] using ConnectedComponents.coe_eq_coe'.1 h
  exact not_finite_iff_infinite.2 (inferInstance : Infinite (Multiplicative ℤ))
    (.of_injective _ hinj)

end TauCeti.PointTopology
