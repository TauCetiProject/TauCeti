/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.IdentityComponent
public import TauCeti.Geometry.Lie.Subgroup.Units
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# Components of closed subgroups of units

The units of a finite-dimensional normed real algebra form a second
countable Lie group. Each closed subgroup has countably many components.
-/

public section

open Topology
open scoped Manifold

/-- A closed embedding into the units of a finite-dimensional normed real algebra
gives a countable group of connected components. -/
theorem Topology.IsClosedEmbedding.countable_quotient_connectedComponentOfOne_units
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {φ : H →* Aˣ} (hφ : IsClosedEmbedding φ) :
    Countable (H ⧸ Subgroup.connectedComponentOfOne H) := by
  have := FiniteDimensional.completeSpace ℝ A
  have : SecondCountableTopology Aˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  exact hφ.countable_quotient_connectedComponentOfOne 𝓘(ℝ, A)
