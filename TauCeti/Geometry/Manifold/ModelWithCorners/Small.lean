/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# Smallness of Lindelöf charted spaces with corners

A countable chart cover transfers smallness from the chart space to the whole space.

## Main declaration

* `ModelWithCorners.small_of_lindelof` gives smallness for Lindelöf charted spaces with a
  finite-dimensional model with corners in any universe where the scalar field is small.
-/

public section

universe w

namespace ModelWithCorners

/-- A Lindelöf space with charts in the domain of a finite-dimensional model with corners
is small in any universe where the scalar field is small. -/
theorem small_of_lindelof {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Small.{w} 𝕜]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) (S : Type*)
    [TopologicalSpace S] [ChartedSpace H S] [LindelofSpace S] : Small.{w} S := by
  have : Small.{w} E := Module.Finite.small.{w} 𝕜 E
  have : Small.{w} H := small_of_injective I.injective
  exact ChartedSpace.small_of_lindelof H S

end ModelWithCorners
