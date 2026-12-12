/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import TauCeti.Analysis.LocallyConvex.Separation

/-!
# Polynormable spaces are the locally convex spaces

Mathlib has two notions of local convexity for a topological vector space `E` over `𝕜 = ℝ` or
`ℂ`: `PolynormableSpace 𝕜 E`, saying that the topology of `E` is given by the family of all its
continuous seminorms, and `LocallyConvexSpace 𝕜 E`, saying that every point has a basis of
neighbourhoods that are convex over `𝕜` for the order `ComplexOrder` (whose nonnegative elements
are the nonnegative reals). This file shows that they agree
(`TauCeti.polynormableSpace_iff_locallyConvexSpace`), so that results stated for either class
apply to the other.

A polynormable space is locally convex without any further hypothesis
(`PolynormableSpace.toLocallyConvexSpace`), since its topology has a basis of seminorm balls at
zero. This extends to `ℂ` the low-priority instance Mathlib provides over `ℝ`. Conversely
Mathlib's `LocallyConvexSpace.toPolynormableSpace` presents a locally convex topological vector
space by the gauges of its absolutely convex open neighbourhoods of zero; it is stated for a space
with a compatible real structure, which a `𝕜`-module always carries by restriction of scalars.

The comparison of local convexity over `𝕜` and over `ℝ` is `TauCeti.locallyConvexSpace_RCLike_iff`.
-/

public section

open scoped ComplexOrder

variable (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- A polynormable space over `ℝ` or `ℂ` is locally convex over the same scalars, for the order
`ComplexOrder` on `𝕜`. This is not an instance: Mathlib's `LocallyConvexSpace.toPolynormableSpace`
is an instance in the opposite direction. -/
theorem PolynormableSpace.toLocallyConvexSpace [PolynormableSpace 𝕜 E] :
    LocallyConvexSpace 𝕜 E := by
  let : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace
  exact TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance

namespace TauCeti

/-- A real or complex topological vector space is polynormable, that is, its topology is given by
its continuous seminorms, if and only if it is locally convex over the same scalars. -/
theorem polynormableSpace_iff_locallyConvexSpace [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] :
    PolynormableSpace 𝕜 E ↔ LocallyConvexSpace 𝕜 E := by
  refine ⟨fun _ ↦ PolynormableSpace.toLocallyConvexSpace 𝕜 E, fun _ ↦ ?_⟩
  let : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  exact LocallyConvexSpace.toPolynormableSpace

end TauCeti
