/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality

/-!
# Tensoriality of a linear map of the value at a point

A linear map on the fibre at `x`, applied to the value of a section at `x`, is tensorial at `x`.
-/

public section

/-- Applying a linear map on the fibre at `x` to the value of a section at `x` is tensorial. -/
theorem LinearMap.tensorialAt_apply {𝕜 E H M F A : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {V : M → Type*} [TopologicalSpace (Bundle.TotalSpace F V)] [∀ x, AddCommGroup (V x)]
    [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
    [AddCommGroup A] [Module 𝕜 A] {x : M} (L : V x →ₗ[𝕜] A) :
    TensorialAt I F (fun σ : Π y, V y ↦ L (σ x)) x where
  smul _ _ := map_smul _ _ _
  add _ _ := map_add _ _ _
