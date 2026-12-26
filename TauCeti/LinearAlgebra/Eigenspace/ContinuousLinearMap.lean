/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Eigenspaces of continuous linear endomorphisms

An eigenspace of a continuous linear endomorphism `f` of a Hausdorff topological module is closed
(`ContinuousLinearMap.isClosed_eigenspace`). So in a complete space it is complete
(`ContinuousLinearMap.completeSpace_eigenspace`), and operators between eigenspaces of continuous
linear endomorphisms of Banach spaces, such as the restrictions
`ContinuousLinearMap.restrictEigenspace` of an operator intertwining two endomorphisms, are again
operators between Banach spaces.

A generalized eigenspace of `f` for a scalar outside the spectrum of `f` as a continuous
endomorphism is zero (`ContinuousLinearMap.maxGenEigenspace_eq_bot_of_notMem_spectrum`), in any
topological module.
-/

public section

namespace ContinuousLinearMap

open Module End

section Spectrum

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [ContinuousConstSMul R M] [IsTopologicalAddGroup M]

/-- A continuous linear endomorphism has no nonzero generalized eigenvector for a scalar outside
its spectrum. -/
theorem maxGenEigenspace_eq_bot_of_notMem_spectrum (f : M →L[R] M) {μ : R}
    (hμ : μ ∉ spectrum R f) : maxGenEigenspace (f : End R M) μ = ⊥ := by
  by_contra h
  -- `HasUnifEigenvalue f μ ⊤` unfolds to `maxGenEigenspace f μ ≠ ⊥`.
  have hev : HasUnifEigenvalue (f : End R M) μ ⊤ := h
  -- Forgetting continuity sends `μ - f` to `μ - f`, so it maps a unit to a unit.
  have hf : toLinearMapRingHom (algebraMap R (M →L[R] M) μ - f) =
      algebraMap R (End R M) μ - (f : End R M) := by
    ext x
    simp [Algebra.algebraMap_eq_smul_one]
  have hu := (spectrum.notMem_iff.1 hμ).map toLinearMapRingHom
  rw [hf] at hu
  exact spectrum.mem_iff.1 (HasUnifEigenvalue.lt zero_lt_one hev).mem_spectrum hu

end Spectrum

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [UniformSpace M] [CompleteSpace M]
  [T0Space M] [ContinuousConstSMul R M] [IsTopologicalAddGroup M]

/-- An eigenspace of a continuous linear endomorphism of a complete space is complete. -/
instance completeSpace_eigenspace (f : M →L[R] M) (μ : R) :
    CompleteSpace (eigenspace (f : End R M) μ) :=
  (isClosed_eigenspace f μ).completeSpace_coe

end ContinuousLinearMap
