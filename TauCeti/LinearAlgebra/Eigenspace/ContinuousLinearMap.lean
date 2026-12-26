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

If `f - σ` is invertible, the eigenvectors of `(f - σ)⁻¹` (Mathlib's `Ring.inverse`) are those
of `f`, with eigenvalue `(μ - σ)⁻¹` for `f v = μ • v`
(`ContinuousLinearMap.inverse_sub_smul_one_apply_of_apply_eq_smul`,
`ContinuousLinearMap.eigenspace_inverse_sub_smul_one`). This is what turns shifted inverse
iteration into power iteration for `(f - σ)⁻¹`.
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

section Inverse

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul K M]

/-- If `f - σ` is invertible and `f v = μ • v`, then `(f - σ)⁻¹ v = (μ - σ)⁻¹ • v`. -/
theorem inverse_sub_smul_one_apply_of_apply_eq_smul {f : M →L[K] M} {σ μ : K}
    (hσ : IsUnit (f - σ • 1)) {v : M} (hv : f v = μ • v) :
    Ring.inverse (f - σ • 1) v = (μ - σ)⁻¹ • v := by
  have hA : (f - σ • 1) v = (μ - σ) • v := by simp [hv, sub_smul]
  have hinv : Ring.inverse (f - σ • 1) ((f - σ • 1) v) = v := by
    simpa using congr($(Ring.inverse_mul_cancel _ hσ) v)
  rw [hA, map_smul] at hinv
  rcases eq_or_ne μ σ with rfl | h
  · rw [sub_self, zero_smul] at hinv
    simp [← hinv]
  · conv_rhs => rw [← hinv]
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 h), one_smul]

/-- If `f - σ` is invertible, the eigenspace of `(f - σ)⁻¹` for `(μ - σ)⁻¹` is the eigenspace of
`f` for `μ`. For `μ = σ` both are `⊥`. -/
theorem eigenspace_inverse_sub_smul_one {f : M →L[K] M} {σ : K} (hσ : IsUnit (f - σ • 1))
    (μ : K) :
    eigenspace ((Ring.inverse (f - σ • 1) : M →L[K] M) : End K M) (μ - σ)⁻¹ =
      eigenspace (f : End K M) μ := by
  ext x
  simp only [mem_eigenspace_iff, coe_coe]
  refine ⟨fun hx ↦ ?_, inverse_sub_smul_one_apply_of_apply_eq_smul hσ⟩
  have hx' : (f - σ • 1) (Ring.inverse (f - σ • 1) x) = x := by
    simpa using congr($(Ring.mul_inverse_cancel _ hσ) x)
  rw [hx, map_smul] at hx'
  rcases eq_or_ne μ σ with rfl | h
  · rw [sub_self, inv_zero, zero_smul] at hx'
    simp [← hx']
  · have : (f - σ • 1) x = (μ - σ) • x := by
      rw [← hx', smul_smul, mul_inv_cancel₀ (sub_ne_zero.2 h), one_smul, hx']
    simpa [sub_smul, sub_eq_iff_eq_add] using this

end Inverse

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [UniformSpace M] [CompleteSpace M]
  [T0Space M] [ContinuousConstSMul R M] [IsTopologicalAddGroup M]

/-- An eigenspace of a continuous linear endomorphism of a complete space is complete. -/
instance completeSpace_eigenspace (f : M →L[R] M) (μ : R) :
    CompleteSpace (eigenspace (f : End R M) μ) :=
  (isClosed_eigenspace f μ).completeSpace_coe

end ContinuousLinearMap
