/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The characteristic polynomial of the transpose

Over a commutative ring, the transpose `f.dualMap` of an endomorphism `f` of a finite free module
has the characteristic polynomial of `f` (`LinearMap.charpoly_dualMap`): in the dual basis its
matrix is the transposed matrix of `f`. Over a domain they therefore have the same eigenvalues
(`Module.End.hasEigenvalue_dualMap_iff`). In particular, a left `μ`-eigenvector `φ` and a
`μ`-eigenspace contained in a line `R ∙ v` with `φ v ≠ 0` make `v` a right `μ`-eigenvector
(`Module.End.apply_eq_smul_of_dualMap_eq_smul`). Over a field, their kernels also have the same
dimension (`LinearMap.finrank_ker_dualMap`), and hence so do their eigenspaces
(`Module.End.finrank_eigenspace_dualMap`).
-/

public section

open Module

namespace LinearMap

/-- Over a commutative ring, the transpose of an endomorphism of a finite free module has the
same characteristic polynomial. -/
@[simp]
theorem charpoly_dualMap {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (f : Module.End R M) :
    f.dualMap.charpoly = f.charpoly := by
  nontriviality R
  let b := Module.Free.chooseBasis R M
  rw [← charpoly_toMatrix f b, ← charpoly_toMatrix f.dualMap b.dualBasis, dualMap_def,
    toMatrix_transpose, Matrix.charpoly_transpose]

/-- An endomorphism of a finite-dimensional vector space and its transpose have kernels of the
same dimension. -/
@[simp]
theorem finrank_ker_dualMap {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) :
    finrank K (ker f.dualMap) = finrank K (ker f) := by
  have h₁ := finrank_range_add_finrank_ker f.dualMap
  have h₂ := finrank_range_add_finrank_ker f
  rw [finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at h₁
  omega

end LinearMap

namespace Module.End

/-- Over a domain, an endomorphism of a finite free module and its transpose have the same
eigenvalues, since they have the same characteristic polynomial. -/
@[simp]
theorem hasEigenvalue_dualMap_iff {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] [Module.Free R M] [Module.Finite R M] (f : Module.End R M) (μ : R) :
    HasEigenvalue f.dualMap μ ↔ HasEigenvalue f μ := by
  rw [hasEigenvalue_iff_isRoot_charpoly, hasEigenvalue_iff_isRoot_charpoly,
    LinearMap.charpoly_dualMap]

/-- An endomorphism of a finite-dimensional vector space and its transpose have eigenspaces of the
same dimension. -/
@[simp]
theorem finrank_eigenspace_dualMap {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) (μ : K) :
    finrank K (eigenspace f.dualMap μ) = finrank K (f.eigenspace μ) := by
  have h : f.dualMap - μ • 1 = (f - μ • 1).dualMap := by
    ext φ x
    simp
  rw [eigenspace_def, eigenspace_def, h, LinearMap.finrank_ker_dualMap]

/-- **A right eigenvector from a left one.** Let `f` be an endomorphism of a finite free module
over a domain, with a left `μ`-eigenvector `φ`, `f.dualMap φ = μ • φ`, and with `μ`-eigenspace
contained in the line `R ∙ v`. If `φ v ≠ 0`, then `v` is a right `μ`-eigenvector: `μ` is an
eigenvalue of `f.dualMap`, hence of `f`, and its eigenvectors are the nonzero multiples of `v`. -/
theorem apply_eq_smul_of_dualMap_eq_smul {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] {f : Module.End R M}
    {φ : Module.Dual R M} {μ : R} {v : M}
    (hφ : f.dualMap φ = μ • φ) (hφv : φ v ≠ 0) (hker : f.eigenspace μ ≤ R ∙ v) :
    f v = μ • v := by
  have hdual : HasEigenvalue f.dualMap μ :=
    hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.2 hφ, fun h ↦ hφv (by simp [h])⟩
  obtain ⟨w, hw⟩ := ((hasEigenvalue_dualMap_iff f μ).1 hdual).exists_hasEigenvector
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hker hw.1)
  have hc : c ≠ 0 := by
    rintro rfl
    exact hw.2 (zero_smul R v)
  have h := hw.apply_eq_smul
  rw [map_smul, smul_comm] at h
  exact smul_right_injective M hc h

end Module.End
