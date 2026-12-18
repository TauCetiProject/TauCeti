/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Unipotent
public import Mathlib.LinearAlgebra.FixedSubmodule

import TauCeti.LinearAlgebra.End.Nilpotent.Centralizer

/-!
# Eigenspaces of unipotent automorphisms

A unipotent automorphism has maximal generalized `1`-eigenspace equal to the whole space and has
no eigenvalues other than one.

## Main declarations

* `LinearMap.GeneralLinearGroup.IsUnipotent.maxGenEigenspace_one_eq_top`: the maximal generalized
  `1`-eigenspace of a unipotent automorphism is the whole space.
* `LinearMap.GeneralLinearGroup.IsUnipotent.eigenvalue_eq_one`: every eigenvalue of a unipotent
  automorphism is one.
* `LinearMap.GeneralLinearGroup.IsUnipotent.finite_of_finrank_fixedSubmodule_ne_zero`:
  finiteness of the fixed space with positive rank forces finiteness of the entire space.

## References

* T. A. Springer, *Linear Algebraic Groups*, Section 2.4.
-/

public section

open LinearMap

universe u v

noncomputable section

namespace LinearMap.GeneralLinearGroup

variable {K : Type u} {V : Type v}

section CommRing

variable [CommRing K] [AddCommGroup V] [Module K V]

/-- The maximal generalized eigenspace for the eigenvalue one of a unipotent automorphism is the
whole space. -/
@[simp]
theorem IsUnipotent.maxGenEigenspace_one_eq_top {g : GeneralLinearGroup K V}
    (hg : LinearMap.GeneralLinearGroup.IsUnipotent g) :
    Module.End.maxGenEigenspace (g : Module.End K V) 1 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [Module.End.mem_maxGenEigenspace]
  rw [LinearMap.GeneralLinearGroup.isUnipotent_def] at hg
  obtain ⟨n, hn⟩ := hg
  refine ⟨n, ?_⟩
  simpa using LinearMap.congr_fun hn x

end CommRing

section IsDomain

variable [CommRing K] [IsDomain K] [AddCommGroup V] [Module K V] [Module.IsTorsionFree K V]

/-- Every eigenvalue of a unipotent automorphism is one. -/
theorem IsUnipotent.eigenvalue_eq_one {g : GeneralLinearGroup K V}
    (hg : LinearMap.GeneralLinearGroup.IsUnipotent g)
    {v : V} (hv : v ≠ 0) {μ : K} (heigen : (g : Module.End K V) v = μ • v) :
    μ = 1 := by
  rw [LinearMap.GeneralLinearGroup.isUnipotent_def] at hg
  have heigenvalue : Module.End.HasEigenvalue (g : Module.End K V) μ :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr heigen, hv⟩
  have hsub : Module.End.HasEigenvalue ((g : Module.End K V) - 1) (μ - 1) := by
    have hshift : Module.End.HasEigenvalue (g : Module.End K V) ((μ - 1) + 1) := by
      simpa using heigenvalue
    simpa only [one_smul, Module.End.one_eq_id] using
      (Module.End.hasEigenvalue_sub_iff (f := (g : Module.End K V))
        (ρ := (1 : K)) (μ := μ - 1)).mpr hshift
  exact sub_eq_zero.mp (hsub.isNilpotent_of_isNilpotent hg).eq_zero

end IsDomain

/-- A unipotent linear equivalence with a fixed submodule of nonzero finite rank acts on a
finite-dimensional space. -/
theorem IsUnipotent.finite_of_finrank_fixedSubmodule_ne_zero {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] {g : V ≃ₗ[K] V}
    (hg : (GeneralLinearGroup.ofLinearEquiv g).IsUnipotent)
    (h : Module.finrank K g.toLinearMap.fixedSubmodule ≠ 0) : Module.Finite K V := by
  rw [GeneralLinearGroup.isUnipotent_ofLinearEquiv_iff] at hg
  obtain ⟨n, hn⟩ := hg
  rw [LinearMap.fixedSubmodule_eq_ker] at h
  exact Module.End.finite_of_pow_eq_zero_of_finite_ker hn
    (Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h))

end LinearMap.GeneralLinearGroup

end

