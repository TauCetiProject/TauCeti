/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.LinearAlgebra.Charpoly.EigenvalueModuli

/-!
# Eigenvalue moduli of positive operators

For a positive operator the decreasing list of eigenvalue moduli agrees with the sorted
real eigenvalues, since all its eigenvalues are nonnegative.
-/

public section

open Module

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {A : E →ₗ[ℂ] E} {n : ℕ}

/-- The eigenvalue moduli of a positive operator are its eigenvalues in decreasing order. -/
theorem IsPositive.eigenvalueModuli_eq_eigenvalues (hA : A.IsPositive) (hn : finrank ℂ E = n)
    (i : Fin n) : A.eigenvalueModuli i = hA.isSymmetric.eigenvalues hn i := by
  have hre : A.charpoly.roots.map (‖·‖) = A.charpoly.roots.map RCLike.re := by
    refine Multiset.map_congr rfl fun z hz ↦ ?_
    rw [hA.isSymmetric.roots_charpoly_eq_eigenvalues hn] at hz
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hz
    simp [abs_of_nonneg (hA.nonneg_eigenvalues hn j)]
  rw [eigenvalueModuli_def, hre, hA.isSymmetric.sort_roots_charpoly_eq_eigenvalues hn]
  simp

end LinearMap
