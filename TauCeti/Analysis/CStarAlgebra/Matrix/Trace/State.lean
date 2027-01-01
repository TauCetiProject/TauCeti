/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Trace.Duality

/-!
# States of matrix algebras and density matrices

The states of the matrix C⋆-algebra `CStarMatrix n n ℂ` are the functionals `M ↦ tr(ρ M)` for the
density matrices `ρ`, the positive semidefinite matrices of trace one.

## Main declarations

* `CStarMatrix.mem_stateSpace_iff_exists_posSemidef`: the states are the functionals `tr(ρ ·)` for
  the density matrices `ρ`.
-/

public section

open Matrix TauCeti
open scoped ComplexOrder

namespace CStarMatrix

variable {n : Type*} [Fintype n]

/-- **States of matrix algebras are density matrices**: a functional on `CStarMatrix n n ℂ` is a
state exactly when it is `M ↦ tr(ρ M)` for a positive semidefinite matrix `ρ` of trace one. -/
theorem mem_stateSpace_iff_exists_posSemidef {φ : WeakDual ℂ (CStarMatrix n n ℂ)} :
    φ ∈ stateSpace (CStarMatrix n n ℂ) ↔ ∃ ρ : Matrix n n ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      ∀ M : CStarMatrix n n ℂ, φ M = (ρ * ofMatrix.symm M).trace := by
  classical
  rw [mem_stateSpace_iff_map_one]
  refine ⟨fun ⟨hpos, hone⟩ ↦ ?_, fun ⟨ρ, hρ, htr, h⟩ ↦ ⟨fun M hM ↦ ?_, by simp [h, htr]⟩⟩
  · obtain ⟨ρ, hρ, -⟩ := existsUnique_trace_mul_eq (WeakDual.toStrongDual φ).toLinearMap
    replace hρ (M : CStarMatrix n n ℂ) : φ M = (ofMatrix.symm ρ * ofMatrix.symm M).trace := by
      simpa using hρ M
    -- The quadratic form of `ρ` at `v` is the value of `φ` at the positive matrix `v v⋆`.
    have hquad (v : n → ℂ) : 0 ≤ star v ⬝ᵥ (ofMatrix.symm ρ *ᵥ v) := by
      have h := hpos (ofMatrix (vecMulVec v (star v)))
        (nonneg_iff_posSemidef.2 (by simpa using posSemidef_vecMulVec_self_star v))
      rwa [hρ, Equiv.symm_apply_apply, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at h
    exact ⟨ofMatrix.symm ρ, posSemidef_iff_dotProduct_mulVec_of_complex.2 hquad,
      by simpa [hρ] using hone, hρ⟩
  · obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hM
    rw [h, hB, ofMatrix_symm_mul, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
    exact (hρ.mul_mul_conjTranspose_same (ofMatrix.symm B)).trace_nonneg

end CStarMatrix
