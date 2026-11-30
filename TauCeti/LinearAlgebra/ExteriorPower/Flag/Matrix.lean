/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.ExteriorPower.Flag.Basic
import Mathlib.LinearAlgebra.Basis.Flag

/-!
# Flag stabilizers and upper-triangular matrices

This file connects the stabilizer of an exterior flag line in `FlagSpace k M d` with upper
triangularity in the underlying basis `b : Module.Basis (Fin d) k M`.

## Main results

* `Module.Basis.exteriorFlagMap_mem_span_iff_isUpperTriangular_toMatrix`: a linear automorphism
  preserves the line spanned by `exteriorFlagVector k d b` if and only if its matrix in `b` is
  upper triangular.
-/

public section

namespace Module.Basis

open TauCeti.exteriorPower

universe u v

variable {k : Type u} {M : Type v} [Field k] [AddCommGroup M] [Module k M]

/-- A linear automorphism `f : M ≃ₗ[k] M` whose induced map on `FlagSpace k M d` preserves the
line spanned by `exteriorFlagVector k d b` has upper-triangular matrix in `b`, and conversely. -/
theorem exteriorFlagMap_mem_span_iff_isUpperTriangular_toMatrix {d : ℕ}
    (b : Module.Basis (Fin d) k M) (f : M ≃ₗ[k] M) :
    exteriorFlagMap d f.toLinearMap (exteriorFlagVector k d b) ∈ k ∙ exteriorFlagVector k d b ↔
      (LinearMap.toMatrix b b f.toLinearMap).IsUpperTriangular := by
  have hfb : LinearIndependent k (f.toLinearMap ∘ b) :=
    b.linearIndependent.map' f.toLinearMap f.ker
  have hflag (j : Fin d) :
      Submodule.span k (Set.range (b ∘ Fin.castLE j.isLt)) = b.flag j.succ := by
    rw [Module.Basis.flag, Set.range_comp, Fin.range_castLE]
    simp [Fin.lt_def]
  rw [exteriorFlagMap_exteriorFlagVector,
    exteriorFlagVector_mem_span_singleton_iff hfb b.linearIndependent]
  simp only [Function.comp_apply, LinearEquiv.coe_coe, hflag, b.mem_flag_iff_repr_eq_zero]
  refine ⟨fun h i j hji ↦ by
      simpa [LinearMap.toMatrix_apply] using h j i (Fin.le_def.mpr (Nat.succ_le_of_lt hji)),
    fun h j i hi ↦ by
      simpa [LinearMap.toMatrix_apply] using h (Fin.lt_def.mpr (Nat.lt_of_succ_le hi))⟩

end Module.Basis
