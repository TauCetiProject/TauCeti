/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.CartanCompanion
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Word.Basic
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic

/-!
# Reaching a finite-type Cartan companion within a mutation class

Whether some matrix in the mutation class of a square integer matrix `B` has a finite-type Cartan
companion depends only on the mutation class of `B` up to simultaneous relabelling.

## Main results

* `TauCeti.exists_isFiniteType_cartanCompanion_matrixMutationWord_matrixMutationWord_iff` and
  `TauCeti.exists_isFiniteType_cartanCompanion_matrixMutationWord_submatrix_iff`: reaching a
  finite-type Cartan companion is invariant under mutation and simultaneous relabelling.
-/

public section

open Matrix

namespace TauCeti

section FiniteTypeMutationClass

variable {K K₁ K₂ : Type*} [DecidableEq K] [DecidableEq K₁] [DecidableEq K₂]

/-- Some matrix in the mutation class of a mutation of `B` has a finite-type Cartan companion iff
some matrix in the mutation class of `B` has one. -/
theorem exists_isFiniteType_cartanCompanion_matrixMutationWord_matrixMutationWord_iff
    (B : Matrix K K ℤ) (u : List K) :
    (∃ w : List K, IsFiniteType (matrixMutationWord (Function.Embedding.refl K)
        (matrixMutationWord (Function.Embedding.refl K) B u) w).cartanCompanion) ↔
      ∃ w : List K, IsFiniteType
        (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨u ++ w, by rwa [matrixMutationWord_append]⟩, fun ⟨w, hw⟩ ↦
    ⟨u.reverse ++ w, ?_⟩⟩
  rwa [matrixMutationWord_append, matrixMutationWord_matrixMutationWord_reverse]

/-- Some matrix in the mutation class of a simultaneous relabelling of `B` has a finite-type Cartan
companion iff some matrix in the mutation class of `B` has one. -/
theorem exists_isFiniteType_cartanCompanion_matrixMutationWord_submatrix_iff (e : K₁ ≃ K₂)
    (B : Matrix K₂ K₂ ℤ) :
    (∃ w : List K₁, IsFiniteType
        (matrixMutationWord (Function.Embedding.refl K₁) (B.submatrix e e) w).cartanCompanion) ↔
      ∃ w : List K₂, IsFiniteType
        (matrixMutationWord (Function.Embedding.refl K₂) B w).cartanCompanion := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w.map e, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w.map e.symm, ?_⟩⟩
  · rw [matrixMutationWord_refl_submatrix_equiv, cartanCompanion_submatrix _ e.injective] at hw
    simpa [Matrix.submatrix_submatrix, Equiv.self_comp_symm] using hw.submatrix e.symm.injective
  · rw [matrixMutationWord_refl_submatrix_equiv_map_symm, cartanCompanion_submatrix _ e.injective]
    exact hw.submatrix e.injective

end FiniteTypeMutationClass

end TauCeti
