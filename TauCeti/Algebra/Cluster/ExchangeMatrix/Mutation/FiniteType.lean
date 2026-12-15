/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.CartanCompanion
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Word.Basic
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic

import TauCeti.Algebra.Cluster.ExchangeMatrix.Diagram.Orientation
import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation.Class

/-!
# Reaching a finite-type Cartan companion within a mutation class

Whether some matrix in the mutation class of a square integer matrix `B` has a finite-type Cartan
companion depends only on the mutation class of `B` up to simultaneous relabelling. Conversely, a
finite-type Cartan companion determines the mutation class up to simultaneous relabelling: two
skew-symmetrizable matrices whose Cartan companions agree after a relabelling and are of finite
type are related by mutation and that relabelling.

## Main results

* `TauCeti.exists_isFiniteType_cartanCompanion_matrixMutationWord_matrixMutationWord_iff` and
  `TauCeti.exists_isFiniteType_cartanCompanion_matrixMutationWord_submatrix_iff`: reaching a
  finite-type Cartan companion is invariant under mutation and simultaneous relabelling.
* `TauCeti.exists_matrixMutationWord_submatrix_eq_of_cartanCompanion_eq`: skew-symmetrizable
  matrices with equal finite-type Cartan companions up to relabelling are related by mutation and
  that relabelling.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §9.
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
  rw [← Set.exists_range_iff (p := fun M : Matrix K K ℤ ↦ IsFiniteType M.cartanCompanion),
    range_matrixMutationWord_matrixMutationWord, Set.exists_range_iff]

/-- Some matrix in the mutation class of a simultaneous relabelling of `B` has a finite-type Cartan
companion iff some matrix in the mutation class of `B` has one. -/
theorem exists_isFiniteType_cartanCompanion_matrixMutationWord_submatrix_iff (e : K₁ ≃ K₂)
    (B : Matrix K₂ K₂ ℤ) :
    (∃ w : List K₁, IsFiniteType
        (matrixMutationWord (Function.Embedding.refl K₁) (B.submatrix e e) w).cartanCompanion) ↔
      ∃ w : List K₂, IsFiniteType
        (matrixMutationWord (Function.Embedding.refl K₂) B w).cartanCompanion := by
  rw [← Set.exists_range_iff (p := fun M : Matrix K₁ K₁ ℤ ↦ IsFiniteType M.cartanCompanion),
    range_matrixMutationWord_refl_submatrix_equiv, Set.exists_mem_image, Set.exists_range_iff]
  refine exists_congr fun w ↦ ?_
  rw [cartanCompanion_submatrix _ e.injective]
  constructor
  · intro h
    simpa [Matrix.submatrix_submatrix, Equiv.self_comp_symm] using h.submatrix e.symm.injective
  · exact fun h ↦ h.submatrix e.injective

/-- **A finite-type Cartan companion determines the relabelled mutation class of skew-symmetrizable
matrices.** If `B₁` and `B₂` are skew-symmetrizable, and the Cartan companion of `B₁` is of finite
type and equals the Cartan companion of `B₂` after the simultaneous relabelling `e`, then `B₁` is
the relabelling along `e` of a mutation of `B₂`. -/
theorem exists_matrixMutationWord_submatrix_eq_of_cartanCompanion_eq {B₁ : Matrix K₁ K₁ ℤ}
    {B₂ : Matrix K₂ K₂ ℤ} {s₁ : K₁ → ℤ} {s₂ : K₂ → ℤ} (h₁ : B₁.IsSkewSymmetrizer s₁)
    (h₂ : B₂.IsSkewSymmetrizer s₂) (e : K₁ ≃ K₂)
    (hcomp : B₁.cartanCompanion = B₂.cartanCompanion.submatrix e e)
    (hft : IsFiniteType B₁.cartanCompanion) :
    ∃ w : List K₂, B₁ = (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).submatrix e e := by
  have := hft.finite
  obtain ⟨u, -, hu⟩ := Matrix.IsSkewSymmetrizer.exists_matrixMutationWord_eq_of_isFiniteType h₁
    (h₂.submatrix e) (hcomp.trans (cartanCompanion_submatrix _ e.injective).symm) hft
  refine ⟨u.reverse.map e, ?_⟩
  rw [← matrixMutationWord_refl_submatrix_equiv, ← hu,
    matrixMutationWord_matrixMutationWord_reverse]

end FiniteTypeMutationClass

end TauCeti
