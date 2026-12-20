/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Block matrices of endomorphisms

Let `e` be a finite basis of a module `M` indexed by a sum `n ⊕ o`. An endomorphism `f` of `M`
has the block matrix `[[A, B], [C, D]]` in `e` exactly when it sends each `e (inl k)` to the
combination of the `e (inl i)` with coefficients the column `k` of `A` plus the combination of the
`e (inr i)` with coefficients the column `k` of `C`, and each `e (inr k)` likewise through the
columns of `B` and `D` (`LinearMap.toMatrix_eq_fromBlocks_iff`). This computes the matrix of a map
given by its values on the two halves of a basis, such as a unipotent map on a symplectic basis.
-/

public section

open Matrix

namespace LinearMap

variable {R M n o : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Fintype n]
  [Fintype o] [DecidableEq n] [DecidableEq o]

/-- An endomorphism has the block matrix `[[A, B], [C, D]]` in a basis indexed by `n ⊕ o` exactly
when its values on the two halves of the basis are given by the columns of the blocks. -/
theorem toMatrix_eq_fromBlocks_iff (e : Module.Basis (n ⊕ o) R M) (f : M →ₗ[R] M)
    (A : Matrix n n R) (B : Matrix n o R) (C : Matrix o n R) (D : Matrix o o R) :
    toMatrix e e f = fromBlocks A B C D ↔
      (∀ k, f (e (.inl k)) = ∑ i, A i k • e (.inl i) + ∑ i, C i k • e (.inr i)) ∧
        ∀ k, f (e (.inr k)) = ∑ i, B i k • e (.inl i) + ∑ i, D i k • e (.inr i) := by
  -- Both sides say that `f` agrees with `toLin e e (fromBlocks A B C D)` on the basis.
  rw [← toMatrix_toLin e e (fromBlocks A B C D), (toMatrix e e).injective.eq_iff,
    show f = toLin e e (fromBlocks A B C D) ↔
      ∀ x, f (e x) = toLin e e (fromBlocks A B C D) (e x) from ⟨fun h _ ↦ h ▸ rfl, e.ext⟩,
    Sum.forall]
  simp only [Matrix.toLin_self, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂]

end LinearMap
