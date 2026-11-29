/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar
public import Mathlib.Data.Matrix.Block

/-!
# Adelic matrices orthonormal at the infinite places and integral at the finite places

Let `E` be a CM field with infinite adeles `E_∞` and finite adeles `𝔸_f`, and write an adelic
matrix by its archimedean and finite components `M = (M_∞, M_f)`. The matrix `M` is
**orthonormal and integral** (`TauCeti.IsOrthoIntegral`) if `M_∞ᴴ M_∞ = 1` and every entry of
`M_f` lies in the integral finite adeles `Ô`. Since conjugation acts on `E_∞` place by place,
the first condition says that at every infinite place `w` the columns of `M_w` are orthonormal
for the standard positive definite hermitian form on `E_w^n`.

The property is stable under products (`TauCeti.IsOrthoIntegral.mul`), block sums
(`TauCeti.IsOrthoIntegral.fromBlocks`), reindexing the rows along a bijection and choosing distinct
columns (`TauCeti.IsOrthoIntegral.submatrix`), and holds for the identity
(`TauCeti.IsOrthoIntegral.one`). It is the condition that the adelic frames of a splitting be
*base-adapted* (`TauCeti.IsotropicSplitting.IsBaseAdapted`).

## Attribution

The predicate and its closure properties follow `New.Exchange.IsOrthoIntegral` and the lemmas in
its namespace in `src/Lib/Weil/MixedModel/IsotropicSplitting.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), where the
infinite places are evaluated one at a time; the formalization here is independent of that code.
-/

public section

open IsDedekindDomain Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {l m n o : Type*} [Fintype m] [DecidableEq n] [DecidableEq o]

/-- An adelic matrix `M = (M_∞, M_f)` is **orthonormal and integral** if `M_∞ᴴ M_∞ = 1`, that is
its columns are orthonormal for the standard positive definite hermitian form at every infinite
place, and every entry of `M_f` lies in the integral finite adeles `Ô`. -/
structure IsOrthoIntegral (M : Matrix m n (InfiniteAdeleRing E) × Matrix m n 𝔸ᶠ[E]) : Prop where
  /-- At the infinite places the columns are orthonormal: `M_∞ᴴ M_∞ = 1`. -/
  conjTranspose_mul_self : M.1ᴴ * M.1 = 1
  /-- At the finite places the entries are integral. -/
  mem_integralAdeles (i : m) (j : n) : M.2 i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E

namespace IsOrthoIntegral

/-- The identity adelic matrix is orthonormal and integral. -/
theorem one [Fintype n] :
    IsOrthoIntegral ((1, 1) : Matrix n n (InfiniteAdeleRing E) × Matrix n n 𝔸ᶠ[E]) where
  conjTranspose_mul_self := by rw [conjTranspose_one, Matrix.one_mul]
  mem_integralAdeles i j := by
    dsimp only
    rw [Matrix.one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]

/-- **Products**: the product of two orthonormal and integral adelic matrices is orthonormal and
integral. -/
theorem mul [Fintype n] {M : Matrix m n (InfiniteAdeleRing E) × Matrix m n 𝔸ᶠ[E]}
    {N : Matrix n o (InfiniteAdeleRing E) × Matrix n o 𝔸ᶠ[E]} (hM : IsOrthoIntegral M)
    (hN : IsOrthoIntegral N) : IsOrthoIntegral (M.1 * N.1, M.2 * N.2) where
  conjTranspose_mul_self := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc M.1ᴴ, hM.conjTranspose_mul_self,
      Matrix.one_mul, hN.conjTranspose_mul_self]
  mem_integralAdeles i j := by
    dsimp only
    rw [Matrix.mul_apply]
    exact sum_mem fun k _ ↦ mul_mem (hM.mem_integralAdeles i k) (hN.mem_integralAdeles k j)

/-- **Block sums**: the block-diagonal sum of two orthonormal and integral adelic matrices is
orthonormal and integral. -/
theorem fromBlocks {l' o' : Type*} [Fintype l'] [DecidableEq o']
    {M : Matrix m n (InfiniteAdeleRing E) × Matrix m n 𝔸ᶠ[E]}
    {N : Matrix l' o' (InfiniteAdeleRing E) × Matrix l' o' 𝔸ᶠ[E]} (hM : IsOrthoIntegral M)
    (hN : IsOrthoIntegral N) :
    IsOrthoIntegral (Matrix.fromBlocks M.1 0 0 N.1, Matrix.fromBlocks M.2 0 0 N.2) where
  conjTranspose_mul_self := by
    classical
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, hM.conjTranspose_mul_self,
      hN.conjTranspose_mul_self]
    simp
  mem_integralAdeles
    | .inl i, .inl j => hM.mem_integralAdeles i j
    | .inl _, .inr _ => zero_mem _
    | .inr _, .inl _ => zero_mem _
    | .inr i, .inr j => hN.mem_integralAdeles i j

/-- **Reindexing and choosing columns**: reindexing the rows of an orthonormal and integral adelic
matrix along a bijection and choosing distinct columns gives an orthonormal and integral adelic
matrix. -/
theorem submatrix [Fintype l]
    {M : Matrix m n (InfiniteAdeleRing E) × Matrix m n 𝔸ᶠ[E]} (hM : IsOrthoIntegral M)
    (e : l ≃ m) {f : o → n} (hf : Function.Injective f) :
    IsOrthoIntegral (M.1.submatrix e f, M.2.submatrix e f) where
  conjTranspose_mul_self := by
    dsimp only
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ f e f e.bijective, hM.conjTranspose_mul_self,
      submatrix_one f hf]
  mem_integralAdeles i j := hM.mem_integralAdeles (e i) (f j)

end IsOrthoIntegral

end TauCeti
