/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Multiplication

/-!
# Twisted Cartan embeddings of Weyl modules

Let `μ`, `μ'`, `ν` be Young diagrams with `ν.rowLen i = μ.rowLen i + μ'.rowLen i` for every `i`,
and let `mulMatrix R N h` be the multiplication matrix embedding the Weyl module of shape `ν` into
the tensor product of those of shapes `μ` and `μ'`. Composing `mulMatrix R N h` on the second
factor with a matrix `J : Matrix (BoundedSSYT M μ'') (BoundedSSYT N μ') R` yields the twisted
Cartan map `(1 ⊗ₖ J) * mulMatrix R N h` (motivated by taking `J` to be the complementary-minor
duality matrix for `GL_N`).

## Main results

* `TauCeti.DualWeylModule.one_kronecker_mul_mulMatrix_map`: base change of
  `(1 ⊗ₖ J) * mulMatrix R N h` along any ring homomorphism `φ : R →+* S`.
* `TauCeti.DualWeylModule.exists_mul_one_kronecker_mul_mulMatrix_eq_one`: if `J` has a left
  inverse `K` (`K * J = 1`), then `(1 ⊗ₖ J) * mulMatrix R N h` has a left inverse over `R`.
* `TauCeti.DualWeylModule.one_kronecker_mul_mulMatrix_mulVec_evalVector`: action of
  `(1 ⊗ₖ J) * mulMatrix R N h` on `evalVector ν hν y`.
* `TauCeti.DualWeylModule.schurMatrix_kronecker_schurMatrix_mul_one_kronecker_mul_mulMatrix`: if
  `schurMatrix μ'' g' * J = c • (J' * schurMatrix μ' z)`, then `schurMatrix μ z ⊗ₖ
  schurMatrix μ'' g'` intertwines `(1 ⊗ₖ J) * mulMatrix R N h` and
  `c • ((1 ⊗ₖ J') * mulMatrix R N' h * schurMatrix ν z)`.

## Attribution

Adapted and generalized from `New.GL.nonempty_mixedCartanEmbedding` in `grh/src/Lib/GLn/Dual.lean`
of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
revision `72fead1`.
-/

public section

open Matrix
open scoped Kronecker

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R] {N M n : ℕ} {μ μ' μ'' ν : YoungDiagram}
  {h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i}

/-- Base change of `(1 ⊗ₖ J) * mulMatrix R N h` along any ring homomorphism `φ : R →+* S`. -/
theorem one_kronecker_mul_mulMatrix_map [DecidableEq (BoundedSSYT N μ)]
    {S : Type*} [CommRing S] (φ : R →+* S)
    (J : Matrix (BoundedSSYT M μ'') (BoundedSSYT N μ') R) :
    (((1 : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R) ⊗ₖ J) * mulMatrix R N h).map φ =
      ((1 : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) S) ⊗ₖ J.map φ) * mulMatrix S N h := by
  rw [Matrix.map_mul, mulMatrix_map]
  congr 1
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite φ]

/-- If `K * J = 1`, then `(1 ⊗ₖ J) * mulMatrix R N h` has a left inverse over `R`. -/
theorem exists_mul_one_kronecker_mul_mulMatrix_eq_one [DecidableEq (BoundedSSYT N μ)]
    [DecidableEq (BoundedSSYT N μ')] [DecidableEq (BoundedSSYT N ν)]
    {J : Matrix (BoundedSSYT M μ'') (BoundedSSYT N μ') R}
    {K : Matrix (BoundedSSYT N μ') (BoundedSSYT M μ'') R}
    (hKJ : K * J = 1) :
    ∃ L : Matrix (BoundedSSYT N ν) (BoundedSSYT N μ × BoundedSSYT M μ'') R,
      L * (((1 : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R) ⊗ₖ J) * mulMatrix R N h) = 1 := by
  obtain ⟨P, hP⟩ := exists_mul_mulMatrix_eq_one (R := R) (N := N) h
  refine ⟨P * ((1 : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R) ⊗ₖ K), ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 ⊗ₖ K), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    hKJ, Matrix.one_kronecker_one, Matrix.one_mul, hP]

/-- Action of `(1 ⊗ₖ J) * mulMatrix R N h` on the evaluation vector `evalVector ν hν y`: it sends
`evalVector ν hν y` to the product of `evalVector μ _ y` in the first coordinate and
`J *ᵥ evalVector μ' _ y` in the second. -/
theorem one_kronecker_mul_mulMatrix_mulVec_evalVector [DecidableEq (BoundedSSYT N μ)]
    (hν : ν.colLen 0 ≤ n) (y : Matrix (Fin N) (Fin n) R)
    (J : Matrix (BoundedSSYT M μ'') (BoundedSSYT N μ') R) :
    (((1 : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R) ⊗ₖ J) * mulMatrix R N h) *ᵥ
        evalVector ν hν y =
      fun p ↦
        evalVector μ ((YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0).trans hν) y p.fst *
          (J *ᵥ evalVector μ'
            ((YoungDiagram.colLen_le_of_rowLen_eq_add_right h 0).trans hν) y) p.snd := by
  rw [← Matrix.mulVec_mulVec, mulMatrix_mulVec_evalVector]
  ext ⟨i₁, i₂⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  ring

/-- Intertwining property of `(1 ⊗ₖ J) * mulMatrix R N h`: if
`schurMatrix μ'' g' * J = c • (J' * schurMatrix μ' z)`, then
`(schurMatrix μ z ⊗ₖ schurMatrix μ'' g') * ((1 ⊗ₖ J) * mulMatrix R N h) =
c • (((1 ⊗ₖ J') * mulMatrix R N' h) * schurMatrix ν z)`. -/
theorem schurMatrix_kronecker_schurMatrix_mul_one_kronecker_mul_mulMatrix
    {N' M' : ℕ} [DecidableEq (BoundedSSYT N μ)] [DecidableEq (BoundedSSYT N' μ)]
    (z : Matrix (Fin N') (Fin N) R) (g' : Matrix (Fin M') (Fin M) R)
    {J : Matrix (BoundedSSYT M μ'') (BoundedSSYT N μ') R}
    {J' : Matrix (BoundedSSYT M' μ'') (BoundedSSYT N' μ') R} {c : R}
    (hJ : schurMatrix μ'' g' * J = c • (J' * schurMatrix μ' z)) :
    (schurMatrix μ z ⊗ₖ schurMatrix μ'' g') *
        (((1 : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R) ⊗ₖ J) * mulMatrix R N h) =
      c • ((((1 : Matrix (BoundedSSYT N' μ) (BoundedSSYT N' μ) R) ⊗ₖ J') *
        mulMatrix R N' h) * schurMatrix ν z) := by
  calc (schurMatrix μ z ⊗ₖ schurMatrix μ'' g') *
        (((1 : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R) ⊗ₖ J) * mulMatrix R N h)
    _ = ((schurMatrix μ z * (1 : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) R)) ⊗ₖ
        (schurMatrix μ'' g' * J)) * mulMatrix R N h := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]
    _ = c • (((1 : Matrix (BoundedSSYT N' μ) (BoundedSSYT N' μ) R) ⊗ₖ J') *
        ((schurMatrix μ z ⊗ₖ schurMatrix μ' z) * mulMatrix R N h)) := by
      rw [Matrix.mul_one, hJ, Matrix.kronecker_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    _ = c • ((((1 : Matrix (BoundedSSYT N' μ) (BoundedSSYT N' μ) R) ⊗ₖ J') *
        mulMatrix R N' h) * schurMatrix ν z) := by
      rw [schurMatrix_kronecker_schurMatrix_mul_mulMatrix, Matrix.mul_assoc]

end TauCeti.DualWeylModule
