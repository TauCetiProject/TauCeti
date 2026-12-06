/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Poly
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Multiplication.Basic
import TauCeti.Algebra.BigOperators.Ring.Finset

/-!
# Weight vectors of dual Weyl modules

Let `μ` be a Young diagram and `R` a commutative ring. The Schur matrix of a diagonal matrix
`Matrix.diagonal x` acts diagonally on the standard coordinate space `BoundedSSYT N μ → R`,
multiplying the `T`-th coordinate by `∏ a, x a ^ BoundedSSYT.weight T a`
(`TauCeti.DualWeylModule.schurMatrix_diagonal`). A vector `ζ : BoundedSSYT N μ → R` is a
*weight vector* of weight `w : Fin N → ℕ` if
`schurMatrix μ (Matrix.diagonal x) *ᵥ ζ = (∏ a, x a ^ w a) • ζ` for every `x : Fin N → R`.

## Main results

* `TauCeti.DualWeylModule.schurMatrix_diagonal_mulVec_eq_smul_iff` (combining
  `TauCeti.DualWeylModule.schurMatrix_diagonal_mulVec_eq_smul_of_support` and
  `TauCeti.DualWeylModule.weight_eq_of_schurMatrix_diagonal_mulVec_eq_smul`): over an additively
  torsion-free commutative ring, a vector has diagonal weight `w` if and only if every tableau in
  its support has weight `w`.
* `TauCeti.DualWeylModule.schurMatrix_mulVec_eq_smul_iff_gramPoly`: over an additively
  torsion-free commutative ring, `ζ` is an eigenvector of `schurMatrix μ z` with eigenvalue `c` if
  and only if `gramPoly R N μ hμ ζ` is an eigenvector of `mvPolynomialMulLeft zᵀ` with
  eigenvalue `c`.
* `TauCeti.DualWeylModule.weight_add_eq_of_mulMatrix_mulVec_ne_zero`: if `ν` has row lengths
  `μ.rowLen + μ'.rowLen` and `ζ` has weight `w`, then every pair `(T, T')` in the support of
  `mulMatrix R N h *ᵥ ζ` satisfies `BoundedSSYT.weight T a + BoundedSSYT.weight T' a = w a`.
* `TauCeti.DualWeylModule.le_weight_add_rowLen_of_mulMatrix_mulVec_ne_zero`: since each letter
  occurs at most `μ'.rowLen 0` times in any semistandard tableau of shape `μ'`, every pair
  `(T, T')` in the support of `mulMatrix R N h *ᵥ ζ` satisfies
  `w a ≤ BoundedSSYT.weight T a + μ'.rowLen 0`.

## Provenance

Adapted and generalized from `New.GL.schur_diagonal_mulVec_eq_smul_of_toPoly_eq`,
`New.GL.tableauWeight_add_eq_of_comulMatrix_mulVec_ne_zero`, and the weight lower bound in
`New.GL.exists_comulMatrix_mulVec_eq_vec` in `src/Lib/GLn/Branching/NormBound.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
revision `72fead1`, where these results were stated over `ℤ` for products of general linear
groups; here they are stated for `GL_N` in the standard bideterminant basis over any additively
torsion-free commutative ring.
-/

public section

namespace TauCeti

open Matrix Finset

open scoped Kronecker

namespace DualWeylModule

variable {R : Type*} [CommRing R] {N n : ℕ} {μ μ' ν : YoungDiagram}

/-- If every tableau `T` in the support of `ζ` has weight `w`, then `ζ` is a weight vector of
weight `w` for the diagonal Schur action. -/
theorem schurMatrix_diagonal_mulVec_eq_smul_of_support {ζ : BoundedSSYT N μ → R} {w : Fin N → ℕ}
    (hζ : ∀ T : BoundedSSYT N μ, ζ T ≠ 0 → ∀ a : Fin N, BoundedSSYT.weight T a = w a)
    (x : Fin N → R) :
    schurMatrix μ (diagonal x) *ᵥ ζ = (∏ a : Fin N, x a ^ w a) • ζ := by
  classical
  ext T
  rw [schurMatrix_diagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hT : ζ T = 0
  · simp [hT]
  · exact congrArg (· * ζ T) (Finset.prod_congr rfl fun a _ ↦ by rw [hζ T hT a])

/-- Over an additively torsion-free commutative ring, if `ζ` is a weight vector of weight `w` for
the diagonal Schur action, then every tableau `T` in the support of `ζ` has weight `w`. -/
theorem weight_eq_of_schurMatrix_diagonal_mulVec_eq_smul [IsAddTorsionFree R]
    {ζ : BoundedSSYT N μ → R} {w : Fin N → ℕ}
    (hζ : ∀ x : Fin N → R, schurMatrix μ (diagonal x) *ᵥ ζ = (∏ a : Fin N, x a ^ w a) • ζ)
    {T : BoundedSSYT N μ} (hT : ζ T ≠ 0) (a : Fin N) :
    BoundedSSYT.weight T a = w a := by
  classical
  refine Finset.eq_of_prod_pow_mul_eq hT (fun x ↦ ?_) a
  simpa only [schurMatrix_diagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using
    congrFun (hζ x) T

/-- Over an additively torsion-free commutative ring, a vector `ζ : BoundedSSYT N μ → R` is a
weight vector of weight `w` for the diagonal Schur action if and only if every tableau in its
support has weight `w`. -/
theorem schurMatrix_diagonal_mulVec_eq_smul_iff [IsAddTorsionFree R]
    {ζ : BoundedSSYT N μ → R} {w : Fin N → ℕ} :
    (∀ x : Fin N → R, schurMatrix μ (diagonal x) *ᵥ ζ = (∏ a : Fin N, x a ^ w a) • ζ) ↔
      ∀ T : BoundedSSYT N μ, ζ T ≠ 0 → ∀ a : Fin N, BoundedSSYT.weight T a = w a :=
  ⟨fun hζ _ hT a ↦ weight_eq_of_schurMatrix_diagonal_mulVec_eq_smul hζ hT a,
    schurMatrix_diagonal_mulVec_eq_smul_of_support⟩

/-- Over an additively torsion-free commutative ring, `ζ` is an eigenvector of `schurMatrix μ z`
with eigenvalue `c` if and only if `gramPoly R N μ hμ ζ` is an eigenvector of
`mvPolynomialMulLeft zᵀ` with eigenvalue `c`. -/
theorem schurMatrix_mulVec_eq_smul_iff_gramPoly [IsAddTorsionFree R] (hμ : μ.colLen 0 ≤ n)
    (z : Matrix (Fin N) (Fin N) R) (ζ : BoundedSSYT N μ → R) (c : R) :
    schurMatrix μ z *ᵥ ζ = c • ζ ↔
      mvPolynomialMulLeft zᵀ (gramPoly R N μ hμ ζ) = c • gramPoly R N μ hμ ζ :=
  ⟨fun h ↦ by rw [← gramPoly_schurMatrix_mulVec hμ z ζ, h, map_smul],
    fun h ↦ gramPoly_injective hμ (by rw [gramPoly_schurMatrix_mulVec hμ z ζ, h, map_smul])⟩

/-- Over an additively torsion-free commutative ring, if `ζ` is a weight vector of weight `w` for
`ν = μ + μ'` and `(mulMatrix R N h *ᵥ ζ) (T, T') ≠ 0`, then the weights of `T` and `T'` sum to
`w`. -/
theorem weight_add_eq_of_mulMatrix_mulVec_ne_zero [IsAddTorsionFree R]
    (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i)
    {ζ : BoundedSSYT N ν → R} {w : Fin N → ℕ}
    (hζ : ∀ x : Fin N → R, schurMatrix ν (diagonal x) *ᵥ ζ = (∏ a : Fin N, x a ^ w a) • ζ)
    {T : BoundedSSYT N μ} {T' : BoundedSSYT N μ'}
    (hT : (mulMatrix R N h *ᵥ ζ) (T, T') ≠ 0) (a : Fin N) :
    BoundedSSYT.weight T a + BoundedSSYT.weight T' a = w a := by
  classical
  refine Finset.eq_of_prod_pow_mul_eq
    (u := fun b ↦ BoundedSSYT.weight T b + BoundedSSYT.weight T' b) hT (fun x ↦ ?_) a
  have hcomm : ((schurMatrix μ (diagonal x) ⊗ₖ schurMatrix μ' (diagonal x)) *ᵥ
      (mulMatrix R N h *ᵥ ζ)) (T, T') =
      (mulMatrix R N h *ᵥ (schurMatrix ν (diagonal x) *ᵥ ζ)) (T, T') := by
    rw [mulVec_mulVec, mulVec_mulVec,
      schurMatrix_kronecker_schurMatrix_mul_mulMatrix h (diagonal x)]
  rw [hζ x] at hcomm
  simpa only [schurMatrix_diagonal, diagonal_kronecker_diagonal, mulVec_diagonal, mulVec_smul,
    Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib, ← pow_add] using hcomm

/-- Over an additively torsion-free commutative ring, if `ζ` is a weight vector of weight `w` for
`ν = μ + μ'` and `(mulMatrix R N h *ᵥ ζ) (T, T') ≠ 0`, then
`w a ≤ BoundedSSYT.weight T a + μ'.rowLen 0` for every letter `a`. -/
theorem le_weight_add_rowLen_of_mulMatrix_mulVec_ne_zero [IsAddTorsionFree R]
    (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i)
    {ζ : BoundedSSYT N ν → R} {w : Fin N → ℕ}
    (hζ : ∀ x : Fin N → R, schurMatrix ν (diagonal x) *ᵥ ζ = (∏ a : Fin N, x a ^ w a) • ζ)
    {T : BoundedSSYT N μ} {T' : BoundedSSYT N μ'}
    (hT : (mulMatrix R N h *ᵥ ζ) (T, T') ≠ 0) (a : Fin N) :
    w a ≤ BoundedSSYT.weight T a + μ'.rowLen 0 := by
  rw [← weight_add_eq_of_mulMatrix_mulVec_ne_zero h hζ hT a]
  exact Nat.add_le_add_left (BoundedSSYT.weight_le_rowLen_zero T' a) _

end DualWeylModule

end TauCeti
