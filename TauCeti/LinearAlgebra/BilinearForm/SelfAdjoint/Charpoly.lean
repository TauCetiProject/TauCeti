/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.Polynomial.IsIntegral
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.Determinant.Skew

/-!
# Self-adjoint operators of a symplectic form have square characteristic polynomial

Let `ω` be a nondegenerate alternating bilinear form on a finite-dimensional vector space `V`
over a field `F`, and let `α` be an endomorphism of `V` such that the form `ω (α x) y` is again
alternating. When `2 ≠ 0` in `F` this says exactly that `α` is self-adjoint for `ω`,
`ω (α x) y = ω x (α y)`. Then the characteristic polynomial of `α` is the square of a monic
polynomial; in particular every eigenvalue of `α` has even multiplicity.

In a basis, with `Ω` the matrix of `ω` and `A` that of `α`, the matrix
`(X - A)ᵀ Ω = X Ω - Aᵀ Ω` over `F[X]` is skew-symmetric with zero diagonal, and its determinant
is `charpoly A · det Ω`. Over the fraction field of `F[X]` the determinant of a skew-symmetric
matrix with zero diagonal is a square
(`Matrix.isSquare_det_of_transpose_eq_neg_of_diag_eq_zero`), and so is `det Ω`. Hence
`charpoly A` is a square in the fraction field, and since `F[X]` is integrally closed it is the
square of a polynomial, which can be normalised to be monic.

In characteristic two self-adjointness alone does not suffice: for `ω` with matrix
`!![0, 1; -1, 0]` over `F₂(t)`, every `α` with matrix `!![a, b; c, a]` is self-adjoint, while its
characteristic polynomial `X ^ 2 + a ^ 2 + b c` is not a square when `b c = t`.

These matrices `A` with `Aᵀ Ω` alternating are the skew-Hamiltonian matrices of numerical linear
algebra. For abelian varieties the statement applies to an endomorphism that is symmetric for the
Rosati involution, acting on the symplectic rational Tate module.

## Main results

* `Matrix.exists_monic_charpoly_eq_sq_of_transpose_eq_neg`: if `Ω` is skew-symmetric with zero
  diagonal and invertible, and `Aᵀ * Ω` is skew-symmetric with zero diagonal, then
  `A.charpoly = Q ^ 2` for a monic `Q`.
* `LinearMap.BilinForm.IsAlt.exists_monic_charpoly_eq_sq`: the basis-free statement for an
  endomorphism `α` with `ω.compLeft α` alternating.
* `LinearMap.BilinForm.IsAlt.exists_monic_charpoly_eq_sq_of_isAdjointPair`: the same for a
  self-adjoint `α` when `2 ≠ 0`.
* `LinearMap.BilinForm.IsAlt.even_rootMultiplicity_charpoly`: every root of the characteristic
  polynomial has even multiplicity.

## References

* H. Faßbender, D. S. Mackey, N. Mackey, H. Xu, *Hamiltonian square roots of skew-Hamiltonian
  matrices*, Linear Algebra Appl. **287** (1999), 125–159.
* J. Caro, H. Pasten, *A Chabauty–Coleman bound for surfaces*, arXiv:2102.01055v2, Lemma 5.2
  and its proof, pp. 16–17.
-/

public section

open Polynomial

namespace Polynomial

/-- A monic polynomial over a field that is a square in a fraction field of the polynomial ring
is the square of a monic polynomial: the square root is integral over the integrally closed ring
`F[X]`, and its leading coefficient is `±1`. -/
private theorem Monic.exists_monic_eq_sq_of_isSquare_algebraMap {F K : Type*} [Field F] [Field K]
    [Algebra F[X] K] [IsFractionRing F[X] K] {P : F[X]} (hP : P.Monic)
    (h : IsSquare (algebraMap F[X] K P)) : ∃ Q : F[X], Q.Monic ∧ P = Q ^ 2 := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := F[X])
    two_pos ((sq r).trans hr.symm ▸ isIntegral_algebraMap)
  have hs2 : P = s ^ 2 := IsFractionRing.injective F[X] K (by rw [map_pow, hs, hr, sq])
  have hs0 : s ≠ 0 := by
    rintro rfl
    simpa [hs2] using hP.ne_zero
  have hlc : s.leadingCoeff ^ 2 = 1 := by rw [← leadingCoeff_pow, ← hs2, hP.leadingCoeff]
  refine ⟨s * C s.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hs0, ?_⟩
  rw [mul_pow, ← C_pow, inv_pow, hlc, inv_one, C_1, mul_one, hs2]

end Polynomial

namespace Matrix

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- **A skew-Hamiltonian matrix has square characteristic polynomial.** If `Ω` is an invertible
skew-symmetric matrix with zero diagonal, and `Aᵀ * Ω` is skew-symmetric with zero diagonal, then
the characteristic polynomial of `A` is the square of a monic polynomial. -/
theorem exists_monic_charpoly_eq_sq_of_transpose_eq_neg {Ω A : Matrix ι ι F}
    (hΩ : Ωᵀ = -Ω) (hΩd : ∀ i, Ω i i = 0) (hdet : Ω.det ≠ 0)
    (hA : (Aᵀ * Ω)ᵀ = -(Aᵀ * Ω)) (hAd : ∀ i, (Aᵀ * Ω) i i = 0) :
    ∃ Q : F[X], Q.Monic ∧ A.charpoly = Q ^ 2 := by
  let K := FractionRing F[X]
  -- The matrix `(X - A)ᵀ Ω = X Ω - Aᵀ Ω` over `F[X]` is skew-symmetric with zero diagonal.
  let M : Matrix ι ι F[X] := (charmatrix A)ᵀ * Ω.map C
  have hM (i j : ι) : M i j = X * C (Ω i j) - C ((Aᵀ * Ω) i j) := by
    have : M = (X : F[X]) • Ω.map C - (Aᵀ * Ω).map C := by
      simp only [M, charmatrix, RingHom.mapMatrix_apply, transpose_sub, sub_mul, Matrix.map_mul,
        transpose_map, scalar_apply, diagonal_transpose, smul_eq_diagonal_mul]
    rw [this, Matrix.sub_apply, Matrix.smul_apply, map_apply, map_apply, smul_eq_mul]
  have hΩji (i j : ι) : Ω j i = -Ω i j := by simpa using congrFun (congrFun hΩ i) j
  have hAji (i j : ι) : (Aᵀ * Ω) j i = -(Aᵀ * Ω) i j := by simpa using congrFun (congrFun hA i) j
  -- Its determinant is `charpoly A · det Ω`, a square over the fraction field `K`, as is `det Ω`.
  have hdetM : (M.map (algebraMap F[X] K)).det = algebraMap F[X] K (A.charpoly * C Ω.det) := by
    have : M.det = A.charpoly * C Ω.det := by
      rw [det_mul, det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rfl
    rw [← this]
    exact ((algebraMap F[X] K).map_det M).symm
  obtain ⟨r, hr⟩ : IsSquare (M.map (algebraMap F[X] K)).det := by
    refine isSquare_det_of_transpose_eq_neg_of_diag_eq_zero ?_ fun i ↦ ?_
    · ext i j
      simp only [transpose_apply, Matrix.neg_apply, map_apply, hM]
      rw [hΩji i j, hAji i j]
      simp only [mul_neg, map_sub, map_neg, map_mul]
      ring
    · simp [hM, hΩd, hAd]
  obtain ⟨e, he⟩ := isSquare_det_of_transpose_eq_neg_of_diag_eq_zero hΩ hΩd
  have he0 : algebraMap F[X] K (C e) ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective F[X] K), C_ne_zero]
    rintro rfl
    simp [he] at hdet
  refine A.charpoly_monic.exists_monic_eq_sq_of_isSquare_algebraMap (K := K)
    ⟨r / algebraMap F[X] K (C e), ?_⟩
  rw [div_mul_div_comm, ← hr, hdetM, he, C_mul, map_mul, map_mul, mul_div_assoc,
    div_self (mul_ne_zero he0 he0), mul_one]

end Matrix

namespace LinearMap.BilinForm

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {ω : LinearMap.BilinForm F V} {α : Module.End F V}

/-- **An endomorphism alternating for a symplectic form has square characteristic polynomial.**
If `ω` is a nondegenerate alternating form and `ω (α x) y` is again alternating, then the
characteristic polynomial of `α` is the square of a monic polynomial. -/
theorem IsAlt.exists_monic_charpoly_eq_sq (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
    (hα : (ω.compLeft α).IsAlt) : ∃ Q : F[X], Q.Monic ∧ α.charpoly = Q ^ 2 := by
  let b := Module.finBasis F V
  have hmat {B : LinearMap.BilinForm F V} (hB : B.IsAlt) :
      (toMatrix b B).transpose = -toMatrix b B ∧ ∀ i, toMatrix b B i i = 0 :=
    (Matrix.isAlt_toBilin'_iff _).1
      ((Matrix.isAlt_toBilin_iff b _).1 (by rwa [Matrix.toBilin_toMatrix]))
  obtain ⟨hΩ, hΩd⟩ := hmat hω
  obtain ⟨hA, hAd⟩ := hmat hα
  rw [toMatrix_compLeft] at hA hAd
  obtain ⟨Q, hQ, h⟩ := Matrix.exists_monic_charpoly_eq_sq_of_transpose_eq_neg hΩ hΩd
    ((nondegenerate_iff_det_ne_zero b).1 hnd) hA hAd
  exact ⟨Q, hQ, by rw [← LinearMap.charpoly_toMatrix α b, h]⟩

/-- **A self-adjoint endomorphism of a symplectic form has square characteristic polynomial**,
when `2 ≠ 0`: if `ω` is a nondegenerate alternating form and `ω (α x) y = ω x (α y)`, then the
characteristic polynomial of `α` is the square of a monic polynomial. -/
theorem IsAlt.exists_monic_charpoly_eq_sq_of_isAdjointPair (hω : ω.IsAlt)
    (hnd : ω.Nondegenerate) (h2 : (2 : F) ≠ 0) (hα : IsAdjointPair ω ω α α) :
    ∃ Q : F[X], Q.Monic ∧ α.charpoly = Q ^ 2 := by
  refine hω.exists_monic_charpoly_eq_sq hnd fun x ↦ ?_
  have h : 2 * ω (α x) x = 0 := by
    linear_combination hα x x - hω.neg_eq x (α x)
  exact (mul_eq_zero.1 h).resolve_left h2

/-- **The eigenvalues of an endomorphism alternating for a symplectic form have even
multiplicity**: if `ω` is a nondegenerate alternating form and `ω (α x) y` is again alternating,
then every root of the characteristic polynomial of `α` has even multiplicity. -/
theorem IsAlt.even_rootMultiplicity_charpoly (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
    (hα : (ω.compLeft α).IsAlt) (a : F) : Even (α.charpoly.rootMultiplicity a) := by
  obtain ⟨Q, -, h⟩ := hω.exists_monic_charpoly_eq_sq hnd hα
  have hQ : Q * Q ≠ 0 := by
    rw [← sq, ← h]
    exact α.charpoly_monic.ne_zero
  rw [h, sq, rootMultiplicity_mul hQ]
  exact ⟨_, rfl⟩

end LinearMap.BilinForm
