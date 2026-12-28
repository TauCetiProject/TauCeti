/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Compensating matrices

Let `A₀` be a real positive definite matrix, `A` a real symmetric matrix and `B` a real positive
semidefinite matrix of the same size. In the energy method for a hyperbolic–parabolic system with
these coefficients, the dissipation `xᵀ B x` controls only the components of the state outside the
kernel of `B`. A *compensating matrix* is a matrix `K` with `K A₀` skew-symmetric and
`½ (K A + (K A)ᵀ) + B` positive definite: the coupling through `A` then controls the remaining
components.

`Matrix.PosDef.exists_compensatingMatrix` constructs such a `K` when no vector `φ ≠ 0` of the
kernel of `B` satisfies `A φ = μ A₀ φ` for a real `μ`. In coordinates in which `A₀` is the identity
and `A` is diagonal with entries `λᵢ`, the matrix `K` has the entries `2 Bᵢⱼ / (λᵢ - λⱼ)` for
`λᵢ ≠ λⱼ` and `0` otherwise, and `½ (K A + (K A)ᵀ) + B` is the part of `B` that is block diagonal
for the eigenspaces of `A`.

## References

* Y. Shizuta, S. Kawashima, *Systems of equations of hyperbolic–parabolic type with applications to
  the discrete Boltzmann equation*, Hokkaido Math. J. 14 (1985), 249–275.
-/

public section

open Matrix

namespace Matrix

variable {m : Type*} [Fintype m]

/-- The block diagonal part of a positive semidefinite matrix `B` is positive definite if `B` kills
no nonzero vector supported in a block. -/
private theorem PosSemidef.posDef_blockDiagonalPart {B : Matrix m m ℝ} (hB : B.PosSemidef)
    {lam : m → ℝ} (h : ∀ c : ℝ, ∀ x : m → ℝ, x ≠ 0 → (∀ i, lam i ≠ c → x i = 0) → B *ᵥ x ≠ 0) :
    (B.blockDiagonalPart lam).PosDef := by
  classical
  have hB' := hB.blockDiagonalPart lam
  refine .of_dotProduct_mulVec_pos hB'.isHermitian fun x hx ↦
    (hB'.dotProduct_mulVec_nonneg x).lt_of_ne' fun h0 ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  -- The restriction `D x` of `x` to the block of `i` is in the kernel of the block diagonal part.
  let D : Matrix m m ℝ := diagonal fun j ↦ if lam j = lam i then 1 else 0
  have hD (j : m) : (D *ᵥ x) j = if lam j = lam i then x j else 0 := by simp [D, mulVec_diagonal]
  have hBD : B.blockDiagonalPart lam * D = D * B.blockDiagonalPart lam := by
    ext j k
    simp only [D, mul_diagonal, diagonal_mul, blockDiagonalPart_apply]
    split_ifs <;> simp_all
  have hy : D *ᵥ x ⬝ᵥ B *ᵥ (D *ᵥ x) = D *ᵥ x ⬝ᵥ B.blockDiagonalPart lam *ᵥ (D *ᵥ x) := by
    generalize D *ᵥ x = y at hD
    simp only [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hj : lam j = lam i <;> by_cases hk : lam k = lam i <;> simp [hD, hj, hk]
  refine h (lam i) (D *ᵥ x) (Function.ne_iff.2 ⟨i, by simpa [hD] using hi⟩)
    (fun j hj ↦ by simp [hD, hj]) (hB.dotProduct_mulVec_zero_iff.1 ?_)
  rw [star_trivial, hy, mulVec_mulVec, hBD, ← mulVec_mulVec, hB'.dotProduct_mulVec_zero_iff.1 h0,
    mulVec_zero, dotProduct_zero]

/-- The compensating matrix in coordinates in which `A₀` is the identity and `A` is diagonal. -/
private theorem PosSemidef.exists_transpose_eq_neg_diagonal [DecidableEq m] {B : Matrix m m ℝ}
    (hB : B.PosSemidef) {lam : m → ℝ}
    (h : ∀ c : ℝ, ∀ x : m → ℝ, x ≠ 0 → (∀ i, lam i ≠ c → x i = 0) → B *ᵥ x ≠ 0) :
    ∃ S : Matrix m m ℝ, Sᵀ = -S ∧
      ((1 / 2 : ℝ) • (S * diagonal lam + (S * diagonal lam)ᵀ) + B).PosDef := by
  have hsymm (i j : m) : B i j = B j i := by simpa using (hB.isHermitian.apply i j).symm
  refine ⟨of fun i j ↦ if lam i = lam j then 0 else 2 * B i j / (lam i - lam j), ?_, ?_⟩
  · ext i j
    by_cases hij : lam i = lam j
    · simp [hij]
    · have h₁ : lam i - lam j ≠ 0 := sub_ne_zero.2 hij
      have h₂ : lam j - lam i ≠ 0 := sub_ne_zero.2 (Ne.symm hij)
      simp only [Matrix.transpose_apply, Matrix.neg_apply, of_apply, hij, Ne.symm hij, ↓reduceIte,
        hsymm j i]
      field_simp
      ring
  · convert hB.posDef_blockDiagonalPart h using 1
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, mul_diagonal, of_apply,
      smul_eq_mul, blockDiagonalPart_apply]
    by_cases hij : lam i = lam j
    · simp [hij]
    · have h₁ : lam i - lam j ≠ 0 := sub_ne_zero.2 hij
      have h₂ : lam j - lam i ≠ 0 := sub_ne_zero.2 (Ne.symm hij)
      simp only [hij, Ne.symm hij, ↓reduceIte, hsymm j i]
      field_simp
      ring

/-- **Existence of a compensating matrix.** Let `A₀` be positive definite, `A` symmetric and `B`
positive semidefinite, and suppose that no `φ ≠ 0` in the kernel of `B` satisfies `A φ = μ A₀ φ`
for a real `μ`. Then there is a matrix `K` such that `K A₀` is skew-symmetric and
`½ (K A + (K A)ᵀ) + B` is positive definite. -/
theorem PosDef.exists_compensatingMatrix {A₀ A B : Matrix m m ℝ} (hA₀ : A₀.PosDef) (hA : A.IsSymm)
    (hB : B.PosSemidef) (h : ∀ φ : m → ℝ, φ ≠ 0 → B *ᵥ φ = 0 → ∀ μ : ℝ, A *ᵥ φ ≠ μ • A₀ *ᵥ φ) :
    ∃ K : Matrix m m ℝ, (K * A₀)ᵀ = -(K * A₀) ∧
      ((1 / 2 : ℝ) • (K * A + (K * A)ᵀ) + B).PosDef := by
  classical
  obtain ⟨P, lam, hP₀, hP⟩ :=
    hA₀.exists_simultaneous_diagonal_real (isHermitian_iff_isSymm.2 hA)
  set Q : Matrix m m ℝ := (P : Matrix m m ℝ)
  set R : Matrix m m ℝ := ((P⁻¹ : GL m ℝ) : Matrix m m ℝ)
  have hQR : Q * R = 1 := P.mul_inv
  have hRQ : R * Q = 1 := P.inv_mul
  have hQRt : Qᵀ * Rᵀ = 1 := by rw [← transpose_mul, hRQ, transpose_one]
  have hRQt : Rᵀ * Qᵀ = 1 := by rw [← transpose_mul, hQR, transpose_one]
  have hinj : Function.Injective (Qᵀ *ᵥ ·) := fun u v huv ↦ by
    simpa [mulVec_mulVec, hRQt] using congrArg (Rᵀ *ᵥ ·) huv
  have hB' : (Qᵀ * B * Q).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hB.conjTranspose_mul_mul_same Q
  obtain ⟨S, hS, hSB⟩ := hB'.exists_transpose_eq_neg_diagonal (lam := lam) fun c x hx hxc h0 ↦ by
    -- A vector supported in a level set of `lam` gives a solution of `A φ = c A₀ φ`.
    refine h (Q *ᵥ x) (fun h0' ↦ hx ?_) (hinj ?_) c (hinj ?_)
    · simpa [mulVec_mulVec, hRQ] using congrArg (R *ᵥ ·) h0'
    · simpa [mulVec_mulVec, Matrix.mul_assoc] using h0
    · have hdiag : diagonal lam *ᵥ x = c • x := by
        ext i
        by_cases hi : lam i = c
        · simp [mulVec_diagonal, hi]
        · simp [mulVec_diagonal, hxc i hi]
      simp only [mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc, hP, hP₀, hdiag, one_mulVec]
  have hA₀' : Qᵀ * A₀ = R := by
    rw [← mul_one (Qᵀ * A₀), ← hQR, ← Matrix.mul_assoc, hP₀, Matrix.one_mul]
  refine ⟨Rᵀ * S * Qᵀ, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hA₀', transpose_mul, transpose_mul, transpose_transpose, hS]
    simp [Matrix.mul_assoc]
  · rw [← P.isUnit.posDef_star_left_conjugate_iff, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
    have hKA : Qᵀ * (Rᵀ * S * Qᵀ * A) * Q = S * diagonal lam := by
      rw [← hP]
      simp only [← Matrix.mul_assoc, hQRt, Matrix.one_mul]
    have hKAt : Qᵀ * (Rᵀ * S * Qᵀ * A)ᵀ * Q = (S * diagonal lam)ᵀ := by
      rw [← hKA]
      simp [transpose_mul, Matrix.mul_assoc]
    convert hSB using 1
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, hKA, hKAt]

end Matrix
