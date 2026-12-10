/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic

/-!
# The quotient formula for Schur complements

For a square matrix `M` on `m ⊕ n` over a commutative ring, `Matrix.schurCompl M` is the Schur
complement `M₂₂ - M₂₁ M₁₁⁻¹ M₁₂` of the leading block `M₁₁`, with Mathlib's matrix inverse. When
`det M₁₁` is not a unit, this inverse is `0` and the value is the trailing block `M₂₂`.

Let `M` be a matrix on `(l ⊕ m) ⊕ n`, let `E` be its leading block on `l ⊕ m` and `K` the leading
block of `E` on `l`. If `det K` and `det E` are units, the quotient formula (the
Crabtree-Haynsworth quotient property) says `(M / K) / (E / K) = M / E`. Here `M / K` is taken
after the index type is reassociated to `l ⊕ (m ⊕ n)`, and the leading block of `M / K` on `m` is
`E / K`. The proof writes the blocks of `M` explicitly and expands `E⁻¹` with the block-inverse
formula `Matrix.inv_fromBlocks₁₁_eq`.

## Main definitions

* `Matrix.schurCompl`: the Schur complement of the leading block of a matrix on `m ⊕ n`.

## Main statements

* `Matrix.schurCompl_fromBlocks`: `schurCompl (fromBlocks A B C D) = D - C * A⁻¹ * B`.
* `Matrix.det_eq_det_toBlocks₁₁_mul_det_schurCompl`: if `det M₁₁` is a unit, then
  `det M = det M₁₁ * det (schurCompl M)`.
* `Matrix.isUnit_det_schurCompl`: if `det M₁₁` and `det M` are units, so is
  `det (schurCompl M)`.
* `Matrix.schurCompl_schurCompl`: the quotient formula `(M / K) / (E / K) = M / E`.

## References

* R. A. Brualdi, H. Schneider, *Determinantal identities: Gauss, Schur, Cauchy, Sylvester,
  Kronecker, Jacobi, Binet, Laplace, Muir, and Cayley*, Linear Algebra Appl. 52/53 (1983),
  769-791, (19) p. 776.
-/

public section

namespace Matrix

section Defs

variable {m n R : Type*} [Fintype m] [DecidableEq m] [CommRing R]

/-- The Schur complement `M₂₂ - M₂₁ M₁₁⁻¹ M₁₂` of the leading block `M₁₁` of a matrix `M` on
`m ⊕ n`. Mathlib's inverse of a matrix whose determinant is not a unit is `0`, and then the value
is the trailing block `M₂₂`. -/
noncomputable def schurCompl (M : Matrix (m ⊕ n) (m ⊕ n) R) : Matrix n n R :=
  M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂

/-- The Schur complement of the block matrix `[[A, B], [C, D]]` is `D - C A⁻¹ B`. -/
@[simp]
theorem schurCompl_fromBlocks (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) : schurCompl (fromBlocks A B C D) = D - C * A⁻¹ * B := by
  simp [schurCompl]

variable [Fintype n] [DecidableEq n]

/-- **Schur's determinant formula.** If `det M₁₁` is a unit, then
`det M = det M₁₁ * det (schurCompl M)`. -/
theorem det_eq_det_toBlocks₁₁_mul_det_schurCompl {M : Matrix (m ⊕ n) (m ⊕ n) R}
    (h : IsUnit M.toBlocks₁₁.det) : M.det = M.toBlocks₁₁.det * (schurCompl M).det := by
  let := M.toBlocks₁₁.invertibleOfIsUnitDet h
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [det_fromBlocks₁₁, schurCompl, invOf_eq_nonsing_inv]

/-- If `det M₁₁` and `det M` are units, then so is the determinant of the Schur complement
`schurCompl M`. -/
theorem isUnit_det_schurCompl {M : Matrix (m ⊕ n) (m ⊕ n) R} (h₁₁ : IsUnit M.toBlocks₁₁.det)
    (h : IsUnit M.det) : IsUnit (schurCompl M).det := by
  rw [det_eq_det_toBlocks₁₁_mul_det_schurCompl h₁₁] at h
  exact isUnit_of_mul_isUnit_right h

end Defs

section Quotient

variable {l m n R : Type*} [Fintype l] [Fintype m] [DecidableEq l] [DecidableEq m] [CommRing R]

/-- The quotient formula for a matrix given by its nine blocks. -/
private theorem schurCompl_schurCompl_fromBlocks (K : Matrix l l R) (F₁ : Matrix l m R)
    (G₁ : Matrix m l R) (N : Matrix m m R) (Fₗ : Matrix l n R) (Fₘ : Matrix m n R)
    (Gₗ : Matrix n l R) (Gₘ : Matrix n m R) (H : Matrix n n R) (hK : IsUnit K.det)
    (hE : IsUnit (fromBlocks K F₁ G₁ N).det) :
    schurCompl (schurCompl (fromBlocks K (fromCols F₁ Fₗ) (fromRows G₁ Gₗ)
      (fromBlocks N Fₘ Gₘ H))) =
      schurCompl (fromBlocks (fromBlocks K F₁ G₁ N) (fromRows Fₗ Fₘ) (fromCols Gₗ Gₘ) H) := by
  have hMK : schurCompl (fromBlocks K (fromCols F₁ Fₗ) (fromRows G₁ Gₗ)
      (fromBlocks N Fₘ Gₘ H)) = fromBlocks (N - G₁ * K⁻¹ * F₁) (Fₘ - G₁ * K⁻¹ * Fₗ)
        (Gₘ - Gₗ * K⁻¹ * F₁) (H - Gₗ * K⁻¹ * Fₗ) := by
    rw [schurCompl_fromBlocks, fromRows_mul, fromRows_mul_fromCols]
    ext (_ | _) (_ | _) <;> simp
  rw [hMK, schurCompl_fromBlocks, schurCompl_fromBlocks, inv_fromBlocks₁₁_eq hE hK,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  generalize K⁻¹ = P
  generalize (N - G₁ * P * F₁)⁻¹ = Q
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc]
  abel

/-- **The quotient formula** (Crabtree-Haynsworth). Let `M` be a matrix on `(l ⊕ m) ⊕ n` with
leading block `E` on `l ⊕ m`, and let `K` be the leading block of `E` on `l`. If `det K` and
`det E` are units, then the Schur complement of `E` in `M` is the Schur complement of `E / K` in
`M / K`. Here `M / K` is taken after the index type is reassociated to `l ⊕ (m ⊕ n)`, and its
leading block on `m` is `E / K`. -/
theorem schurCompl_schurCompl (M : Matrix ((l ⊕ m) ⊕ n) ((l ⊕ m) ⊕ n) R)
    (hK : IsUnit M.toBlocks₁₁.toBlocks₁₁.det) (hE : IsUnit M.toBlocks₁₁.det) :
    schurCompl (schurCompl (M.submatrix (Equiv.sumAssoc l m n).symm
      (Equiv.sumAssoc l m n).symm)) = schurCompl M := by
  obtain ⟨K, F₁, G₁, N, Fₗ, Fₘ, Gₗ, Gₘ, H, rfl⟩ : ∃ K F₁ G₁ N Fₗ Fₘ Gₗ Gₘ H,
      M = fromBlocks (fromBlocks K F₁ G₁ N) (fromRows Fₗ Fₘ) (fromCols Gₗ Gₘ) H :=
    ⟨M.toBlocks₁₁.toBlocks₁₁, M.toBlocks₁₁.toBlocks₁₂, M.toBlocks₁₁.toBlocks₂₁,
      M.toBlocks₁₁.toBlocks₂₂, M.toBlocks₁₂.toRows₁, M.toBlocks₁₂.toRows₂, M.toBlocks₂₁.toCols₁,
      M.toBlocks₂₁.toCols₂, M.toBlocks₂₂, by
        rw [fromBlocks_toBlocks, fromRows_toRows, fromCols_toCols, fromBlocks_toBlocks]⟩
  simp only [toBlocks_fromBlocks₁₁] at hK hE
  rw [fromBlocks_fromBlocks_submatrix_sumAssoc_symm]
  exact schurCompl_schurCompl_fromBlocks K F₁ G₁ N Fₗ Fₘ Gₗ Gₘ H hK hE

end Quotient

end Matrix
