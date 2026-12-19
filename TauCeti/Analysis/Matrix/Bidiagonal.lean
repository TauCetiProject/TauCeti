/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.LinearAlgebra.Matrix.Hessenberg.Basic

import TauCeti.Analysis.Matrix.SingularValues

/-!
# Upper bidiagonal matrices and their singular values

A rectangular matrix `B` is *upper bidiagonal* when its nonzero entries lie on the diagonal and
the first superdiagonal. This is the form to which Golub–Kahan bidiagonalization reduces a matrix
by unitary transformations `Pᴴ A Q` on both sides, as the first stage of the computation of its
singular values.

For an `m × n` upper bidiagonal matrix `B` with `n ≤ m`, the rows from `n` on vanish, so `B` is
the square upper bidiagonal block `J` of its first `n` rows stacked on a zero block. Then
`Jᴴ J = Bᴴ B`, and `Jᴴ J` is tridiagonal, since the product `Bᴴ C` of two upper bidiagonal
matrices is tridiagonal. If `B = Pᴴ A Q` with `P`, `Q` unitary, then `Jᴴ J = Qᴴ (Aᴴ A) Q`, and `J`
has the singular values of `A`, because singular values depend only on the Gram matrix and are
invariant under unitary factors.

## Main definitions

* `Matrix.IsUpperBidiagonal B`: the entry `B i j` vanishes unless `j = i` or `j = i + 1`.

## Main results

* `Matrix.isUpperBidiagonal_iff`: the entries below the diagonal and above the first
  superdiagonal vanish.
* `Matrix.IsUpperBidiagonal.isTridiagonal_conjTranspose_mul`: `Bᴴ * C` is tridiagonal for upper
  bidiagonal `B` and `C`.
* `Matrix.IsUpperBidiagonal.spec`: if `Pᴴ A Q` is upper bidiagonal for unitary `P`, `Q` and
  `n ≤ m`, its top `n × n` block `J` has the singular values of `A`, and `Jᴴ J = Qᴴ (Aᴴ A) Q` is
  Hermitian and tridiagonal.

## References

* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002, §6.7,
  pp. 436–437.
* L. N. Trefethen, D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lecture 31, p. 236.
-/

public section

namespace Matrix

variable {R : Type*} {m n : ℕ}

/-- The rectangular matrix `B` is *upper bidiagonal*: its nonzero entries lie on the diagonal and
the first superdiagonal. For `n ≤ m` an `m × n` upper bidiagonal matrix is a square upper
bidiagonal block stacked on a zero block. -/
def IsUpperBidiagonal [Zero R] (B : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ i j, B i j ≠ 0 → j.val = i.val ∨ j.val = i.val + 1

/-- A matrix is upper bidiagonal if and only if its entries below the diagonal and above the first
superdiagonal vanish. -/
theorem isUpperBidiagonal_iff [Zero R] {B : Matrix (Fin m) (Fin n) R} :
    B.IsUpperBidiagonal ↔
      (∀ (i : Fin m) (j : Fin n), (j : ℕ) < i → B i j = 0) ∧
        ∀ (i : Fin m) (j : Fin n), (i : ℕ) + 1 < j → B i j = 0 := by
  refine ⟨fun h ↦ ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩, fun h i j hB ↦ ?_⟩
  · by_contra hB
    have := h i j hB
    omega
  · by_contra hB
    have := h i j hB
    omega
  · by_contra hij
    exact hB (if hji : (j : ℕ) < i then h.1 i j hji else h.2 i j (by omega))

namespace IsUpperBidiagonal

variable [Zero R] {B : Matrix (Fin m) (Fin n) R}

/-- The entries of an upper bidiagonal matrix below the diagonal vanish. -/
theorem apply_eq_zero_of_lt (hB : B.IsUpperBidiagonal) {i : Fin m} {j : Fin n}
    (hij : (j : ℕ) < i) : B i j = 0 :=
  (isUpperBidiagonal_iff.1 hB).1 i j hij

/-- The entries of an upper bidiagonal matrix above the first superdiagonal vanish. -/
theorem apply_eq_zero_of_add_one_lt (hB : B.IsUpperBidiagonal) {i : Fin m} {j : Fin n}
    (hij : (i : ℕ) + 1 < j) : B i j = 0 :=
  (isUpperBidiagonal_iff.1 hB).2 i j hij

end IsUpperBidiagonal

/-- If `B` and `C` are upper bidiagonal `m × n` matrices, then `Bᴴ * C` is tridiagonal: its entry
`(i, j)` is a sum of terms `star (B k i) * C k j` with `i, j ∈ {k, k + 1}`. In particular the Gram
matrix `Bᴴ * B` of an upper bidiagonal matrix is tridiagonal. -/
theorem IsUpperBidiagonal.isTridiagonal_conjTranspose_mul [NonUnitalNonAssocSemiring R]
    [StarAddMonoid R] {B C : Matrix (Fin m) (Fin n) R} (hB : B.IsUpperBidiagonal)
    (hC : C.IsUpperBidiagonal) : (Bᴴ * C).IsTridiagonal := by
  have key (i j : Fin n) (hij : ¬((i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1)) : (Bᴴ * C) i j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [conjTranspose_apply]
    by_cases hb : B k i = 0
    · rw [hb, star_zero, zero_mul]
    by_cases hc : C k j = 0
    · rw [hc, mul_zero]
    have := hB k i hb
    have := hC k j hc
    omega
  exact isTridiagonal_fin_iff.2 ⟨fun i j hij ↦ key i j (by omega), fun i j hij ↦ key i j (by omega)⟩

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Spectral facts of a bidiagonal form.** Let `n ≤ m` and let `Pᴴ A Q` be upper bidiagonal for
an `m × n` matrix `A` and unitary `P`, `Q`. Then the top `n × n` block `J` of `Pᴴ A Q` has the
singular values of `A`, and `Jᴴ J = Qᴴ (Aᴴ A) Q` is Hermitian and tridiagonal. -/
theorem IsUpperBidiagonal.spec {A : Matrix (Fin m) (Fin n) 𝕜} {P : Matrix (Fin m) (Fin m) 𝕜}
    {Q : Matrix (Fin n) (Fin n) 𝕜} (hP : P ∈ unitary (Matrix (Fin m) (Fin m) 𝕜))
    (hQ : Q ∈ unitary (Matrix (Fin n) (Fin n) 𝕜)) (h : n ≤ m)
    (hB : IsUpperBidiagonal (Pᴴ * A * Q)) :
    let J := (Pᴴ * A * Q).submatrix (Fin.castLE h) id
    (∀ i, J.toEuclideanLin.singularValues i = A.toEuclideanLin.singularValues i) ∧
      Jᴴ * J = Qᴴ * (Aᴴ * A) * Q ∧ (Jᴴ * J).IsHermitian ∧ IsTridiagonal (Jᴴ * J) := by
  intro J
  -- The rows of `Pᴴ A Q` from `n` on vanish, so deleting them keeps the Gram matrix.
  have hJ : Jᴴ * J = (Pᴴ * A * Q)ᴴ * (Pᴴ * A * Q) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ (fun k hk ↦ ?_)
      fun _ ↦ by simp only [J, conjTranspose_apply, submatrix_apply, id]
    rw [Fin.range_castLE, Set.mem_ofPred_eq, not_lt] at hk
    rw [conjTranspose_apply, hB.apply_eq_zero_of_lt (by omega : (i : ℕ) < k), star_zero, zero_mul]
  have hPP : P * Pᴴ = 1 := mem_unitaryGroup_iff.1 hP
  have hG : Jᴴ * J = (A * Q)ᴴ * (A * Q) := by
    simp only [hJ, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P, hPP, Matrix.one_mul]
  refine ⟨fun i ↦ ?_, ?_, isHermitian_conjTranspose_mul_self J,
    hJ ▸ hB.isTridiagonal_conjTranspose_mul hB⟩
  · rw [singularValues_toEuclideanLin_eq_of_conjTranspose_mul_self_eq hG,
      singularValues_toEuclideanLin_mul_unitary A ⟨Q, hQ⟩]
  · simp only [hG, conjTranspose_mul, Matrix.mul_assoc]

end Matrix
