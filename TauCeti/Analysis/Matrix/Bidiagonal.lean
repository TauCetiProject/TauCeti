/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.LinearAlgebra.Matrix.Bidiagonal

import TauCeti.Analysis.Matrix.SingularValues

/-!
# Singular values of a bidiagonal form

Golub–Kahan bidiagonalization reduces a matrix `A` by unitary transformations to an upper
bidiagonal matrix `B = Pᴴ A Q` (`Matrix.IsUpperBidiagonal`). For an `m × n` matrix with `n ≤ m`,
the rows of `B` from `n` on vanish, so `B` is the square upper bidiagonal block `J` of its first
`n` rows stacked on a zero block. Then `Jᴴ J = Bᴴ B = Qᴴ (Aᴴ A) Q` is tridiagonal, and `J` has the
singular values of `A`, because singular values depend only on the Gram matrix and are invariant
under unitary factors.

## Main results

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

variable {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- **Spectral facts of a bidiagonal form.** Let `n ≤ m` and let `Pᴴ A Q` be upper bidiagonal for
an `m × n` matrix `A` and unitary `P`, `Q`. Then the top `n × n` block `J` of `Pᴴ A Q` has the
singular values of `A`, and `Jᴴ J = Qᴴ (Aᴴ A) Q` is Hermitian and tridiagonal. The block `J` is
itself upper bidiagonal (`Matrix.IsUpperBidiagonal.submatrix_castLE`). -/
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
