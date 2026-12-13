/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import TauCeti.Analysis.Matrix.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# The singular value decomposition in matrix form

`Matrix.rectDiagonal d` is the `m × n` matrix with `d i` at position `(i, i)` and `0`
elsewhere, and `Matrix.singularValueDiagonal A` is the rectangular diagonal matrix of the singular
values of `A`, which are Mathlib's `LinearMap.singularValues` of `Matrix.toEuclideanLin A`.

Every `m × n` matrix `A` over `ℝ` or `ℂ` has a singular value decomposition `Uᴴ A V = Σ`, with
`U`, `V` unitary and `Σ` the rectangular diagonal of the singular values in decreasing order, and
the diagonal of such a factorization is determined by `A`.

## Main definitions

* `Matrix.rectDiagonal d`: the rectangular diagonal matrix with diagonal `d 0, d 1, …`.
* `Matrix.singularValueDiagonal A`: the rectangular diagonal matrix of the singular values of `A`.

## Main results

* `Matrix.singularValues_rectDiagonal`: a rectangular diagonal matrix with nonnegative entries,
  decreasing on the first `min m n` indices, has these entries as its singular values.
* `Matrix.exists_unitary_conjTranspose_mul_eq_singularValueDiagonal`: the singular value
  decomposition.
* `Matrix.singularValues_eq_of_conjTranspose_mul_eq_rectDiagonal`: uniqueness of its diagonal.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, Cambridge University Press
  (2013), Theorem 7.3.5.
* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM (1997), Theorems 4.1 and 5.1–5.5.
* The singular value decomposition is adapted from
  `exists_unitary_conjTranspose_mul_eq_singularValueDiagonal` in
  `NASC/EigenvalueMethods/DecompositionsAndIteration.lean` of
  https://github.com/bjbraams/lean-NASC.
-/

public section

noncomputable section

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜]

section RectDiagonal

variable {l m n : ℕ}

/-- The `m × n` rectangular diagonal matrix with diagonal `d 0, d 1, …`: its entry at `(i, j)` is
`d i` when `i` and `j` are the same natural number, and `0` otherwise. -/
def rectDiagonal (d : ℕ → ℝ) : Matrix (Fin m) (Fin n) 𝕜 :=
  fun i j ↦ if i.val = j.val then (d i.val : 𝕜) else 0

@[simp]
theorem rectDiagonal_apply (d : ℕ → ℝ) (i : Fin m) (j : Fin n) :
    (rectDiagonal d : Matrix (Fin m) (Fin n) 𝕜) i j =
      if i.val = j.val then (d i.val : 𝕜) else 0 :=
  (rfl)

/-- A square rectangular diagonal matrix is the diagonal matrix of the same entries. -/
theorem rectDiagonal_eq_diagonal (d : ℕ → ℝ) :
    (rectDiagonal d : Matrix (Fin n) (Fin n) 𝕜) = diagonal fun i : Fin n ↦ (d i : 𝕜) := by
  ext i j
  simp [diagonal_apply, Fin.val_inj]

/-- The conjugate transpose of a real rectangular diagonal matrix is the rectangular diagonal
matrix of the transposed shape with the same diagonal. -/
@[simp]
theorem conjTranspose_rectDiagonal (d : ℕ → ℝ) :
    (rectDiagonal d : Matrix (Fin m) (Fin n) 𝕜)ᴴ = rectDiagonal d := by
  ext i j
  simp only [conjTranspose_apply, rectDiagonal_apply, eq_comm (a := (j : ℕ))]
  split_ifs with h
  · rw [RCLike.star_def, RCLike.conj_ofReal, h]
  · exact star_zero _

/-- The product of an `l × m` and an `m × n` rectangular diagonal matrix is the `l × n`
rectangular diagonal matrix of the products of the diagonals, cut off at `m`. -/
theorem rectDiagonal_mul_rectDiagonal (d e : ℕ → ℝ) :
    (rectDiagonal d : Matrix (Fin l) (Fin m) 𝕜) * (rectDiagonal e : Matrix (Fin m) (Fin n) 𝕜) =
      rectDiagonal fun i ↦ if i < m then d i * e i else 0 := by
  ext i k
  simp only [Matrix.mul_apply, rectDiagonal_apply]
  by_cases hik : i.val = k.val
  · by_cases hm : i.val < m
    · rw [Finset.sum_eq_single (⟨i, hm⟩ : Fin m) (fun j _ hj ↦ by
        simp [show i.val ≠ j.val from fun h ↦ hj (Fin.ext h.symm)]) (by simp)]
      simp [hik, show k.val < m from hik ▸ hm]
    · refine (Finset.sum_eq_zero fun j _ ↦ ?_).trans (by simp [hik, show ¬k.val < m from hik ▸ hm])
      simp [show i.val ≠ j.val from fun h ↦ hm (h ▸ j.isLt)]
  · refine (Finset.sum_eq_zero fun j _ ↦ ?_).trans (by simp [hik])
    by_cases hij : i.val = j.val
    · simp [hij, show j.val ≠ k.val from fun h ↦ hik (hij.trans h)]
    · simp [hij]

/-- The rectangular diagonal matrix of the singular values of `A`. -/
def singularValueDiagonal (A : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  rectDiagonal fun i ↦ A.toEuclideanLin.singularValues i

theorem singularValueDiagonal_def (A : Matrix (Fin m) (Fin n) 𝕜) :
    singularValueDiagonal A = rectDiagonal fun i ↦ A.toEuclideanLin.singularValues i :=
  (rfl)

@[simp]
theorem singularValueDiagonal_apply (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) (j : Fin n) :
    singularValueDiagonal A i j =
      if i.val = j.val then (A.toEuclideanLin.singularValues i : 𝕜) else 0 :=
  (rfl)

/-- The Gram operator of a real rectangular diagonal matrix has the standard basis vectors as
eigenvectors, with eigenvalues the squared diagonal entries, cut off at the number of rows. -/
theorem adjoint_comp_toEuclideanLin_rectDiagonal_apply (d : ℕ → ℝ) (k : Fin n) :
    (LinearMap.adjoint (rectDiagonal d : Matrix (Fin m) (Fin n) 𝕜).toEuclideanLin ∘ₗ
        (rectDiagonal d : Matrix (Fin m) (Fin n) 𝕜).toEuclideanLin)
        (EuclideanSpace.basisFun (Fin n) 𝕜 k) =
      ((if k.val < m then d k ^ 2 else 0 : ℝ) : 𝕜) • EuclideanSpace.basisFun (Fin n) 𝕜 k := by
  rw [← toEuclideanLin_conjTranspose_mul, conjTranspose_rectDiagonal,
    rectDiagonal_mul_rectDiagonal, rectDiagonal_eq_diagonal, toEuclideanLin_eq_toLin_orthonormal,
    toLin_diagonal_apply_self]
  congr 1
  split_ifs <;> simp [sq]

/-- **Singular values of a rectangular diagonal matrix.** If `d` is nonnegative and decreasing on
the first `min m n` indices, the singular values of the `m × n` rectangular diagonal matrix of `d`
are `d 0, …, d (min m n - 1)`. -/
theorem singularValues_rectDiagonal (d : ℕ → ℝ) (hd : ∀ i < min m n, 0 ≤ d i)
    (hanti : AntitoneOn d (Set.Iio (min m n))) (i : ℕ) (hi : i < min m n) :
    (rectDiagonal (𝕜 := 𝕜) (m := m) (n := n) d).toEuclideanLin.singularValues i = d i := by
  set μ : Fin n → ℝ := fun k ↦ if k.val < m then d k ^ 2 else 0
  have hμ : Antitone μ := fun j k hjk ↦ by
    simp only [μ]
    split_ifs with hk hj hj
    · have hmin (x : Fin n) (hx : x.val < m) : x.val ∈ Set.Iio (min m n) :=
        lt_min hx x.isLt
      exact pow_le_pow_left₀ (hd _ (hmin k hk)) (hanti (hmin j hj) (hmin k hk) hjk) 2
    · exact absurd ((Fin.le_def.1 hjk).trans_lt hk) hj
    · exact sq_nonneg _
    · exact le_rfl
  have h := (rectDiagonal (𝕜 := 𝕜) (m := m) (n := n) d).toEuclideanLin
    |>.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis (EuclideanSpace.basisFun (Fin n) 𝕜)
      hμ (adjoint_comp_toEuclideanLin_rectDiagonal_apply d) ⟨i, (lt_min_iff.1 hi).2⟩
  simp only [μ, (lt_min_iff.1 hi).1, ↓reduceIte] at h
  exact (sq_eq_sq₀ (LinearMap.singularValues_nonneg _ _) (hd i hi)).1 h

/-- **The singular value decomposition.** For every `m × n` matrix `A` there are unitary
matrices `U`, `V` (orthogonal over `ℝ`) such that `Uᴴ A V` is the rectangular diagonal matrix of
the singular values of `A`, in decreasing order. -/
theorem exists_unitary_conjTranspose_mul_eq_singularValueDiagonal
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ U ∈ unitary (Matrix (Fin m) (Fin m) 𝕜), ∃ V ∈ unitary (Matrix (Fin n) (Fin n) 𝕜),
      Uᴴ * A * V = singularValueDiagonal A := by
  have hσ : A.toEuclideanLin.singularValues =
      (singularValueDiagonal A).toEuclideanLin.singularValues := by
    ext i
    by_cases hi : i < min m n
    · exact (singularValues_rectDiagonal (fun j ↦ A.toEuclideanLin.singularValues j)
        (fun j _ ↦ LinearMap.singularValues_nonneg _ j)
        ((LinearMap.singularValues_antitone _).antitoneOn _) i hi).symm
    · have hi' : min (Fintype.card (Fin m)) (Fintype.card (Fin n)) ≤ i := by
        simpa only [Fintype.card_fin, not_lt] using hi
      rw [singularValues_toEuclideanLin_eq_zero_of_min_le A hi',
        singularValues_toEuclideanLin_eq_zero_of_min_le _ hi']
  obtain ⟨U, V, h⟩ :=
    (exists_unitary_mul_mul_unitary_iff_singularValues_eq A (singularValueDiagonal A)).mpr hσ
  refine ⟨(star U : unitaryGroup (Fin m) 𝕜), (star U).property, V, V.property, ?_⟩
  simpa only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose] using h.symm

/-- **Uniqueness of the singular value diagonal.** In every factorization `Uᴴ A V = rectDiagonal d`
with `U`, `V` unitary and `d` nonnegative and decreasing on the first `min m n` indices, `d i` is
the `i`-th singular value of `A` for `i < min m n`. -/
theorem singularValues_eq_of_conjTranspose_mul_eq_rectDiagonal (A : Matrix (Fin m) (Fin n) 𝕜)
    {U : Matrix (Fin m) (Fin m) 𝕜} {V : Matrix (Fin n) (Fin n) 𝕜}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) 𝕜)) (hV : V ∈ unitary (Matrix (Fin n) (Fin n) 𝕜))
    (d : ℕ → ℝ) (hd : ∀ i < min m n, 0 ≤ d i) (hanti : AntitoneOn d (Set.Iio (min m n)))
    (h : Uᴴ * A * V = rectDiagonal d) (i : ℕ) (hi : i < min m n) :
    A.toEuclideanLin.singularValues i = d i := by
  rw [(exists_unitary_mul_mul_unitary_iff_singularValues_eq A (rectDiagonal d)).mp
    ⟨star ⟨U, hU⟩, ⟨V, hV⟩, by simpa only [Unitary.coe_star, star_eq_conjTranspose] using h.symm⟩]
  exact singularValues_rectDiagonal d hd hanti i hi

end RectDiagonal

end Matrix
