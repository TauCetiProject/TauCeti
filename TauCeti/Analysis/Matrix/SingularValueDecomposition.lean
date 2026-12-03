/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic

/-!
# The singular value decomposition in matrix form

`Matrix.rectDiagonal d` is the `m × n` matrix with `d i` at position `(i, i)` and `0`
elsewhere, and `Matrix.singularValueDiagonal A` is the rectangular diagonal matrix of the singular
values of `A`, which are Mathlib's `LinearMap.singularValues` of `Matrix.toEuclideanLin A`.

Every `m × n` matrix `A` over `ℝ` or `ℂ` has a singular value decomposition `Uᴴ A V = Σ`, with
`U`, `V` unitary and `Σ` the rectangular diagonal of the singular values in decreasing order, and
the diagonal of such a factorization is determined by `A`. The squared singular values are the
eigenvalues of `Aᴴ A` and of `A Aᴴ` in decreasing order, the rank is the number of nonzero singular
values, the squared Frobenius norm is the sum of the squared singular values, and the singular
values of a Hermitian matrix are the absolute values of its eigenvalues.

## Main definitions

* `Matrix.rectDiagonal d`: the rectangular diagonal matrix with diagonal `d 0, d 1, …`.
* `Matrix.singularValueDiagonal A`: the rectangular diagonal matrix of the singular values of `A`.

## Main results

* `Matrix.singularValues_rectDiagonal`: a rectangular diagonal matrix with nonnegative entries,
  decreasing on the first `min m n` indices, has these entries as its singular values.
* `Matrix.exists_unitary_conjTranspose_mul_eq_singularValueDiagonal`: the singular value
  decomposition.
* `Matrix.singularValues_eq_of_conjTranspose_mul_eq_rectDiagonal`: uniqueness of its diagonal.
* `Matrix.sq_singularValues_eq_eigenvalues₀`: the squared singular values are the decreasing
  eigenvalues of `Aᴴ A` and of `A Aᴴ`.
* `Matrix.rank_eq_card_support_singularValues`: the rank is the number of nonzero singular values.
* `Matrix.frobenius_norm_sq_eq_sum_sq_singularValues`: `‖A‖_F² = ∑ᵢ σᵢ²`.
* `Matrix.IsHermitian.singularValues_eq_abs_eigenvalues₀`: the singular values of a Hermitian
  matrix are the absolute values of its eigenvalues, as multisets.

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
@[expose] def rectDiagonal (d : ℕ → ℝ) : Matrix (Fin m) (Fin n) 𝕜 :=
  fun i j ↦ if i.val = j.val then (d i.val : 𝕜) else 0

@[simp]
theorem rectDiagonal_apply (d : ℕ → ℝ) (i : Fin m) (j : Fin n) :
    (rectDiagonal d : Matrix (Fin m) (Fin n) 𝕜) i j =
      if i.val = j.val then (d i.val : 𝕜) else 0 :=
  rfl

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
@[expose] def singularValueDiagonal (A : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  rectDiagonal fun i ↦ A.toEuclideanLin.singularValues i

theorem singularValueDiagonal_def (A : Matrix (Fin m) (Fin n) 𝕜) :
    singularValueDiagonal A = rectDiagonal fun i ↦ A.toEuclideanLin.singularValues i :=
  rfl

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
    · exact absurd ((show (j : ℕ) ≤ k from hjk).trans_lt hk) hj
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
  let e := EuclideanSpace.basisFun (Fin n) 𝕜
  let f := EuclideanSpace.basisFun (Fin m) 𝕜
  obtain ⟨u, v, h⟩ := A.toEuclideanLin.exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  let U := u.toMatrix f.toBasis f.toBasis
  let V := v.toMatrix e.toBasis e.toBasis
  have hU : U ∈ unitary (Matrix (Fin m) (Fin m) 𝕜) := u.toMatrix_mem_unitaryGroup f f
  have hV : V ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) := v.toMatrix_mem_unitaryGroup e e
  -- The operator factorization coerces isometries through continuous linear equivalences;
  -- matrix conversion uses their underlying linear equivalences.
  have hu : (u : EuclideanSpace 𝕜 (Fin m) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin m)) =
      u.toLinearEquiv.toLinearMap := rfl
  have hv : (v : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) =
      v.toLinearEquiv.toLinearMap := rfl
  rw [hu, hv] at h
  have hA : A = U * singularValueDiagonal A * V := by
    have hdiag : singularValueDiagonal A = Matrix.of fun (j : Fin m) (i : Fin n) ↦
        if (j : ℕ) = i then (A.toEuclideanLin.singularValues i : 𝕜) else 0 := by
      ext j i
      by_cases hij : j.val = i.val <;> simp [singularValueDiagonal_def, hij]
    rw [hdiag]
    simpa only [U, V, e, f, toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis,
      LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis, LinearMap.toMatrix_toLin,
      Matrix.mul_assoc] using congrArg (LinearMap.toMatrix e.toBasis f.toBasis) h
  refine ⟨U, hU, Vᴴ, Unitary.star_mem hV, ?_⟩
  have h₁ : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have h₂ : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hV
  nth_rw 1 [hA]
  rw [← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, h₁, Matrix.one_mul, Matrix.mul_assoc, h₂,
    Matrix.mul_one]

/-- **Uniqueness of the singular value diagonal.** In every factorization `Uᴴ A V = rectDiagonal d`
with `U`, `V` unitary and `d` nonnegative and decreasing on the first `min m n` indices, `d i` is
the `i`-th singular value of `A` for `i < min m n`. -/
theorem singularValues_eq_of_conjTranspose_mul_eq_rectDiagonal (A : Matrix (Fin m) (Fin n) 𝕜)
    {U : Matrix (Fin m) (Fin m) 𝕜} {V : Matrix (Fin n) (Fin n) 𝕜}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) 𝕜)) (hV : V ∈ unitary (Matrix (Fin n) (Fin n) 𝕜))
    (d : ℕ → ℝ) (hd : ∀ i < min m n, 0 ≤ d i) (hanti : AntitoneOn d (Set.Iio (min m n)))
    (h : Uᴴ * A * V = rectDiagonal d) (i : ℕ) (hi : i < min m n) :
    A.toEuclideanLin.singularValues i = d i := by
  have hA : A = U * (rectDiagonal d : Matrix (Fin m) (Fin n) 𝕜) * Vᴴ := by
    have h₁ : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
    have h₂ : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hV
    rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, Matrix.one_mul, Matrix.mul_assoc, h₂,
      Matrix.mul_one]
  rw [hA, singularValues_toEuclideanLin_mul_unitary _ ⟨Vᴴ, Unitary.star_mem hV⟩,
    singularValues_toEuclideanLin_unitary_mul _ ⟨U, hU⟩]
  exact singularValues_rectDiagonal d hd hanti i hi

end RectDiagonal

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] in
/-- The squared singular values of `A` are the eigenvalues of the source Gram matrix `Aᴴ A`, in
decreasing order. -/
theorem sq_singularValues_eq_eigenvalues₀_conjTranspose_mul_self (A : Matrix m n 𝕜)
    (i : Fin (Fintype.card n)) :
    A.toEuclideanLin.singularValues i ^ 2 = (isHermitian_conjTranspose_mul_self A).eigenvalues₀ i
    := by
  rw [LinearMap.sq_singularValues_fin _ finrank_euclideanSpace, IsHermitian.eigenvalues₀]
  -- The two eigenvalue lists are those of the same operator, `toEuclideanLin (Aᴴ A)`.
  have key (T : Module.End 𝕜 (EuclideanSpace 𝕜 n)) (hT : T.IsSymmetric)
      (hT' : (Aᴴ * A).toEuclideanLin.IsSymmetric) (hTe : T = (Aᴴ * A).toEuclideanLin) :
      hT.eigenvalues finrank_euclideanSpace i = hT'.eigenvalues finrank_euclideanSpace i := by
    subst hTe
    rfl
  exact key _ _ _ (toEuclideanLin_conjTranspose_mul A A).symm

/-- **Gram eigenvalues.** The squared singular values of `A` are the decreasing eigenvalues of
`Aᴴ A` (all `card n` of them) and of `A Aᴴ` (all `card m` of them); the eigenvalues past the
number of nonzero singular values are `0`. -/
theorem sq_singularValues_eq_eigenvalues₀ (A : Matrix m n 𝕜) :
    (∀ i : Fin (Fintype.card n), A.toEuclideanLin.singularValues i ^ 2 =
      (isHermitian_conjTranspose_mul_self A).eigenvalues₀ i) ∧
    ∀ i : Fin (Fintype.card m), A.toEuclideanLin.singularValues i ^ 2 =
      (isHermitian_mul_conjTranspose_self A).eigenvalues₀ i := by
  refine ⟨A.sq_singularValues_eq_eigenvalues₀_conjTranspose_mul_self, fun i ↦ ?_⟩
  have h := Aᴴ.sq_singularValues_eq_eigenvalues₀_conjTranspose_mul_self i
  rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint] at h
  simpa only [conjTranspose_conjTranspose] using h

omit [DecidableEq m] in
/-- The rank of `A` is the number of its nonzero singular values. -/
theorem rank_eq_card_support_singularValues (A : Matrix m n 𝕜) :
    A.rank = A.toEuclideanLin.singularValues.support.card := by
  rw [LinearMap.card_support_singularValues, Matrix.rank_eq_finrank_range_toEuclideanLin]

section Frobenius

open scoped Matrix.Norms.Frobenius

omit [DecidableEq m] in
/-- **Frobenius norm.** The squared Frobenius norm of `A` is the sum of its squared singular
values `σ₀² + ⋯ + σ_{min m n - 1}²`. -/
theorem frobenius_norm_sq_eq_sum_sq_singularValues (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = ∑ i ∈ Finset.range (min (Fintype.card m) (Fintype.card n)),
      A.toEuclideanLin.singularValues i ^ 2 := by
  rw [← frobenius_toEuclideanLin, LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues,
    Fin.sum_univ_eq_sum_range (fun i ↦ A.toEuclideanLin.singularValues i ^ 2),
    finrank_euclideanSpace]
  refine (Finset.sum_subset (Finset.range_subset_range.2 (min_le_right _ _))
    fun i hi hi' ↦ ?_).symm
  have him : Fintype.card m ≤ i := by
    simp only [Finset.mem_range, lt_min_iff, not_and, not_lt] at hi hi'
    by_contra h
    exact not_le.2 hi (hi' (not_le.1 h))
  rw [LinearMap.singularValues_of_finrank_le_right _ (by rwa [finrank_euclideanSpace]), sq,
    mul_zero]

end Frobenius

omit [DecidableEq m] in
/-- **Singular values of a Hermitian matrix.** The singular values of a Hermitian matrix are the
absolute values of its eigenvalues, as multisets. -/
theorem IsHermitian.singularValues_eq_abs_eigenvalues₀ {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    (Finset.univ.val.map fun i : Fin (Fintype.card n) ↦ A.toEuclideanLin.singularValues i) =
      Finset.univ.val.map fun i ↦ |hA.eigenvalues₀ i| := by
  set d : n → 𝕜 := RCLike.ofReal ∘ hA.eigenvalues
  -- By the spectral theorem `A` is unitarily equivalent to the diagonal matrix of its eigenvalues.
  have hσ : A.toEuclideanLin.singularValues = (diagonal d).toEuclideanLin.singularValues := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [← Unitary.coe_star, singularValues_toEuclideanLin_mul_unitary,
      singularValues_toEuclideanLin_unitary_mul]
  -- List the eigenvalues by decreasing absolute value.
  let e := (Fintype.equivFin n).symm
  let π := (Tuple.sortDesc fun k ↦ |hA.eigenvalues (e k)|).trans e
  have hanti : Antitone fun k ↦ ‖d (π k)‖ := by
    intro a b hab
    simpa only [d, π, Function.comp_apply, RCLike.norm_ofReal, Equiv.trans_apply] using
      Tuple.antitone_sortDesc (fun k ↦ |hA.eigenvalues (e k)|) hab
  have hk (k : Fin (Fintype.card n)) :
      A.toEuclideanLin.singularValues k = |hA.eigenvalues (π k)| := by
    rw [hσ, toEuclideanLin_eq_toLin_orthonormal, singularValues_toLin_diagonal _ d π hanti k]
    simp [d]
  simp_rw [hk]
  have hπ : (Finset.univ.val.map fun k ↦ |hA.eigenvalues (π k)|) =
      Finset.univ.val.map fun j ↦ |hA.eigenvalues j| := by
    conv_rhs => rw [← Multiset.map_univ_val_equiv π]
    rw [Multiset.map_map]
    rfl
  -- The eigenvalues indexed by `n` and by `Fin (card n)` agree as multisets: both are the roots
  -- of the characteristic polynomial.
  have hroots := congrArg (Multiset.map fun z : 𝕜 ↦ |RCLike.re z|)
    (hA.roots_charpoly_eq_eigenvalues.symm.trans hA.roots_charpoly_eq_eigenvalues₀)
  simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re] at hroots
  rw [hπ, hroots]

end Matrix
