/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.InnerProductSpace.SingularValues.TraceDet
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues.Interlacing

/-!
# The largest trace over rotations

For a real square matrix `A` of order `n` with singular values `σ₀ ≥ ⋯ ≥ σₙ₋₁`, the largest value of
`tr (A R)` over the rotations `R ∈ SO(n)` is

* `σ₀ + ⋯ + σₙ₋₁` if `det A ≥ 0`,
* `σ₀ + ⋯ + σₙ₋₂ - σₙ₋₁` if `det A < 0`.

Over all orthogonal matrices the largest value is always `σ₀ + ⋯ + σₙ₋₁`, by
`LinearMap.exists_linearIsometryEquiv_trace_comp_eq_kyFanSum`. The rotation that attains the maximum
is the one of the Kabsch–Umeyama algorithm: for a singular value decomposition `A = U Σ V` it is
`Vᵀ J Uᵀ`, where `J` is the identity matrix if `det (U V) = 1`, and `J = diag (1, …, 1, -1)` if
`det (U V) = -1`.

## Main results

* `Matrix.trace_mul_le_of_mem_specialOrthogonalGroup`: the bound for every rotation.
* `Matrix.exists_mem_specialOrthogonalGroup_trace_mul_eq`: a rotation that attains it.
* `Matrix.isGreatest_trace_mul_specialOrthogonalGroup`: the two together.

## References

* W. Kabsch, *A discussion of the solution for the best rotation to relate two sets of vectors*,
  Acta Cryst. A34 (1978), 827–828.
* J. Lawrence, J. Bernal and C. Witzgall, *A purely algebraic justification of the Kabsch–Umeyama
  algorithm*, 2019, arXiv:1902.03138v6, Theorem 1.
-/

public section

open scoped Matrix

namespace Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- For a rotation `R ∈ SO(n)`, the trace of `A R` is at most the sum of the singular values of `A`.
If `det A < 0`, it is at most this sum minus twice the smallest singular value. -/
theorem trace_mul_le_of_mem_specialOrthogonalGroup (A : Matrix m m ℝ) {R : Matrix m m ℝ}
    (hR : R ∈ specialOrthogonalGroup m ℝ) :
    (A * R).trace ≤ A.toEuclideanLin.kyFanSum (Fintype.card m) -
      if A.det < 0 then 2 * A.toEuclideanLin.singularValues (Fintype.card m - 1) else 0 := by
  have hσ : (A * R).toEuclideanLin.singularValues = A.toEuclideanLin.singularValues :=
    singularValues_toEuclideanLin_mul_unitary A ⟨R, hR.1⟩
  have hK : (A * R).toEuclideanLin.kyFanSum = A.toEuclideanLin.kyFanSum := by
    ext n
    rw [LinearMap.kyFanSum_def, LinearMap.kyFanSum_def, hσ]
  have htr : LinearMap.trace ℝ _ (A * R).toEuclideanLin = (A * R).trace := by
    rw [← trace_toEuclideanCLM, coe_toEuclideanCLM_eq_toEuclideanLin]
  have hdet : (A * R).toEuclideanLin.det = A.det := by
    rw [toEuclideanLin, LinearMap.det_toLpLin, det_mul, (mem_specialOrthogonalGroup_iff.1 hR).2,
      mul_one]
  rw [← htr, ← hσ, ← hK, ← finrank_euclideanSpace (𝕜 := ℝ) (ι := m)]
  split_ifs with hA
  · exact LinearMap.trace_le_kyFanSum_sub_of_det_neg _ (hdet.trans_lt hA)
  · rw [sub_zero]
    refine (Real.le_norm_self _).trans ?_
    simpa using! (A * R).toEuclideanLin.norm_trace_comp_linearIsometryEquiv_le_kyFanSum (.refl ℝ _)

/-- For orthogonal `U` and `V` and diagonal `Σ` and `J`, the trace of `U Σ V (Vᵀ J Uᵀ)` is the sum
of the products of the diagonal entries of `Σ` and `J`. -/
private theorem trace_mul_diagonal_mul_mul_star {U V : Matrix m m ℝ}
    (hU : U ∈ orthogonalGroup m ℝ) (hV : V ∈ orthogonalGroup m ℝ) (d J : m → ℝ) :
    (U * diagonal d * V * (star V * diagonal J * star U)).trace = ∑ i, d i * J i := by
  have h : U * diagonal d * V * (star V * diagonal J * star U) =
      U * (diagonal d * (V * star V) * diagonal J * star U) := by
    simp only [Matrix.mul_assoc]
  rw [h, Unitary.mul_star_self_of_mem hV, Matrix.mul_one, trace_mul_comm, Matrix.mul_assoc,
    Unitary.star_mul_self_of_mem hU, Matrix.mul_one, diagonal_mul_diagonal, trace_diagonal]

/-- For orthogonal `U` and `V` and a diagonal matrix `J` of signs with `det (U V) det J = 1`, the
matrix `Vᵀ J Uᵀ` is a rotation. -/
private theorem star_mul_diagonal_mul_star_mem {U V : Matrix m m ℝ}
    (hU : U ∈ orthogonalGroup m ℝ) (hV : V ∈ orthogonalGroup m ℝ) {J : m → ℝ}
    (hJ : ∀ i, J i * J i = 1) (hd : (U * V).det * ∏ i, J i = 1) :
    star V * diagonal J * star U ∈ specialOrthogonalGroup m ℝ := by
  refine mem_specialOrthogonalGroup_iff.2 ⟨mul_mem (mul_mem (Unitary.star_mem hV) ?_)
    (Unitary.star_mem hU), ?_⟩
  · rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal]
    simp [hJ]
  · rw [← hd]
    simp only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, det_mul,
      det_transpose, det_diagonal]
    ring

/-- `Matrix.exists_mem_specialOrthogonalGroup_trace_mul_eq` for matrices indexed by `Fin n`. -/
private theorem exists_specialOrthogonalGroup_trace_mul_eq_fin {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ R ∈ specialOrthogonalGroup (Fin n) ℝ,
      (A * R).trace = A.toEuclideanLin.kyFanSum n -
        if A.det < 0 then 2 * A.toEuclideanLin.singularValues (n - 1) else 0 := by
  obtain ⟨⟨U, hU⟩, ⟨V, hV⟩, hA⟩ := A.exists_unitary_mul_diagonal_mul_unitary
  set σ : ℕ → ℝ := ⇑A.toEuclideanLin.singularValues
  replace hA : A = U * (diagonal fun i : Fin n ↦ σ i) * V := hA
  have hσ (i : ℕ) : 0 ≤ σ i := A.toEuclideanLin.singularValues_nonneg i
  have htr (J : Fin n → ℝ) :
      (A * (star V * diagonal J * star U)).trace = ∑ i : Fin n, σ i * J i := by
    conv_lhs => rw [hA]
    exact trace_mul_diagonal_mul_mul_star hU hV _ J
  have hdet : A.det = (U * V).det * ∏ i : Fin n, σ i := by
    rw [hA, det_mul, det_mul, det_diagonal, det_mul]
    ring
  have hprod : 0 ≤ ∏ i : Fin n, σ i := Finset.prod_nonneg fun i _ ↦ hσ i
  have hsum : ∑ i : Fin n, σ i = A.toEuclideanLin.kyFanSum n := by
    rw [LinearMap.kyFanSum_def, Fin.sum_univ_eq_sum_range]
  have hUV : (U * V).det * (U * V).det = 1 := by
    have h := congrArg det (Unitary.star_mul_self_of_mem (mul_mem hU hV))
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, det_mul, det_transpose,
      det_one] at h
  rcases mul_self_eq_one_iff.1 hUV with h | h
  · refine ⟨_, star_mul_diagonal_mul_star_mem hU hV (J := fun _ ↦ 1) (by simp) (by simp [h]), ?_⟩
    rw [htr, ite_eq_right (by rw [hdet, h, one_mul]; exact hprod.not_gt), ← hsum]
    simp
  · obtain ⟨n, rfl⟩ : ∃ l, n = l + 1 := Nat.exists_eq_succ_of_ne_zero <| by
      rintro rfl
      norm_num [det_isEmpty] at h
    refine ⟨_, star_mul_diagonal_mul_star_mem hU hV (J := Fin.snoc (fun _ ↦ 1) (-1))
      (fun i ↦ ?_) (by simp [h, Fin.prod_univ_castSucc]), ?_⟩
    · induction i using Fin.lastCases <;> simp
    have hlast : (if A.det < 0 then 2 * σ (n + 1 - 1) else 0) = 2 * σ n := by
      refine ite_eq_left_iff.2 fun hA' ↦ ?_
      rw [hdet, h, neg_one_mul, neg_neg_iff_pos, hprod.lt_iff_ne', not_not,
        Finset.prod_eq_zero_iff] at hA'
      obtain ⟨i, -, hi⟩ := hA'
      have hn : σ n ≤ 0 :=
        (A.toEuclideanLin.singularValues_antitone (Nat.lt_succ_iff.1 i.isLt)).trans_eq hi
      rw [Nat.add_sub_cancel, hn.antisymm (hσ n), mul_zero]
    rw [htr, hlast, ← hsum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp
    ring

/-- **The Kabsch–Umeyama rotation.** Some rotation `R ∈ SO(n)` attains the bound of
`Matrix.trace_mul_le_of_mem_specialOrthogonalGroup` on the trace of `A R`. -/
theorem exists_mem_specialOrthogonalGroup_trace_mul_eq (A : Matrix m m ℝ) :
    ∃ R ∈ specialOrthogonalGroup m ℝ,
      (A * R).trace = A.toEuclideanLin.kyFanSum (Fintype.card m) -
        if A.det < 0 then 2 * A.toEuclideanLin.singularValues (Fintype.card m - 1) else 0 := by
  let e := Fintype.equivFin m
  obtain ⟨R, hR, h⟩ := exists_specialOrthogonalGroup_trace_mul_eq_fin (A.submatrix e.symm e.symm)
  refine ⟨R.submatrix e e, mem_specialOrthogonalGroup_iff.2 ⟨submatrix_equiv_mem_unitary.2 hR.1,
    (det_submatrix_equiv_self e R).trans hR.2⟩, ?_⟩
  have hK : (A.submatrix e.symm e.symm).toEuclideanLin.kyFanSum = A.toEuclideanLin.kyFanSum := by
    ext n
    rw [LinearMap.kyFanSum_def, LinearMap.kyFanSum_def, singularValues_submatrix_equiv]
  rw [hK, singularValues_submatrix_equiv, det_submatrix_equiv_self] at h
  have hAR : (A.submatrix e.symm e.symm * R).submatrix e e = A * R.submatrix e e := by
    rw [← submatrix_mul_equiv _ _ _ e, submatrix_submatrix]
    simp
  rw [← h, ← hAR]
  exact e.sum_comp fun i ↦ (A.submatrix e.symm e.symm * R) i i

/-- **The largest trace over rotations.** For a real square matrix `A` the largest trace of `A R`
over the rotations `R ∈ SO(n)` is the sum of the singular values of `A` if `det A ≥ 0`, and this sum
minus twice the smallest singular value if `det A < 0`. -/
theorem isGreatest_trace_mul_specialOrthogonalGroup (A : Matrix m m ℝ) :
    IsGreatest (Set.range fun R : specialOrthogonalGroup m ℝ ↦ (A * (R : Matrix m m ℝ)).trace)
      (A.toEuclideanLin.kyFanSum (Fintype.card m) -
        if A.det < 0 then 2 * A.toEuclideanLin.singularValues (Fintype.card m - 1) else 0) := by
  obtain ⟨R, hR, h⟩ := A.exists_mem_specialOrthogonalGroup_trace_mul_eq
  exact ⟨⟨⟨R, hR⟩, h⟩, Set.forall_mem_range.2 fun Q ↦
    A.trace_mul_le_of_mem_specialOrthogonalGroup Q.property⟩

end Matrix
