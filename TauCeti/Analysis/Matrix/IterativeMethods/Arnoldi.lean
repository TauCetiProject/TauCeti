/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import TauCeti.LinearAlgebra.Matrix.Krylov

import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# The Arnoldi basis and the Arnoldi relation

For a square matrix `A` over `ℝ` or `ℂ` and a vector `b`, the Arnoldi vectors `q₀, q₁, …` are the
normalized Gram–Schmidt orthogonalization of `b, A b, A² b, …`. The first `j` of them span the
Krylov space `K_j(A, b)`. Let `Q_m` be the matrix with columns `q₀, …, q_(m-1)`. Then
`H_m = Q_mᴴ A Q_m` is upper Hessenberg and `A Q_m = Q_(m+1) E_m`, where `E_m = Q_(m+1)ᴴ A Q_m` is
`H_m` with one more row. This relation underlies the Arnoldi method for eigenvalues and the minimal
residual methods. For a Hermitian matrix `A` the `q_j` are the Lanczos vectors.

The vectors are defined for every index `j`. The *grade* of `b` is the dimension of `K_n(A, b)`, for
`n` the size of `A`. From the grade on, the Arnoldi vectors are `0`. The relation
`A Q_m = Q_(m+1) E_m` holds for every `m`, with zero columns of `Q_m` past the grade, while
`Q_mᴴ Q_m = 1` holds exactly when `m` is at most the grade, that is when `dim K_m(A, b) = m`.

## Main definitions

* `Matrix.lanczosVec A b j`: the `j`-th Arnoldi vector `q_j`.
* `Matrix.arnoldiBasis A b m`: the matrix `Q_m` with columns `q₀, …, q_(m-1)`.
* `Matrix.lanczosMatrix A b m`: the `m × m` matrix `H_m = Q_mᴴ A Q_m`.
* `Matrix.arnoldiMatrix A b m`: the `(m + 1) × m` matrix `E_m = Q_(m+1)ᴴ A Q_m`.

## Main results

* `Matrix.lanczosVec_spec`: the first `j` Arnoldi vectors span `K_j(A, b)`, the `j`-th one is
  nonzero exactly when `j` is below the grade, and `Q_mᴴ Q_m = 1` if `dim K_m(A, b) = m`. The parts
  are `Matrix.span_range_lanczosVec`, `Matrix.lanczosVec_ne_zero_iff` and
  `Matrix.conjTranspose_mul_arnoldiBasis_self_eq_one_iff`.
* `Matrix.arnoldiBasis_mulVec_conjTranspose_mulVec`: `Q_m Q_mᴴ v = v` for `v` in `K_m(A, b)`.
* `Matrix.exists_krylovColumns_eq_arnoldiBasis_mul`: the matrix with columns `b, A b, …, A^(m-1) b`
  is `Q_m R` with `R` upper triangular with positive diagonal.
* `Matrix.lanczosMatrix_isUpperHessenberg`: `H_m` is upper Hessenberg with nonnegative subdiagonal
  entries, positive if `dim K_m(A, b) = m`.
* `Matrix.arnoldi_relation`: `A Q_m = Q_(m+1) E_m`, and `A Q_m = Q_m H_m` if
  `K_(m+1)(A, b) = K_m(A, b)`. The parts are `Matrix.mul_arnoldiBasis` and
  `Matrix.mul_arnoldiBasis_of_krylov_succ_eq`.
* `Matrix.spectrum_lanczosMatrix_subset`: if `K_(m+1)(A, b) = K_m(A, b)` has dimension `m`, every
  eigenvalue of `H_m` is an eigenvalue of `A`.

## References

* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lecture 33: (33.3), p. 252,
  (33.6)–(33.7), p. 253, (33.9), p. 254, and Theorem 33.1, p. 255.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, Proposition 6.5 and
  (6.6)–(6.7), p. 161.
* B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>),
  `NASC/EigenvalueMethods/Arnoldi.lean`: the existence of an orthonormal Arnoldi frame at full
  dimension with upper Hessenberg compression. The argument for the zero entries, that `A q_j` lies
  in `K_(j+2)(A, b)`, is the same here.
-/

public section

open InnerProductSpace Module Submodule WithLp
open scoped ComplexOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-! ### The Arnoldi vectors -/

/-- The `j`-th Arnoldi vector `q_j` of a square matrix `A` and a vector `b`: the `j`-th vector,
counted from `0`, of the normalized Gram–Schmidt orthogonalization of `b, A b, A² b, …` for the
Euclidean inner product. It is `0` if `A ^ j b` depends linearly on the preceding vectors. For
Hermitian `A` these are the Lanczos vectors. -/
noncomputable def lanczosVec (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (j : ℕ) : ι → 𝕜 :=
  (gramSchmidtNormed 𝕜 (fun i : ℕ ↦ (toLp 2 ((A ^ i) *ᵥ b) : EuclideanSpace 𝕜 ι)) j).ofLp

/-- Unfolding lemma for `Matrix.lanczosVec`. -/
theorem lanczosVec_def (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (j : ℕ) :
    lanczosVec A b j =
      (gramSchmidtNormed 𝕜 (fun i : ℕ ↦ (toLp 2 ((A ^ i) *ᵥ b) : EuclideanSpace 𝕜 ι)) j).ofLp :=
  (rfl)

variable (A : Matrix ι ι 𝕜) (b : ι → 𝕜)

/-- The first Arnoldi vector is `b` divided by its Euclidean norm; it is `0` for `b = 0`. -/
theorem lanczosVec_zero :
    lanczosVec A b 0 = (‖(toLp 2 b : EuclideanSpace 𝕜 ι)‖ : 𝕜)⁻¹ • b := by
  have h := gramSchmidt_bot (𝕜 := 𝕜) fun i : ℕ ↦ (toLp 2 ((A ^ i) *ᵥ b) : EuclideanSpace 𝕜 ι)
  rw [bot_eq_zero, pow_zero, one_mulVec] at h
  rw [lanczosVec_def, gramSchmidtNormed, h, ofLp_smul, ofLp_toLp]

/-- The Krylov space `K_j(A, b)` is the image of the span of the first `j` vectors
`b, A b, A² b, …`, seen in Euclidean space. -/
private theorem map_span_image_Iio (j : ℕ) :
    (span 𝕜 ((fun i : ℕ ↦ (toLp 2 ((A ^ i) *ᵥ b) : EuclideanSpace 𝕜 ι)) '' Set.Iio j)).map
      (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).toLinearMap = krylov A b j := by
  simp only [map_span, krylov_def, ← Fin.range_val, ← Set.range_comp,
    Function.comp_def, LinearEquiv.coe_toLinearMap, WithLp.coe_linearEquiv]

/-- The first `j` Arnoldi vectors span the Krylov space `K_j(A, b)`. -/
theorem span_range_lanczosVec (j : ℕ) :
    span 𝕜 (Set.range fun i : Fin j ↦ lanczosVec A b i) = krylov A b j := by
  rw [← map_span_image_Iio, ← span_gramSchmidt_Iio, ← span_gramSchmidtNormed]
  simp only [map_span, ← Fin.range_val, ← Set.range_comp, Function.comp_def,
    LinearEquiv.coe_toLinearMap, WithLp.coe_linearEquiv, lanczosVec_def]

variable {A b}

/-- The `j`-th Arnoldi vector lies in `K_k(A, b)` for `j < k`. -/
theorem lanczosVec_mem_krylov {j k : ℕ} (hjk : j < k) : lanczosVec A b j ∈ krylov A b k := by
  rw [← span_range_lanczosVec]
  exact subset_span ⟨⟨j, hjk⟩, rfl⟩

/-- Different Arnoldi vectors are orthogonal. -/
theorem star_lanczosVec_dotProduct_of_ne {i j : ℕ} (hij : i ≠ j) :
    star (lanczosVec A b i) ⬝ᵥ lanczosVec A b j = 0 := by
  rw [dotProduct_comm, lanczosVec_def, lanczosVec_def, ← EuclideanSpace.inner_eq_star_dotProduct,
    gramSchmidtNormed, gramSchmidtNormed, inner_smul_left, inner_smul_right,
    gramSchmidt_orthogonal 𝕜 _ hij, mul_zero, mul_zero]

/-- A nonzero Arnoldi vector is a unit vector. -/
theorem star_lanczosVec_dotProduct_self {j : ℕ} (hj : lanczosVec A b j ≠ 0) :
    star (lanczosVec A b j) ⬝ᵥ lanczosVec A b j = 1 := by
  rw [lanczosVec_def, ne_eq, ofLp_eq_zero] at hj
  rw [dotProduct_comm, lanczosVec_def, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K, gramSchmidtNormed_unit_length' hj, RCLike.ofReal_one, one_pow]

/-- The `i`-th Arnoldi vector is orthogonal to `K_i(A, b)`. -/
theorem star_lanczosVec_dotProduct_eq_zero_of_mem_krylov {i : ℕ} {v : ι → 𝕜}
    (hv : v ∈ krylov A b i) : star (lanczosVec A b i) ⬝ᵥ v = 0 := by
  rw [← span_range_lanczosVec] at hv
  induction hv using span_induction with
  | mem v hv =>
    obtain ⟨j, rfl⟩ := hv
    exact star_lanczosVec_dotProduct_of_ne j.isLt.ne'
  | zero => exact dotProduct_zero _
  | add v w _ _ hv hw => rw [dotProduct_add, hv, hw, add_zero]
  | smul c v _ hv => rw [dotProduct_smul, hv, smul_zero]

/-- The `j`-th Arnoldi vector is zero exactly when the Krylov spaces stop growing at `j`. -/
theorem lanczosVec_eq_zero_iff_krylov_succ_eq {j : ℕ} :
    lanczosVec A b j = 0 ↔ krylov A b (j + 1) = krylov A b j := by
  refine ⟨fun h ↦ le_antisymm ?_ (krylov_mono A b j.le_succ), fun h ↦ ?_⟩
  · rw [← span_range_lanczosVec, span_le]
    rintro _ ⟨i, rfl⟩
    rcases (Nat.lt_succ_iff.1 i.isLt).lt_or_eq with hi | hi
    · exact lanczosVec_mem_krylov hi
    · simp [hi, h]
  · by_contra hne
    have h0 := star_lanczosVec_dotProduct_eq_zero_of_mem_krylov
      (h ▸ lanczosVec_mem_krylov (A := A) (b := b) j.lt_succ_self)
    exact one_ne_zero ((star_lanczosVec_dotProduct_self hne).symm.trans h0)

/-- The `j`-th Arnoldi vector is nonzero exactly when `j` is below the grade of `b`, the dimension
of `K_n(A, b)` for `n` the size of `A`. -/
theorem lanczosVec_ne_zero_iff {j : ℕ} :
    lanczosVec A b j ≠ 0 ↔ j < finrank 𝕜 (krylov A b (Fintype.card ι)) := by
  rw [← not_le, not_iff_not, lanczosVec_eq_zero_iff_krylov_succ_eq]
  refine ⟨fun h ↦ ?_, krylov_succ_eq_of_finrank_le⟩
  have hfin := congrArg (fun K : Submodule 𝕜 (ι → 𝕜) ↦ finrank 𝕜 K) h
  simp only [finrank_krylov A b (j + 1), finrank_krylov A b j] at hfin
  omega

/-- `A ^ j b` is a positive multiple of the `j`-th Arnoldi vector up to an element of
`K_j(A, b)`. -/
private theorem exists_pos_pow_mulVec_sub_smul_lanczosVec_mem (j : ℕ) :
    ∃ r : 𝕜, 0 < r ∧ (A ^ j) *ᵥ b - r • lanczosVec A b j ∈ krylov A b j := by
  set f := fun i : ℕ ↦ (toLp 2 ((A ^ i) *ᵥ b) : EuclideanSpace 𝕜 ι)
  obtain ⟨r, hr, hrf⟩ : ∃ r : 𝕜, 0 < r ∧ r • gramSchmidtNormed 𝕜 f j = gramSchmidt 𝕜 f j := by
    rcases eq_or_ne (gramSchmidt 𝕜 f j) 0 with h0 | h0
    · exact ⟨1, one_pos, by simp [gramSchmidtNormed, h0]⟩
    · exact ⟨‖gramSchmidt 𝕜 f j‖, RCLike.ofReal_pos.2 (norm_pos_iff.2 h0),
        smul_inv_smul₀ (RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)) _⟩
  have hmem : f j - gramSchmidt 𝕜 f j ∈ span 𝕜 (f '' Set.Iio j) := by
    rw [gramSchmidt_def, sub_sub_cancel, ← span_gramSchmidt_Iio]
    exact sum_mem fun i hi ↦ span_mono (Set.singleton_subset_iff.2
      (Set.mem_image_of_mem _ (Finset.mem_Iio.1 hi))) (starProjection_apply_mem _ _)
  refine ⟨r, hr, ?_⟩
  rw [← map_span_image_Iio]
  refine ⟨_, hmem, ?_⟩
  simp only [← hrf, lanczosVec_def, LinearEquiv.coe_toLinearMap, WithLp.coe_linearEquiv, ofLp_sub,
    ofLp_smul, f]

/-! ### The matrix of Arnoldi vectors -/

/-- The matrix `Q_m` whose columns are the first `m` Arnoldi vectors. -/
noncomputable def arnoldiBasis (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (m : ℕ) : Matrix ι (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ lanczosVec A b j i

/-- The entry `(i, j)` of `Q_m` is the `i`-th coordinate of the `j`-th Arnoldi vector. -/
@[simp]
theorem arnoldiBasis_apply (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (m : ℕ) (i : ι) (j : Fin m) :
    arnoldiBasis A b m i j = lanczosVec A b j i :=
  (rfl)

/-- The `j`-th column of `Q_m` is the `j`-th Arnoldi vector. -/
@[simp]
theorem col_arnoldiBasis (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (m : ℕ) (j : Fin m) :
    (arnoldiBasis A b m).col j = lanczosVec A b j :=
  (rfl)

/-- The entries of `Q_mᴴ M` are the Euclidean inner products of the Arnoldi vectors with the
columns of `M`. -/
theorem conjTranspose_arnoldiBasis_mul_apply {κ : Type*} (m : ℕ) (M : Matrix ι κ 𝕜) (i : Fin m)
    (j : κ) : ((arnoldiBasis A b m)ᴴ * M) i j = star (lanczosVec A b i) ⬝ᵥ M.col j := by
  simp only [Matrix.mul_apply, conjTranspose_apply, arnoldiBasis_apply, dotProduct, Pi.star_apply,
    col_apply]

/-- The entries of `Q_mᴴ v` are the Euclidean inner products of the Arnoldi vectors with `v`. -/
theorem conjTranspose_arnoldiBasis_mulVec_apply (m : ℕ) (v : ι → 𝕜) (i : Fin m) :
    ((arnoldiBasis A b m)ᴴ *ᵥ v) i = star (lanczosVec A b i) ⬝ᵥ v := by
  simp only [mulVec, dotProduct, conjTranspose_apply, arnoldiBasis_apply, Pi.star_apply]

/-- `Q_m Q_mᴴ` fixes every vector of `K_m(A, b)`. -/
theorem arnoldiBasis_mulVec_conjTranspose_mulVec {m : ℕ} {v : ι → 𝕜} (hv : v ∈ krylov A b m) :
    arnoldiBasis A b m *ᵥ ((arnoldiBasis A b m)ᴴ *ᵥ v) = v := by
  rw [← span_range_lanczosVec] at hv
  induction hv using span_induction with
  | mem v hv =>
    obtain ⟨j, rfl⟩ := hv
    have h : (arnoldiBasis A b m)ᴴ *ᵥ lanczosVec A b j =
        Pi.single j (star (lanczosVec A b j) ⬝ᵥ lanczosVec A b j) := by
      ext i
      rw [conjTranspose_arnoldiBasis_mulVec_apply]
      rcases eq_or_ne i j with rfl | hij
      · rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hij, star_lanczosVec_dotProduct_of_ne (Fin.val_ne_of_ne hij)]
    rw [h, mulVec_single, col_arnoldiBasis]
    rcases eq_or_ne (lanczosVec A b j) 0 with h0 | h0
    · simp [h0]
    · simp [star_lanczosVec_dotProduct_self h0]
  | zero => simp
  | add v w _ _ hv hw => rw [mulVec_add, mulVec_add, hv, hw]
  | smul c v _ hv => rw [mulVec_smul, mulVec_smul, hv]

/-- If the columns of `M` lie in `K_m(A, b)`, then `M = Q_m (Q_mᴴ M)`. -/
theorem arnoldiBasis_mul_conjTranspose_mul {κ : Type*} {m : ℕ} {M : Matrix ι κ 𝕜}
    (hM : ∀ j, M.col j ∈ krylov A b m) :
    arnoldiBasis A b m * ((arnoldiBasis A b m)ᴴ * M) = M :=
  Matrix.ext_col fun j ↦ by
    rw [col_mul_eq_mulVec_col, col_mul_eq_mulVec_col,
      arnoldiBasis_mulVec_conjTranspose_mulVec (hM j)]

variable (A b)

/-- The first `m` Arnoldi vectors are orthonormal if and only if `K_m(A, b)` has dimension `m`. -/
theorem conjTranspose_mul_arnoldiBasis_self_eq_one_iff {m : ℕ} :
    (arnoldiBasis A b m)ᴴ * arnoldiBasis A b m = 1 ↔ finrank 𝕜 (krylov A b m) = m := by
  rw [finrank_krylov, min_eq_left_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Nat.zero_le _
    have hlast := congrFun (congrFun h ⟨m - 1, by omega⟩) ⟨m - 1, by omega⟩
    rw [conjTranspose_arnoldiBasis_mul_apply, col_arnoldiBasis, one_apply_eq] at hlast
    have hne : lanczosVec A b (m - 1) ≠ 0 := fun h0 ↦ by simp [h0] at hlast
    have := lanczosVec_ne_zero_iff.1 hne
    omega
  · rw [conjTranspose_arnoldiBasis_mul_apply, col_arnoldiBasis]
    rcases eq_or_ne i j with rfl | hij
    · rw [one_apply_eq, star_lanczosVec_dotProduct_self
        (lanczosVec_ne_zero_iff.2 (i.isLt.trans_le h))]
    · rw [one_apply_ne hij, star_lanczosVec_dotProduct_of_ne (Fin.val_ne_of_ne hij)]

/-- **The Arnoldi basis.** The first `j` Arnoldi vectors span `K_j(A, b)` for every `j`; the `j`-th
Arnoldi vector is nonzero exactly when `j` is below the grade of `b`, the dimension of `K_n(A, b)`
for `n` the size of `A`; and if `K_m(A, b)` has dimension `m`, the first `m` of them are
orthonormal. -/
theorem lanczosVec_spec :
    (∀ j : ℕ, span 𝕜 (Set.range fun i : Fin j ↦ lanczosVec A b i) = krylov A b j) ∧
      (∀ j : ℕ, lanczosVec A b j ≠ 0 ↔ j < finrank 𝕜 (krylov A b (Fintype.card ι))) ∧
      ∀ m : ℕ, finrank 𝕜 (krylov A b m) = m →
        (arnoldiBasis A b m)ᴴ * arnoldiBasis A b m = 1 :=
  ⟨span_range_lanczosVec A b, fun _ ↦ lanczosVec_ne_zero_iff,
    fun _ ↦ (conjTranspose_mul_arnoldiBasis_self_eq_one_iff A b).2⟩

/-- **The QR factorization of the Krylov matrix.** The matrix with columns `b, A b, …, A^(m-1) b`
is `Q_m R` with `R` upper triangular with positive diagonal. This holds for every `m`; past the
grade of `b` the corresponding columns of `Q_m` are zero, and the rows of `R` that multiply them are
arbitrary. -/
theorem exists_krylovColumns_eq_arnoldiBasis_mul (m : ℕ) :
    ∃ R : Matrix (Fin m) (Fin m) 𝕜, R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧
      Matrix.of (fun i (j : Fin m) ↦ (A ^ (j : ℕ) *ᵥ b) i) = arnoldiBasis A b m * R := by
  classical
  set M : Matrix ι (Fin m) 𝕜 := Matrix.of fun i (j : Fin m) ↦ (A ^ (j : ℕ) *ᵥ b) i
  have hcol (j : Fin m) : M.col j = A ^ (j : ℕ) *ᵥ b :=
    funext fun i ↦ of_apply _ i j
  -- The rows of `R` that multiply a zero column of `Q_m` are free; put `1` on their diagonal.
  let d : Fin m → 𝕜 := fun i ↦ if lanczosVec A b i = 0 then 1 else 0
  have hd : arnoldiBasis A b m * diagonal d = 0 := by
    ext i j
    rw [mul_diagonal, arnoldiBasis_apply]
    by_cases h : lanczosVec A b j = 0 <;> simp [d, h]
  refine ⟨(arnoldiBasis A b m)ᴴ * M + diagonal d, fun i j (hij : j < i) ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [Matrix.add_apply, diagonal_apply_ne _ hij.ne', add_zero,
      conjTranspose_arnoldiBasis_mul_apply, hcol]
    exact star_lanczosVec_dotProduct_eq_zero_of_mem_krylov (pow_mulVec_mem_krylov hij)
  · rw [Matrix.add_apply, diagonal_apply_eq, conjTranspose_arnoldiBasis_mul_apply, hcol]
    by_cases h0 : lanczosVec A b i = 0
    · simp [d, h0]
    · obtain ⟨r, hr, hmem⟩ := exists_pos_pow_mulVec_sub_smul_lanczosVec_mem (A := A) (b := b) i
      have h := star_lanczosVec_dotProduct_eq_zero_of_mem_krylov hmem
      rw [dotProduct_sub, dotProduct_smul, star_lanczosVec_dotProduct_self h0, sub_eq_zero] at h
      simpa [d, h0, h] using hr
  · rw [Matrix.mul_add, hd, add_zero,
      arnoldiBasis_mul_conjTranspose_mul fun j ↦ hcol j ▸ pow_mulVec_mem_krylov j.isLt]

/-! ### The Arnoldi matrices -/

/-- The `m × m` matrix `H_m` of the Euclidean inner products of `q_i` with `A q_j`, for the first
`m` Arnoldi vectors. It represents the compression of `A` to `K_m(A, b)` if `dim K_m(A, b) = m`; its
eigenvalues are then the Ritz values of `A`. For Hermitian `A` it is the Lanczos matrix. -/
noncomputable def lanczosMatrix (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (m : ℕ) :
    Matrix (Fin m) (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ star (lanczosVec A b i) ⬝ᵥ (A *ᵥ lanczosVec A b j)

/-- The extended `(m + 1) × m` matrix `E_m` of the Euclidean inner products of `q_i` with `A q_j`,
for `i ≤ m` and `j < m`. -/
noncomputable def arnoldiMatrix (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ star (lanczosVec A b i) ⬝ᵥ (A *ᵥ lanczosVec A b j)

/-- The entry `(i, j)` of `H_m` is the Euclidean inner product of `q_i` with `A q_j`. -/
@[simp]
theorem lanczosMatrix_apply (m : ℕ) (i j : Fin m) :
    lanczosMatrix A b m i j = star (lanczosVec A b i) ⬝ᵥ (A *ᵥ lanczosVec A b j) :=
  (rfl)

/-- The entry `(i, j)` of `E_m` is the Euclidean inner product of `q_i` with `A q_j`. -/
@[simp]
theorem arnoldiMatrix_apply (m : ℕ) (i : Fin (m + 1)) (j : Fin m) :
    arnoldiMatrix A b m i j = star (lanczosVec A b i) ⬝ᵥ (A *ᵥ lanczosVec A b j) :=
  (rfl)

/-- `H_m = Q_mᴴ A Q_m`. -/
theorem lanczosMatrix_eq (m : ℕ) :
    lanczosMatrix A b m = (arnoldiBasis A b m)ᴴ * (A * arnoldiBasis A b m) := by
  ext i j
  rw [lanczosMatrix_apply, conjTranspose_arnoldiBasis_mul_apply, col_mul_eq_mulVec_col,
    col_arnoldiBasis]

/-- `E_m = Q_(m+1)ᴴ A Q_m`. -/
theorem arnoldiMatrix_eq (m : ℕ) :
    arnoldiMatrix A b m = (arnoldiBasis A b (m + 1))ᴴ * (A * arnoldiBasis A b m) := by
  ext i j
  rw [arnoldiMatrix_apply, conjTranspose_arnoldiBasis_mul_apply, col_mul_eq_mulVec_col,
    col_arnoldiBasis]

/-- The leading `m × m` block of `E_m` is `H_m`. -/
theorem arnoldiMatrix_castSucc (m : ℕ) (i j : Fin m) :
    arnoldiMatrix A b m (Fin.castSucc i) j = lanczosMatrix A b m i j := by
  rw [arnoldiMatrix_apply, lanczosMatrix_apply, Fin.val_castSucc]

variable {A b}

/-- `A q_j` is orthogonal to `q_i` for `i > j + 1`. -/
theorem star_lanczosVec_dotProduct_mulVec_eq_zero {i j : ℕ} (hij : j + 1 < i) :
    star (lanczosVec A b i) ⬝ᵥ (A *ᵥ lanczosVec A b j) = 0 :=
  star_lanczosVec_dotProduct_eq_zero_of_mem_krylov <|
    krylov_mono A b hij (mulVec_mem_krylov_succ (lanczosVec_mem_krylov j.lt_succ_self))

/-- The inner product of `q_(j+1)` with `A q_j` is a positive multiple of the squared norm of
`q_(j+1)`. -/
private theorem exists_pos_star_lanczosVec_succ_dotProduct_mulVec (j : ℕ) :
    ∃ c : 𝕜, 0 < c ∧ star (lanczosVec A b (j + 1)) ⬝ᵥ (A *ᵥ lanczosVec A b j) =
      c * (star (lanczosVec A b (j + 1)) ⬝ᵥ lanczosVec A b (j + 1)) := by
  obtain ⟨r, hr, hmem⟩ := exists_pos_pow_mulVec_sub_smul_lanczosVec_mem (A := A) (b := b) j
  obtain ⟨s, hs, hmem'⟩ :=
    exists_pos_pow_mulVec_sub_smul_lanczosVec_mem (A := A) (b := b) (j + 1)
  have h := star_lanczosVec_dotProduct_eq_zero_of_mem_krylov (mulVec_mem_krylov_succ hmem)
  have h' := star_lanczosVec_dotProduct_eq_zero_of_mem_krylov hmem'
  rw [mulVec_sub, mulVec_mulVec, ← pow_succ', mulVec_smul, dotProduct_sub, dotProduct_smul,
    sub_eq_zero, smul_eq_mul] at h
  rw [dotProduct_sub, dotProduct_smul, sub_eq_zero, smul_eq_mul, h] at h'
  refine ⟨r⁻¹ * s, mul_pos (RCLike.inv_pos_of_pos hr) hs, ?_⟩
  rw [mul_assoc, ← h', inv_mul_cancel_left₀ hr.ne']

/-- The inner product of `q_(j+1)` with `A q_j` is real and nonnegative. -/
theorem star_lanczosVec_succ_dotProduct_mulVec_nonneg (j : ℕ) :
    0 ≤ star (lanczosVec A b (j + 1)) ⬝ᵥ (A *ᵥ lanczosVec A b j) := by
  obtain ⟨c, hc, h⟩ := exists_pos_star_lanczosVec_succ_dotProduct_mulVec (A := A) (b := b) j
  exact h ▸ mul_nonneg hc.le (dotProduct_star_self_nonneg _)

/-- The inner product of `q_(j+1)` with `A q_j` is positive exactly when `j + 1` is below the grade
of `b`, the dimension of `K_n(A, b)` for `n` the size of `A`. -/
theorem star_lanczosVec_succ_dotProduct_mulVec_pos_iff {j : ℕ} :
    0 < star (lanczosVec A b (j + 1)) ⬝ᵥ (A *ᵥ lanczosVec A b j) ↔
      j + 1 < finrank 𝕜 (krylov A b (Fintype.card ι)) := by
  obtain ⟨c, hc, h⟩ := exists_pos_star_lanczosVec_succ_dotProduct_mulVec (A := A) (b := b) j
  rw [h, ← lanczosVec_ne_zero_iff]
  refine ⟨fun hpos h0 ↦ by simp [h0] at hpos, fun h0 ↦ ?_⟩
  rwa [star_lanczosVec_dotProduct_self h0, mul_one]

variable (A b)

/-- **The Arnoldi matrix is upper Hessenberg.** For every `m`, the matrix `H_m` is upper Hessenberg
with real nonnegative subdiagonal entries; they are positive if `K_m(A, b)` has dimension `m`. -/
theorem lanczosMatrix_isUpperHessenberg (m : ℕ) :
    (lanczosMatrix A b m).IsUpperHessenberg ∧
      (∀ i j : Fin m, i.val = j.val + 1 → 0 ≤ lanczosMatrix A b m i j) ∧
      (finrank 𝕜 (krylov A b m) = m →
        ∀ i j : Fin m, i.val = j.val + 1 → 0 < lanczosMatrix A b m i j) := by
  refine ⟨isUpperHessenberg_fin_iff.2 fun i j hij ↦ star_lanczosVec_dotProduct_mulVec_eq_zero hij,
    fun i j hij ↦ ?_, fun hm i j hij ↦ ?_⟩ <;> rw [lanczosMatrix_apply, hij]
  · exact star_lanczosVec_succ_dotProduct_mulVec_nonneg _
  · rw [finrank_krylov, min_eq_left_iff] at hm
    exact star_lanczosVec_succ_dotProduct_mulVec_pos_iff.2 (hij ▸ i.isLt.trans_le hm)

/-- `A Q_m = Q_(m+1) E_m` for every `m`. -/
theorem mul_arnoldiBasis (m : ℕ) :
    A * arnoldiBasis A b m = arnoldiBasis A b (m + 1) * arnoldiMatrix A b m := by
  rw [arnoldiMatrix_eq, arnoldiBasis_mul_conjTranspose_mul]
  intro j
  rw [col_mul_eq_mulVec_col, col_arnoldiBasis]
  exact mulVec_mem_krylov_succ (lanczosVec_mem_krylov j.isLt)

variable {A b}

/-- If `K_(m+1)(A, b) = K_m(A, b)`, then `A Q_m = Q_m H_m`. -/
theorem mul_arnoldiBasis_of_krylov_succ_eq {m : ℕ} (h : krylov A b (m + 1) = krylov A b m) :
    A * arnoldiBasis A b m = arnoldiBasis A b m * lanczosMatrix A b m := by
  rw [lanczosMatrix_eq, arnoldiBasis_mul_conjTranspose_mul]
  intro j
  rw [col_mul_eq_mulVec_col, col_arnoldiBasis]
  exact mulVec_mem_krylov_of_krylov_succ_eq h (lanczosVec_mem_krylov j.isLt)

/-- If `K_m(A, b)` has dimension `m` and `K_(m+1)(A, b) = K_m(A, b)`, every eigenvalue of `H_m` is
an eigenvalue of `A`. -/
theorem spectrum_lanczosMatrix_subset {m : ℕ} (hm : finrank 𝕜 (krylov A b m) = m)
    (hinv : krylov A b (m + 1) = krylov A b m) :
    spectrum 𝕜 (lanczosMatrix A b m) ⊆ spectrum 𝕜 A :=
  spectrum_subset_of_mul_eq_mul
    (mulVec_injective_of_mul_eq_one ((conjTranspose_mul_arnoldiBasis_self_eq_one_iff A b).2 hm))
    (mul_arnoldiBasis_of_krylov_succ_eq hinv)

variable (A b)

/-- **The Arnoldi relation.** For every `m`, `A Q_m = Q_(m+1) E_m`, and the entries of `E_m` more
than one below the diagonal vanish. If `K_(m+1)(A, b) = K_m(A, b)`, then `A Q_m = Q_m H_m`. -/
theorem arnoldi_relation (m : ℕ) :
    A * arnoldiBasis A b m = arnoldiBasis A b (m + 1) * arnoldiMatrix A b m ∧
      (∀ (i : Fin (m + 1)) (j : Fin m), j.val + 1 < i.val → arnoldiMatrix A b m i j = 0) ∧
      (krylov A b (m + 1) = krylov A b m →
        A * arnoldiBasis A b m = arnoldiBasis A b m * lanczosMatrix A b m) :=
  ⟨mul_arnoldiBasis A b m,
    fun i j hij ↦ (arnoldiMatrix_apply A b m i j).trans
      (star_lanczosVec_dotProduct_mulVec_eq_zero hij),
    mul_arnoldiBasis_of_krylov_succ_eq⟩

end Matrix
