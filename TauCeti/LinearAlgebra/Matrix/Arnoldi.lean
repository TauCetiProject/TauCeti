/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import TauCeti.LinearAlgebra.Matrix.Hessenberg.Basic
public import TauCeti.LinearAlgebra.Matrix.Krylov
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Unitriangular
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# The Arnoldi process

For a square matrix `A` over an `RCLike` field and a vector `b`, the Arnoldi vectors
`q₀, q₁, …` are the Gram–Schmidt orthonormalization of the Krylov sequence `b, A b, A² b, …`
(`Matrix.lanczosVec`). For a Hermitian matrix they are the Lanczos vectors, which explains the
name. Mathlib's Gram–Schmidt returns `0` at a vector that depends on the earlier ones, so `q_j` is
nonzero exactly when `j` is below the *grade* `g = dim K_n(A, b)` of `b`
(`Matrix.lanczosVec_ne_zero_iff`). Only the statements about orthonormality, positivity, the
closed Arnoldi relation and eigenvalues carry a hypothesis on the grade; the others hold for every
`m`, with zero columns past the grade.

The matrix `Q_m = arnoldiBasis A b m` has the first `m` Arnoldi vectors as columns. Its columns
span the Krylov space `K_m(A, b)` (`Matrix.span_lanczosVec`), and they are orthonormal,
`Q_mᴴ Q_m = 1`, when `dim K_m(A, b) = m`. The Krylov matrix with columns `b, A b, …, A^(m−1) b`
is `Q_m R_m` with `R_m` upper triangular with positive diagonal; when `dim K_m(A, b) = m`, so that
the columns of `Q_m` are orthonormal, this is its QR factorization.

The matrix `H⁺_m = arnoldiMatrix A b m = (q_i* A q_j)` of size `(m + 1) × m` satisfies the
*Arnoldi relation* `A Q_m = Q_(m+1) H⁺_m` (`Matrix.mul_arnoldiBasis`). Its leading `m × m` block
`H_m = lanczosMatrix A b m` is upper Hessenberg, with real nonnegative subdiagonal entries that
are positive when `dim K_m(A, b) = m`. When the Krylov space `K_m(A, b)` is invariant under `A`
the relation closes up, `A Q_m = Q_m H_m`; if moreover `dim K_m(A, b) = m`, every eigenvalue of
`H_m` is an eigenvalue of `A`. In general `H_m` is the compression of `A` to `K_m(A, b)` in
the coordinates of the Arnoldi vectors: `Q_mᴴ A v = H_m Q_mᴴ v` for every `v ∈ K_m(A, b)`, even
when `A v` leaves `K_m(A, b)`. Hence, for `m ≥ 1`, `Q_mᴴ p(A) b = ‖b‖ p(H_m) e₀` for every
polynomial `p` of degree at most `m`.
These are the foundations of the Arnoldi method for eigenvalues and of the GMRES method, whose
iterates are computed from the small Hessenberg matrix `H⁺_m`.

## Main definitions

* `Matrix.lanczosVec A b j`: the `j`-th Arnoldi vector `q_j`.
* `Matrix.arnoldiBasis A b m`: the matrix `Q_m` with columns `q₀, …, q_(m−1)`.
* `Matrix.arnoldiMatrix A b m`: the extended Hessenberg matrix `H⁺_m = Q_(m+1)ᴴ A Q_m`.
* `Matrix.lanczosMatrix A b m`: the Hessenberg matrix `H_m = Q_mᴴ A Q_m`.

## Main results

* `Matrix.lanczosVec_zero`: the first Arnoldi vector is `b / ‖b‖` (and `0` when `b = 0`).
* `Matrix.span_lanczosVec`: the first `j` Arnoldi vectors span `K_j(A, b)`.
* `Matrix.sub_mem_krylov_iff_exists_arnoldiBasis_mulVec`: Arnoldi coordinates parametrize
  every translate of the Krylov space.
* `Matrix.lanczosVec_ne_zero_iff`: `q_j ≠ 0` exactly when `j` is below the grade of `b`.
* `Matrix.conjTranspose_arnoldiBasis_mul_arnoldiBasis`: `Q_mᴴ Q_m = 1` when `dim K_m(A, b) = m`.
* `Matrix.arnoldiBasis_mulVec_conjTranspose_mulVec`: `Q_m Q_mᴴ v = v` for `v ∈ K_m(A, b)`.
* `Matrix.arnoldiBasis_mulVec_mem_krylov`: every linear combination of the basis columns
  belongs to the Krylov space.
* `Matrix.exists_krylovColumns_eq_arnoldiBasis_mul`: the Krylov matrix is `Q_m R_m` with `R_m`
  upper triangular with positive diagonal.
* `Matrix.lanczosVec_eq_of_mem_krylov`: a unit vector of `K_(j+1)(A, b)` orthogonal to
  `K_j(A, b)` with positive pairing against `A^j b` is the Arnoldi vector `q_j`.
* `Matrix.mul_arnoldiBasis`: the Arnoldi relation `A Q_m = Q_(m+1) H⁺_m`.
* `Matrix.mul_arnoldiBasis_of_krylov_succ_eq`: `A Q_m = Q_m H_m` when `K_(m+1) = K_m`.
* `Matrix.lanczosMatrix_isUpperHessenberg`: `H_m` is upper Hessenberg.
* `Matrix.lanczosMatrix_apply_nonneg_of_eq_succ`, `Matrix.lanczosMatrix_apply_pos_of_eq_succ`:
  the subdiagonal entries of `H_m` are real and nonnegative, and positive when
  `dim K_m(A, b) = m`, so that `H_m` is then unreduced
  (`Matrix.lanczosMatrix_isUnreducedHessenberg`).
* `Matrix.PosDef.lanczosMatrix`: `H_m` is positive definite when `A` is and `dim K_m(A, b) = m`.
* `Matrix.conjTranspose_arnoldiBasis_mulVec_self`: `Q_(m+1)ᴴ b = ‖b‖ e₀`.
* `Matrix.star_dotProduct_mulVec_conjTranspose_arnoldiBasis`: the starting vector tests the
  first diagonal entry in Arnoldi coordinates.
* `Matrix.conjTranspose_arnoldiBasis_mulVec_pow_mulVec`: `Q_mᴴ A^j b = H_m^j Q_mᴴ b`
  whenever `K_j(A, b) ≤ K_m(A, b)`.
* `Matrix.conjTranspose_arnoldiBasis_mulVec_aeval_mulVec`: `Q_mᴴ p(A) b = p(H_m) Q_mᴴ b` for
  `deg p ≤ m`.
* `Matrix.spectrum_lanczosMatrix_subset`: at an invariant Krylov space of dimension `m`, every
  eigenvalue of `H_m` is an eigenvalue of `A`.

## References

* L. N. Trefethen, D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lecture 33, (33.3)–(33.13)
  and Theorem 33.1.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §6.3,
  Proposition 6.5 and (6.6)–(6.7).
-/

public section

open InnerProductSpace Module Submodule
open scoped ComplexOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- The `j`-th Arnoldi vector `q_j` of `A` and `b`: the Gram–Schmidt orthonormalization of the
Krylov sequence `b, A b, A² b, …`, computed in Euclidean space. Mathlib's Gram–Schmidt returns `0`
at a vector that depends on the earlier ones, so `q_j = 0` exactly when `j` is at least the grade
of `b`. For a Hermitian `A` these are the Lanczos vectors. -/
noncomputable def lanczosVec (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (j : ℕ) : ι → 𝕜 :=
  (gramSchmidtNormed 𝕜
    (fun i : ℕ ↦ (WithLp.toLp 2 ((A ^ i) *ᵥ b) : EuclideanSpace 𝕜 ι)) j).ofLp

/-- The matrix `Q_m` whose columns are the first `m` Arnoldi vectors `q₀, …, q_(m−1)`. -/
noncomputable def arnoldiBasis (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (m : ℕ) : Matrix ι (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ lanczosVec A b j i

/-- The extended Hessenberg matrix `H⁺_m = (q_i* A q_j)` of size `(m + 1) × m`. -/
noncomputable def arnoldiMatrix (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ star (lanczosVec A b i) ⬝ᵥ (A *ᵥ lanczosVec A b j)

/-- The Hessenberg matrix `H_m = (q_i* A q_j)` of size `m × m`, the leading block of `H⁺_m`. For
a Hermitian `A` it is the tridiagonal Lanczos matrix. -/
noncomputable def lanczosMatrix (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (m : ℕ) :
    Matrix (Fin m) (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ star (lanczosVec A b i) ⬝ᵥ (A *ᵥ lanczosVec A b j)

variable {A : Matrix ι ι 𝕜} {b : ι → 𝕜}

/-- Unfolding lemma for `Matrix.lanczosVec`. -/
theorem lanczosVec_def (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (j : ℕ) :
    lanczosVec A b j = (gramSchmidtNormed 𝕜
      (fun i : ℕ ↦ (WithLp.toLp 2 ((A ^ i) *ᵥ b) : EuclideanSpace 𝕜 ι)) j).ofLp :=
  (rfl)

/-- The `j`-th column of `Q_m` is the `j`-th Arnoldi vector. -/
@[simp]
theorem col_arnoldiBasis (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (m : ℕ) (j : Fin m) :
    (arnoldiBasis A b m).col j = lanczosVec A b j :=
  (rfl)

@[simp]
theorem arnoldiBasis_apply (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (m : ℕ) (i : ι) (j : Fin m) :
    arnoldiBasis A b m i j = lanczosVec A b j i :=
  (rfl)

@[simp]
theorem arnoldiMatrix_apply (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (m : ℕ) (i : Fin (m + 1))
    (j : Fin m) :
    arnoldiMatrix A b m i j = star (lanczosVec A b i) ⬝ᵥ (A *ᵥ lanczosVec A b j) :=
  (rfl)

@[simp]
theorem lanczosMatrix_apply (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (m : ℕ) (i j : Fin m) :
    lanczosMatrix A b m i j = star (lanczosVec A b i) ⬝ᵥ (A *ᵥ lanczosVec A b j) :=
  (rfl)

/-- The leading `m × m` block of `H⁺_m` is `H_m`. -/
theorem arnoldiMatrix_castSucc (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (m : ℕ) (i j : Fin m) :
    arnoldiMatrix A b m (Fin.castSucc i) j = lanczosMatrix A b m i j :=
  (rfl)

/-! ### Transfer to Euclidean space -/

/-- The Krylov sequence `b, A b, A² b, …` as vectors of Euclidean space. -/
private noncomputable def krylovSeq (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (i : ℕ) :
    EuclideanSpace 𝕜 ι :=
  WithLp.toLp 2 ((A ^ i) *ᵥ b)

private theorem ofLp_krylovSeq (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (i : ℕ) :
    (krylovSeq A b i).ofLp = (A ^ i) *ᵥ b :=
  (rfl)

private theorem toLp_lanczosVec (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (j : ℕ) :
    WithLp.toLp 2 (lanczosVec A b j) = gramSchmidtNormed 𝕜 (krylovSeq A b) j := by
  rw [lanczosVec_def, WithLp.toLp_ofLp]
  -- The two sides differ only by unfolding the private `krylovSeq`.
  rfl

private theorem map_span_krylovSeq (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (j : ℕ) :
    (span 𝕜 (krylovSeq A b '' Set.Iio j)).map (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).toLinearMap =
      krylov A b j := by
  rw [Submodule.map_span, ← Set.image_comp, ← Fin.range_val, ← Set.range_comp, krylov_def]
  simp [Function.comp_def, WithLp.coe_linearEquiv, ofLp_krylovSeq]

private theorem mem_span_krylovSeq_iff {j : ℕ} {x : EuclideanSpace 𝕜 ι} :
    x ∈ span 𝕜 (krylovSeq A b '' Set.Iio j) ↔ x.ofLp ∈ krylov A b j := by
  rw [← map_span_krylovSeq, Submodule.mem_map_equiv, WithLp.coe_symm_linearEquiv,
    WithLp.toLp_ofLp]

/-! ### The Arnoldi basis -/

/-- The first Arnoldi vector is `b` normalized, `q₀ = ‖b‖⁻¹ b`; it is `0` when `b = 0`. -/
@[simp]
theorem lanczosVec_zero (A : Matrix ι ι 𝕜) (b : ι → 𝕜) :
    lanczosVec A b 0 = (‖(WithLp.toLp 2 b : EuclideanSpace 𝕜 ι)‖ : 𝕜)⁻¹ • b := by
  rw [lanczosVec_def, gramSchmidtNormed, gramSchmidt_def]
  simp

/-- The first `j` Arnoldi vectors span the Krylov space `K_j(A, b)`. -/
theorem span_lanczosVec (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (j : ℕ) :
    span 𝕜 (Set.range fun i : Fin j ↦ lanczosVec A b i) = krylov A b j := by
  rw [← map_span_krylovSeq, ← span_gramSchmidt_Iio 𝕜, ← span_gramSchmidtNormed,
    Submodule.map_span, ← Set.image_comp, ← Fin.range_val, ← Set.range_comp]
  simp [Function.comp_def, WithLp.coe_linearEquiv, ← toLp_lanczosVec]

/-- Arnoldi coordinates parametrize any translate of a Krylov space, including when
the coordinates are not unique. -/
theorem sub_mem_krylov_iff_exists_arnoldiBasis_mulVec (A : Matrix ι ι 𝕜) (r : ι → 𝕜)
    (k : ℕ) (x x₀ : ι → 𝕜) :
    x - x₀ ∈ krylov A r k ↔ ∃ y : Fin k → 𝕜, x = x₀ + arnoldiBasis A r k *ᵥ y := by
  have h : (arnoldiBasis A r k).mulVecLin.range = krylov A r k := by
    rw [range_mulVecLin, ← span_lanczosVec]
    rw [show (arnoldiBasis A r k).col = fun i : Fin k ↦ lanczosVec A r i from
      funext (col_arnoldiBasis A r k)]
  rw [← h, LinearMap.mem_range]
  exact exists_congr fun y ↦ by rw [mulVecLin_apply, eq_sub_iff_add_eq', eq_comm]

/-- The `j`-th Arnoldi vector lies in the Krylov space `K_k(A, b)` for every `k > j`. -/
theorem lanczosVec_mem_krylov {j k : ℕ} (hjk : j < k) : lanczosVec A b j ∈ krylov A b k := by
  rw [← span_lanczosVec]
  exact subset_span ⟨⟨j, hjk⟩, rfl⟩

/-- Distinct Arnoldi vectors are orthogonal. -/
theorem star_lanczosVec_dotProduct_lanczosVec_of_ne {i j : ℕ} (hij : i ≠ j) :
    star (lanczosVec A b i) ⬝ᵥ lanczosVec A b j = 0 := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, toLp_lanczosVec, toLp_lanczosVec]
  simp [gramSchmidtNormed, inner_smul_left, inner_smul_right,
    gramSchmidt_orthogonal 𝕜 (krylovSeq A b) hij]

/-- A nonzero Arnoldi vector is a unit vector. -/
theorem star_lanczosVec_dotProduct_self {j : ℕ} (hj : lanczosVec A b j ≠ 0) :
    star (lanczosVec A b j) ⬝ᵥ lanczosVec A b j = 1 := by
  have hj' : gramSchmidtNormed 𝕜 (krylovSeq A b) j ≠ 0 := by
    rwa [← toLp_lanczosVec, ne_eq, WithLp.toLp_eq_zero]
  rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, toLp_lanczosVec,
    inner_self_eq_norm_sq_to_K,
    gramSchmidtNormed_unit_length' hj']
  simp

/-- The `i`-th Arnoldi vector is orthogonal to the Krylov space `K_i(A, b)`. -/
theorem star_lanczosVec_dotProduct_of_mem_krylov {i : ℕ} {v : ι → 𝕜} (hv : v ∈ krylov A b i) :
    star (lanczosVec A b i) ⬝ᵥ v = 0 := by
  rw [← span_lanczosVec] at hv
  refine dotProduct_eq_zero_of_mem_span ?_ hv
  rintro _ ⟨k, rfl⟩
  exact star_lanczosVec_dotProduct_lanczosVec_of_ne (Fin.is_lt k).ne'

/-- The `i`-th Arnoldi vector is orthogonal to the Krylov space `K_k(A, b)` for every `k ≤ i`. -/
theorem star_lanczosVec_dotProduct_of_mem_krylov_of_le {i k : ℕ} (hki : k ≤ i) {v : ι → 𝕜}
    (hv : v ∈ krylov A b k) : star (lanczosVec A b i) ⬝ᵥ v = 0 :=
  star_lanczosVec_dotProduct_of_mem_krylov (krylov_mono A b hki hv)

private theorem gramSchmidt_krylovSeq_eq_zero_iff {j : ℕ} :
    gramSchmidt 𝕜 (krylovSeq A b) j = 0 ↔ finrank 𝕜 (krylov A b (Fintype.card ι)) ≤ j := by
  rw [← krylov_succ_eq_iff_finrank_le, krylov_succ_eq_iff]
  have hsub := sub_gramSchmidt_mem_span_Iio (𝕜 := 𝕜) (krylovSeq A b) j
  constructor
  · intro h
    rw [h, sub_zero, mem_span_krylovSeq_iff] at hsub
    exact hsub
  · intro h
    have hmem : gramSchmidt 𝕜 (krylovSeq A b) j ∈ span 𝕜 (krylovSeq A b '' Set.Iio j) := by
      have hj : krylovSeq A b j ∈ span 𝕜 (krylovSeq A b '' Set.Iio j) :=
        mem_span_krylovSeq_iff.2 h
      simpa using sub_mem hj hsub
    exact inner_self_eq_zero.1 <| (Submodule.mem_orthogonal _ _).1
      (gramSchmidt_mem_orthogonal_span_Iio (krylovSeq A b) j) _ hmem

/-- The `j`-th Arnoldi vector is nonzero exactly when `j` is below the grade
`dim K_n(A, b)` of `b`, where `n` is the size of `A`. -/
theorem lanczosVec_ne_zero_iff {j : ℕ} :
    lanczosVec A b j ≠ 0 ↔ j < finrank 𝕜 (krylov A b (Fintype.card ι)) := by
  rw [← not_le, ← gramSchmidt_krylovSeq_eq_zero_iff, not_iff_not, ← WithLp.toLp_eq_zero 2,
    toLp_lanczosVec, gramSchmidtNormed]
  constructor
  · intro h
    by_contra hne
    simp [hne] at h
  · intro h
    simp [h]

/-- The Arnoldi vectors vanish from the grade of `b` on. -/
theorem lanczosVec_eq_zero_iff {j : ℕ} :
    lanczosVec A b j = 0 ↔ finrank 𝕜 (krylov A b (Fintype.card ι)) ≤ j := by
  rw [← not_lt, ← lanczosVec_ne_zero_iff, not_not]

/-- If `dim K_m(A, b) = m`, the first `m` Arnoldi vectors are nonzero. -/
theorem lanczosVec_ne_zero_of_finrank_krylov_eq {m : ℕ} (hm : finrank 𝕜 (krylov A b m) = m)
    {j : ℕ} (hj : j < m) : lanczosVec A b j ≠ 0 := by
  rw [lanczosVec_ne_zero_iff]
  have := finrank_krylov A b m
  omega

/-- The entries of `Q_mᴴ M` are the components `q_i* M_j` of the columns of `M` along the Arnoldi
vectors. -/
private theorem conjTranspose_arnoldiBasis_mul_apply {κ : Type*} {m : ℕ} (M : Matrix ι κ 𝕜)
    (i : Fin m) (j : κ) :
    ((arnoldiBasis A b m)ᴴ * M) i j = star (lanczosVec A b i) ⬝ᵥ M.col j := by
  rw [Matrix.mul_apply', ← col_arnoldiBasis]
  -- The `i`-th row of `Q_mᴴ` is `star q_i` and `fun k ↦ M k j` is `M.col j`, by definition.
  rfl

/-- The columns of `Q_m` are orthonormal when `dim K_m(A, b) = m`: `Q_mᴴ Q_m = 1`. -/
theorem conjTranspose_arnoldiBasis_mul_arnoldiBasis {m : ℕ}
    (hm : finrank 𝕜 (krylov A b m) = m) : (arnoldiBasis A b m)ᴴ * arnoldiBasis A b m = 1 := by
  ext i j
  rw [conjTranspose_arnoldiBasis_mul_apply, col_arnoldiBasis, Matrix.one_apply]
  split_ifs with h
  · subst h
    exact star_lanczosVec_dotProduct_self (lanczosVec_ne_zero_of_finrank_krylov_eq hm i.is_lt)
  · exact star_lanczosVec_dotProduct_lanczosVec_of_ne (Fin.val_injective.ne h)

/-- Every vector of `K_m(A, b)` is the sum of its components along the first `m` Arnoldi
vectors. -/
private theorem sum_star_lanczosVec_dotProduct_smul {m : ℕ} {v : ι → 𝕜}
    (hv : v ∈ krylov A b m) :
    ∑ i : Fin m, (star (lanczosVec A b i) ⬝ᵥ v) • lanczosVec A b i = v := by
  -- Expand the orthogonal projection of `v` onto `K_m(A, b)` in the orthogonal family `q_i`.
  set w : Fin m → EuclideanSpace 𝕜 ι := fun i ↦ WithLp.toLp 2 (lanczosVec A b i)
  have hw : Pairwise fun i j ↦ ⟪w i, w j⟫_𝕜 = 0 := fun i j hij ↦ by
    dsimp only [w]
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm,
      star_lanczosVec_dotProduct_lanczosVec_of_ne (Fin.val_injective.ne hij)]
  have hmem : WithLp.toLp 2 v ∈ span 𝕜 (Set.range w) := by
    rw [← span_lanczosVec] at hv
    simpa [w, Submodule.map_span, ← Set.range_comp, Function.comp_def,
      WithLp.coe_symm_linearEquiv] using
      Submodule.mem_map_of_mem (f := (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).symm.toLinearMap) hv
  have hsum := (span 𝕜 (Set.range w)).starProjection_eq_sum_of_pairwise_orthogonal hw rfl
    (WithLp.toLp 2 v)
  rw [Submodule.starProjection_eq_self_iff.2 hmem] at hsum
  apply WithLp.toLp_injective 2
  rw [hsum, WithLp.toLp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : lanczosVec A b i = 0
  · simp [w, hi]
  · rw [WithLp.toLp_smul, EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp,
      dotProduct_comm v, dotProduct_comm (lanczosVec A b i), star_lanczosVec_dotProduct_self hi,
      div_one]

/-- `Q_m Q_mᴴ` is the identity on `K_m(A, b)`: every Krylov vector is recovered from its
coordinates along the Arnoldi vectors. -/
theorem arnoldiBasis_mulVec_conjTranspose_mulVec {m : ℕ} {v : ι → 𝕜} (hv : v ∈ krylov A b m) :
    arnoldiBasis A b m *ᵥ ((arnoldiBasis A b m)ᴴ *ᵥ v) = v := by
  conv_rhs => rw [← sum_star_lanczosVec_dotProduct_smul hv]
  rw [mulVec_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [op_smul_eq_smul]
  -- The `i`-th row of `Q_mᵀ` is `q_i`, and the `i`-th coordinate of `Q_mᴴ v` is `q_i* v`, both
  -- by definition.
  rfl

/-- `Q_m Q_mᴴ M = M` for a matrix `M` whose columns lie in `K_m(A, b)`. -/
theorem arnoldiBasis_mul_conjTranspose_mul {κ : Type*} {m : ℕ} {M : Matrix ι κ 𝕜}
    (hM : ∀ j, (fun i ↦ M i j) ∈ krylov A b m) :
    arnoldiBasis A b m * ((arnoldiBasis A b m)ᴴ * M) = M := by
  ext i j
  rw [← col_apply (arnoldiBasis A b m * _), col_mul_eq_mulVec_col, col_mul_eq_mulVec_col]
  exact congrFun (arnoldiBasis_mulVec_conjTranspose_mulVec (hM j)) i

/-- Every linear combination of the Arnoldi vectors belongs to the Krylov space. -/
@[simp]
theorem arnoldiBasis_mulVec_mem_krylov {k : ℕ} (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (y : Fin k → 𝕜) :
    arnoldiBasis A b k *ᵥ y ∈ krylov A b k := by
  have hc : (arnoldiBasis A b k).col = fun i : Fin k ↦ lanczosVec A b i :=
    funext (col_arnoldiBasis A b k)
  rw [← span_lanczosVec, ← hc, ← range_mulVecLin]
  exact ⟨y, Matrix.mulVecLin_apply _ _⟩

/-! ### The QR factorization of the Krylov matrix -/

/-- The component `q_j* A^j b` of the `j`-th Krylov vector along the `j`-th Arnoldi vector is
the length of the `j`-th Gram–Schmidt residual. -/
private theorem star_lanczosVec_dotProduct_pow_mulVec (j : ℕ) :
    star (lanczosVec A b j) ⬝ᵥ ((A ^ j) *ᵥ b) = (‖gramSchmidt 𝕜 (krylovSeq A b) j‖ : 𝕜) := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, toLp_lanczosVec]
  exact inner_gramSchmidtNormed_eq_norm _ j

private theorem norm_gramSchmidt_krylovSeq_pos {j : ℕ}
    (hj : j < finrank 𝕜 (krylov A b (Fintype.card ι))) :
    0 < ‖gramSchmidt 𝕜 (krylovSeq A b) j‖ := by
  rw [norm_pos_iff, ne_eq, gramSchmidt_krylovSeq_eq_zero_iff, not_le]
  exact hj

/-- **Krylov QR.** The Krylov matrix with columns `b, A b, …, A^(m−1) b` is `Q_m R_m` with `R_m`
upper triangular with positive diagonal. When `dim K_m(A, b) = m` this is its QR factorization;
past the grade the columns of `Q_m` vanish, so `R_m` can still be taken with positive diagonal
there. -/
theorem exists_krylovColumns_eq_arnoldiBasis_mul (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (m : ℕ) :
    ∃ R : Matrix (Fin m) (Fin m) 𝕜, R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧
      Matrix.of (fun i (j : Fin m) ↦ ((A ^ (j : ℕ)) *ᵥ b) i) = arnoldiBasis A b m * R := by
  set K : Matrix ι (Fin m) 𝕜 := Matrix.of fun i (j : Fin m) ↦ ((A ^ (j : ℕ)) *ᵥ b) i
  -- `R_m = Q_mᴴ K_m`, with `1` added at the diagonal entries of the zero columns of `Q_m`.
  set d : Fin m → 𝕜 := fun i ↦ if lanczosVec A b i = 0 then 1 else 0
  have hR (i j : Fin m) : ((arnoldiBasis A b m)ᴴ * K) i j =
      star (lanczosVec A b i) ⬝ᵥ ((A ^ (j : ℕ)) *ᵥ b) := by
    rw [conjTranspose_arnoldiBasis_mul_apply]
    -- The `j`-th column of `K` is `A^j b` by the definition of `K`.
    rfl
  have hd : arnoldiBasis A b m * diagonal d = 0 := by
    ext k i
    by_cases hi : lanczosVec A b i = 0 <;> simp [d, hi]
  refine ⟨(arnoldiBasis A b m)ᴴ * K + diagonal d, fun i j hji ↦ ?_, fun i ↦ ?_, ?_⟩
  · have hij : i ≠ j := hji.ne'
    rw [Matrix.add_apply, hR, Matrix.diagonal_apply_ne d hij, add_zero]
    exact star_lanczosVec_dotProduct_of_mem_krylov_of_le hji
      (pow_mulVec_mem_krylov (Nat.lt_add_one _))
  · rw [Matrix.add_apply, hR, star_lanczosVec_dotProduct_pow_mulVec, Matrix.diagonal_apply_eq]
    by_cases hi : lanczosVec A b i = 0
    · have hg : gramSchmidt 𝕜 (krylovSeq A b) i = 0 :=
        gramSchmidt_krylovSeq_eq_zero_iff.2 (lanczosVec_eq_zero_iff.1 hi)
      simp [d, hi, hg]
    · simp only [d, hi, ite_false, add_zero, RCLike.ofReal_pos]
      exact norm_gramSchmidt_krylovSeq_pos (lanczosVec_ne_zero_iff.1 hi)
  · rw [Matrix.mul_add, hd, add_zero]
    exact (arnoldiBasis_mul_conjTranspose_mul fun j ↦ pow_mulVec_mem_krylov j.is_lt).symm

/-- **Characterization of the Arnoldi vectors.** A unit vector `v ∈ K_(j+1)(A, b)` that is
orthogonal to `b, A b, …, A^(j−1) b` and has a positive pairing `(A^j b)* v` with the `j`-th Krylov
vector is the `j`-th Arnoldi vector `q_j`. This identifies the Arnoldi vectors of a given matrix
without running the Gram–Schmidt process. -/
theorem lanczosVec_eq_of_mem_krylov {j : ℕ} {v : ι → 𝕜} (hv : v ∈ krylov A b (j + 1))
    (horth : ∀ i < j, star ((A ^ i) *ᵥ b) ⬝ᵥ v = 0) (hpos : 0 < star ((A ^ j) *ᵥ b) ⬝ᵥ v)
    (hnorm : star v ⬝ᵥ v = 1) : lanczosVec A b j = v := by
  -- `v` is orthogonal to `K_j(A, b)`, so its expansion in `q₀, …, q_j` is `v = c q_j`.
  have hcomp (i : Fin j) : star (lanczosVec A b i) ⬝ᵥ v = 0 := by
    refine star_dotProduct_eq_zero_of_mem_span ?_
      ((krylov_def A b j).le (lanczosVec_mem_krylov i.is_lt))
    rintro _ ⟨k, rfl⟩
    exact horth k k.is_lt
  have hsum := sum_star_lanczosVec_dotProduct_smul hv
  rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ ↦ by
    rw [Fin.val_castSucc, hcomp i, zero_smul], zero_add, Fin.val_last] at hsum
  set c := star (lanczosVec A b j) ⬝ᵥ v
  have hq : star ((A ^ j) *ᵥ b) ⬝ᵥ lanczosVec A b j =
      ((‖gramSchmidt 𝕜 (krylovSeq A b) j‖ : ℝ) : 𝕜) := by
    rw [star_dotProduct, star_lanczosVec_dotProduct_pow_mulVec, RCLike.star_def, RCLike.conj_ofReal]
  rw [← hsum] at hpos hnorm
  simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hq] at hpos hnorm
  -- The pairing `c ‖g_j‖` is positive, so `c` is a positive real; being of modulus one, `c = 1`.
  have hqq : star (lanczosVec A b j) ⬝ᵥ lanczosVec A b j = 1 := by
    refine star_lanczosVec_dotProduct_self fun h0 ↦ ?_
    simp [h0] at hnorm
  rw [hqq, mul_one, RCLike.star_def, RCLike.mul_conj] at hnorm
  have hre := (RCLike.pos_iff.1 hpos).1
  have him := (RCLike.pos_iff.1 hpos).2
  simp only [RCLike.mul_re, RCLike.mul_im, RCLike.ofReal_re, RCLike.ofReal_im, mul_zero,
    sub_zero, zero_add] at hre him
  have hc : 0 < RCLike.re c := pos_of_mul_pos_left hre (norm_nonneg _)
  have him' : RCLike.im c = 0 :=
    (mul_eq_zero.1 him).resolve_right (pos_of_mul_pos_right hre hc.le).ne'
  have hnorm' : RCLike.re c * RCLike.re c = 1 := by
    have h : ‖c‖ ^ 2 = 1 := by exact_mod_cast hnorm
    rwa [RCLike.norm_sq_eq_def, him', mul_zero, add_zero] at h
  have hc1 : c = 1 := RCLike.ext (by
    rw [RCLike.one_re]
    nlinarith) (by rw [him', RCLike.one_im])
  rwa [hc1, one_smul] at hsum

/-! ### The Arnoldi relation -/

/-- The image `A q_j` of the `j`-th Arnoldi vector lies in `K_(j+2)(A, b)`. -/
private theorem mulVec_lanczosVec_mem_krylov {j k : ℕ} (hjk : j + 1 < k) :
    A *ᵥ lanczosVec A b j ∈ krylov A b k :=
  krylov_mono A b hjk (mulVec_mem_krylov_succ (lanczosVec_mem_krylov j.lt_add_one))

/-- The entries of `Q_kᴴ A Q_m` are `q_i* A q_j`, for all sizes `k` and `m`. -/
theorem conjTranspose_arnoldiBasis_mul_mul_arnoldiBasis_apply (A : Matrix ι ι 𝕜) (b : ι → 𝕜)
    {k m : ℕ} (i : Fin k) (j : Fin m) :
    ((arnoldiBasis A b k)ᴴ * A * arnoldiBasis A b m) i j =
      star (lanczosVec A b i) ⬝ᵥ (A *ᵥ lanczosVec A b j) :=
  conjTranspose_mul_mul_apply _ _ _ _ _

/-- `H⁺_m = Q_(m+1)ᴴ A Q_m`. -/
theorem arnoldiMatrix_eq (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (m : ℕ) :
    arnoldiMatrix A b m = (arnoldiBasis A b (m + 1))ᴴ * A * arnoldiBasis A b m := by
  ext i j
  exact (conjTranspose_arnoldiBasis_mul_mul_arnoldiBasis_apply A b i j).symm

/-- `H_m = Q_mᴴ A Q_m`. -/
theorem lanczosMatrix_eq (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (m : ℕ) :
    lanczosMatrix A b m = (arnoldiBasis A b m)ᴴ * A * arnoldiBasis A b m := by
  ext i j
  exact (conjTranspose_arnoldiBasis_mul_mul_arnoldiBasis_apply A b i j).symm

/-- The entries of `H⁺_m` more than one below the diagonal vanish. -/
theorem arnoldiMatrix_apply_eq_zero_of_succ_lt {m : ℕ} {i : Fin (m + 1)} {j : Fin m}
    (hij : (j : ℕ) + 1 < i) : arnoldiMatrix A b m i j = 0 :=
  star_lanczosVec_dotProduct_of_mem_krylov (mulVec_lanczosVec_mem_krylov hij)

/-- The columns of `A Q_m` lying in `K_k(A, b)` are recovered by `Q_k Q_kᴴ`. -/
private theorem mul_arnoldiBasis_eq_of_mem {m k : ℕ}
    (h : ∀ j : Fin m, A *ᵥ lanczosVec A b j ∈ krylov A b k) :
    A * arnoldiBasis A b m =
      arnoldiBasis A b k * ((arnoldiBasis A b k)ᴴ * A * arnoldiBasis A b m) := by
  rw [Matrix.mul_assoc _ A]
  refine (arnoldiBasis_mul_conjTranspose_mul fun j ↦ ?_).symm
  have hj := h j
  rwa [← col_arnoldiBasis A b m j, ← col_mul_eq_mulVec_col] at hj

/-- **The Arnoldi relation** `A Q_m = Q_(m+1) H⁺_m`, for every `A`, `b` and `m`. -/
theorem mul_arnoldiBasis (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (m : ℕ) :
    A * arnoldiBasis A b m = arnoldiBasis A b (m + 1) * arnoldiMatrix A b m := by
  rw [arnoldiMatrix_eq]
  exact mul_arnoldiBasis_eq_of_mem fun j ↦ mulVec_lanczosVec_mem_krylov (by omega)

/-- At an invariant Krylov space, `K_(m+1)(A, b) = K_m(A, b)`, the Arnoldi relation closes up:
`A Q_m = Q_m H_m`. -/
theorem mul_arnoldiBasis_of_krylov_succ_eq {m : ℕ} (h : krylov A b (m + 1) = krylov A b m) :
    A * arnoldiBasis A b m = arnoldiBasis A b m * lanczosMatrix A b m := by
  rw [lanczosMatrix_eq]
  exact mul_arnoldiBasis_eq_of_mem fun j ↦
    mulVec_mem_krylov_of_krylov_succ_eq h (lanczosVec_mem_krylov j.is_lt)

/-! ### The Hessenberg matrix -/

/-- `H_m` is upper Hessenberg. -/
theorem lanczosMatrix_isUpperHessenberg (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (m : ℕ) :
    (lanczosMatrix A b m).IsUpperHessenberg := by
  rw [isUpperHessenberg_fin_iff]
  intro i j hij
  rw [← arnoldiMatrix_castSucc]
  exact arnoldiMatrix_apply_eq_zero_of_succ_lt hij

/-- The subdiagonal entry `q_(j+1)* A q_j` is the ratio of the lengths of the Gram–Schmidt
residuals of `A^(j+1) b` and `A^j b`. -/
private theorem star_lanczosVec_succ_dotProduct_mulVec_eq (j : ℕ) :
    star (lanczosVec A b (j + 1)) ⬝ᵥ (A *ᵥ lanczosVec A b j) =
      ((‖gramSchmidt 𝕜 (krylovSeq A b) (j + 1)‖ / ‖gramSchmidt 𝕜 (krylovSeq A b) j‖ : ℝ) : 𝕜) := by
  set f := krylovSeq A b
  -- `q_j = ‖g_j‖⁻¹ (A^j b - u)` for the Gram–Schmidt correction `u = A^j b - g_j ∈ K_j(A, b)`.
  obtain ⟨u, hu, hq⟩ : ∃ u ∈ krylov A b j,
      lanczosVec A b j = (‖gramSchmidt 𝕜 f j‖ : 𝕜)⁻¹ • ((A ^ j) *ᵥ b - u) := by
    refine ⟨_, mem_span_krylovSeq_iff.1 (sub_gramSchmidt_mem_span_Iio f j), ?_⟩
    rw [← WithLp.ofLp_toLp 2 (lanczosVec A b j), toLp_lanczosVec, gramSchmidtNormed,
      WithLp.ofLp_smul, WithLp.ofLp_sub, ofLp_krylovSeq, sub_sub_cancel]
  -- `A u ∈ K_(j+1)(A, b)` is orthogonal to `q_(j+1)`, so only `A^(j+1) b` contributes.
  have hAu : star (lanczosVec A b (j + 1)) ⬝ᵥ (A *ᵥ u) = 0 :=
    star_lanczosVec_dotProduct_of_mem_krylov (mulVec_mem_krylov_succ hu)
  have hpow : A *ᵥ ((A ^ j) *ᵥ b) = (A ^ (j + 1)) *ᵥ b := by
    rw [mulVec_mulVec, pow_succ']
  simp only [hq, mulVec_smul, mulVec_sub, hpow, dotProduct_smul, dotProduct_sub, hAu, sub_zero,
    star_lanczosVec_dotProduct_pow_mulVec, smul_eq_mul]
  push_cast
  ring

/-- The subdiagonal entries `q_(j+1)* A q_j` of the Arnoldi process are real and nonnegative. -/
theorem star_lanczosVec_succ_dotProduct_mulVec_nonneg (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (j : ℕ) :
    0 ≤ star (lanczosVec A b (j + 1)) ⬝ᵥ (A *ᵥ lanczosVec A b j) := by
  rw [star_lanczosVec_succ_dotProduct_mulVec_eq, RCLike.ofReal_nonneg]
  positivity

/-- The subdiagonal entry `q_(j+1)* A q_j` is positive exactly when `j + 1` is below the grade
of `b`. -/
theorem star_lanczosVec_succ_dotProduct_mulVec_pos_iff {j : ℕ} :
    0 < star (lanczosVec A b (j + 1)) ⬝ᵥ (A *ᵥ lanczosVec A b j) ↔
      j + 1 < finrank 𝕜 (krylov A b (Fintype.card ι)) := by
  rw [star_lanczosVec_succ_dotProduct_mulVec_eq, RCLike.ofReal_pos]
  refine ⟨fun h ↦ ?_, fun h ↦ div_pos (norm_gramSchmidt_krylovSeq_pos h)
    (norm_gramSchmidt_krylovSeq_pos (by omega))⟩
  by_contra hj
  rw [gramSchmidt_krylovSeq_eq_zero_iff.2 (not_lt.1 hj), norm_zero, zero_div] at h
  exact h.false

/-- The subdiagonal entries of `H_m` are real and nonnegative. -/
theorem lanczosMatrix_apply_nonneg_of_eq_succ (A : Matrix ι ι 𝕜) (b : ι → 𝕜) {m : ℕ} {i j : Fin m}
    (hij : (i : ℕ) = j + 1) : 0 ≤ lanczosMatrix A b m i j := by
  rw [lanczosMatrix_apply, hij]
  exact star_lanczosVec_succ_dotProduct_mulVec_nonneg A b j

/-- If `dim K_m(A, b) = m`, the subdiagonal entries of `H_m` are positive. -/
theorem lanczosMatrix_apply_pos_of_eq_succ {m : ℕ} (hm : finrank 𝕜 (krylov A b m) = m) {i j : Fin m}
    (hij : (i : ℕ) = j + 1) : 0 < lanczosMatrix A b m i j := by
  rw [lanczosMatrix_apply, hij, star_lanczosVec_succ_dotProduct_mulVec_pos_iff]
  have := finrank_krylov A b m
  omega

/-- If `dim K_m(A, b) = m`, `H_m` is an unreduced upper Hessenberg matrix. -/
theorem lanczosMatrix_isUnreducedHessenberg {m : ℕ} (hm : finrank 𝕜 (krylov A b m) = m) :
    (lanczosMatrix A b m).IsUnreducedHessenberg :=
  isUnreducedHessenberg_fin_iff.2
    ⟨isUpperHessenberg_fin_iff.1 (lanczosMatrix_isUpperHessenberg A b m),
      fun _ _ hij ↦ (lanczosMatrix_apply_pos_of_eq_succ hm hij).ne'⟩

/-- If `A` is positive definite and `dim K_m(A, b) = m`, then `H_m = Q_mᴴ A Q_m` is positive
definite. -/
theorem PosDef.lanczosMatrix (hA : A.PosDef) {m : ℕ} (hm : finrank 𝕜 (krylov A b m) = m) :
    (Matrix.lanczosMatrix A b m).PosDef := by
  rw [lanczosMatrix_eq]
  exact hA.conjTranspose_mul_mul_same
    (mulVec_injective_of_mul_eq_one (conjTranspose_arnoldiBasis_mul_arnoldiBasis hm))

/-! ### Polynomials in `A` and in `H_m` -/

/-- The `i`-th coordinate of `Q_mᴴ v` is the component `q_i* v` of `v` along the `i`-th Arnoldi
vector. -/
@[simp]
theorem conjTranspose_arnoldiBasis_mulVec_apply {m : ℕ} (v : ι → 𝕜) (i : Fin m) :
    ((arnoldiBasis A b m)ᴴ *ᵥ v) i = star (lanczosVec A b i) ⬝ᵥ v :=
  -- Both sides are `∑ k, star (q_i k) * v k` by the definitions of `mulVec` and `conjTranspose`.
  (rfl)

/-- The coordinates of `b` along the Arnoldi vectors are `‖b‖ e₀`:
`Q_(m+1)ᴴ b = ‖b‖ e₀`, also when `b = 0`. -/
theorem conjTranspose_arnoldiBasis_mulVec_self (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (m : ℕ) :
    (arnoldiBasis A b (m + 1))ᴴ *ᵥ b =
      (‖(WithLp.toLp 2 b : EuclideanSpace 𝕜 ι)‖ : 𝕜) • Pi.single 0 1 := by
  ext i
  rw [conjTranspose_arnoldiBasis_mulVec_apply]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
  · have h := star_lanczosVec_dotProduct_pow_mulVec (A := A) (b := b) 0
    rw [gramSchmidt_def] at h
    simpa [-lanczosVec_zero, krylovSeq] using h
  · rw [Fin.val_succ, star_lanczosVec_dotProduct_of_mem_krylov_of_le (Nat.le_add_left 1 k)
      (self_mem_krylov one_pos)]
    simp

/-- On the starting vector only the first diagonal entry of a matrix acting in
Arnoldi coordinates contributes to the quadratic form. -/
theorem star_dotProduct_mulVec_conjTranspose_arnoldiBasis {k : ℕ}
    (A : Matrix ι ι 𝕜) (b : ι → 𝕜)
    (hk : 0 < k) (M : Matrix (Fin k) (Fin k) 𝕜) :
    let u := (arnoldiBasis A b k)ᴴ *ᵥ b
    star u ⬝ᵥ M *ᵥ u = (star b ⬝ᵥ b) * M ⟨0, hk⟩ ⟨0, hk⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let u := (arnoldiBasis A b (m + 1))ᴴ *ᵥ b
  let z : Fin (m + 1) := 0
  have hsingle : u = Pi.single z (u z) := by
    dsimp only [u, z]
    rw [conjTranspose_arnoldiBasis_mulVec_self, ← Pi.single_smul', Pi.single_eq_same]
  have hd (y : Fin (m + 1) → 𝕜) : star u ⬝ᵥ y = star (u z) * y z := by
    conv_lhs => rw [hsingle, Pi.star_single, single_dotProduct]
  have hb : star (u z) * u z = star b ⬝ᵥ b := by
    rw [← hd u]
    dsimp only [u]
    rw [star_mulVec_dotProduct, conjTranspose_conjTranspose,
      arnoldiBasis_mulVec_conjTranspose_mulVec (self_mem_krylov hk)]
  have hm : (M *ᵥ u) z = M z z * u z := by
    conv_lhs => rw [hsingle, mulVec, dotProduct_single]
  have hform : star u ⬝ᵥ M *ᵥ u = (star b ⬝ᵥ b) * M z z := by
    rw [hd, hm, ← hb, mul_assoc, mul_comm (M z z)]
  exact hform

/-- For `v ∈ K_m(A, b)`, the coordinates of `A v` along the first `m` Arnoldi vectors are those
of `v` multiplied by `H_m`: `Q_mᴴ A v = H_m Q_mᴴ v`. -/
theorem conjTranspose_arnoldiBasis_mulVec_mulVec_of_mem_krylov {m : ℕ} {v : ι → 𝕜}
    (hv : v ∈ krylov A b m) :
    (arnoldiBasis A b m)ᴴ *ᵥ (A *ᵥ v) =
      lanczosMatrix A b m *ᵥ ((arnoldiBasis A b m)ᴴ *ᵥ v) := by
  conv_lhs => rw [← arnoldiBasis_mulVec_conjTranspose_mulVec hv]
  simp only [lanczosMatrix_eq, mulVec_mulVec, Matrix.mul_assoc]

/-- If `K_j(A, b) ≤ K_m(A, b)`, then `Q_mᴴ A^j b = H_m^j Q_mᴴ b`. This holds for
`j ≤ m` and also for larger powers once the space has stabilized by step `m`. -/
theorem conjTranspose_arnoldiBasis_mulVec_pow_mulVec {m j : ℕ}
    (hj : krylov A b j ≤ krylov A b m) :
    (arnoldiBasis A b m)ᴴ *ᵥ ((A ^ j) *ᵥ b) =
      (lanczosMatrix A b m ^ j) *ᵥ ((arnoldiBasis A b m)ᴴ *ᵥ b) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hv : (A ^ j) *ᵥ b ∈ krylov A b m := hj (pow_mulVec_mem_krylov (Nat.lt_succ_self j))
    rw [pow_succ', ← mulVec_mulVec, conjTranspose_arnoldiBasis_mulVec_mulVec_of_mem_krylov hv,
      ih ((krylov_mono A b (Nat.le_succ j)).trans hj), mulVec_mulVec, ← pow_succ']

/-- For a polynomial `p` of degree at most `m`, `Q_mᴴ p(A) b = p(H_m) Q_mᴴ b`. With
`Matrix.conjTranspose_arnoldiBasis_mulVec_self` this is `Q_mᴴ p(A) b = ‖b‖ p(H_m) e₀`. -/
theorem conjTranspose_arnoldiBasis_mulVec_aeval_mulVec {m : ℕ} {p : Polynomial 𝕜}
    (hp : p.natDegree ≤ m) :
    (arnoldiBasis A b m)ᴴ *ᵥ (Polynomial.aeval A p *ᵥ b) =
      Polynomial.aeval (lanczosMatrix A b m) p *ᵥ ((arnoldiBasis A b m)ᴴ *ᵥ b) := by
  simp only [Polynomial.aeval_eq_sum_range, sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hj := (Finset.mem_range_succ_iff.1 hi).trans hp
  rw [conjTranspose_arnoldiBasis_mulVec_pow_mulVec (krylov_mono A b hj)]

/-! ### Ritz values at an invariant Krylov space -/

/-- If `dim K_m(A, b) = m` and `K_(m+1)(A, b) = K_m(A, b)`, every eigenvalue of `H_m` is an
eigenvalue of `A`: an eigenvector `v` of `H_m` gives the eigenvector `Q_m v` of `A`. -/
theorem spectrum_lanczosMatrix_subset {m : ℕ} (hm : finrank 𝕜 (krylov A b m) = m)
    (hinv : krylov A b (m + 1) = krylov A b m) :
    spectrum 𝕜 (lanczosMatrix A b m) ⊆ spectrum 𝕜 A := by
  intro μ hμ
  obtain ⟨v, hv, hHv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.1 hμ
  refine mem_spectrum_iff_exists_mulVec_eq_smul.2 ⟨arnoldiBasis A b m *ᵥ v, fun h ↦ hv ?_, ?_⟩
  · exact mulVec_injective_of_mul_eq_one (conjTranspose_arnoldiBasis_mul_arnoldiBasis hm)
      (by rw [h, mulVec_zero])
  · rw [mulVec_mulVec, mul_arnoldiBasis_of_krylov_succ_eq hinv, ← mulVec_mulVec, hHv,
      mulVec_smul]

end Matrix
