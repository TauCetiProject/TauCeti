/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Algebra.Star.Module
public import Mathlib.Algebra.CharP.Invertible

/-!
# Hermitian matrices over `RCLike` fields

A diagonal matrix with real entries is Hermitian after scalar inclusion into any `RCLike`
field. This supplies Hermiticity witnesses for real diagonal perturbations. The self-adjoint part
`(X + Xᴴ) / 2` of a matrix is Hermitian (`Matrix.isHermitian_selfAdjointPart`), and a skew-Hermitian
matrix `Xᴴ = -X` has purely imaginary diagonal entries
(`Matrix.re_apply_self_eq_zero_of_conjTranspose_eq_neg`). A Hermitian matrix over a singleton
index type, such as a `1 × 1` matrix, is the real scalar given by the real part of its unique entry
(`Matrix.IsHermitian.eq_algebraMap_re`). If a Hermitian matrix over an `RCLike` field is a scalar
multiple of another Hermitian matrix, the scalar can be taken real
(`Matrix.IsHermitian.exists_eq_real_smul_of_eq_smul`).

Over any star ring, if `A` and `A * S` are Hermitian, then `S` is self-adjoint for the form `A`
(`Matrix.IsHermitian.conjTranspose_mul_eq_mul_of_isHermitian_mul`).

Over any type with a star, if the two principal submatrices of a matrix avoiding distinct indices
`u ≠ v` are Hermitian, then the matrix is conjugate-symmetric at every position other than
`(u, v)` and `(v, u)` (`Matrix.star_apply_eq_of_isHermitian_submatrix_ne`).

When `2` is invertible in a star semiring `K`, the symmetrized product `⅟2 • (A * B + B * A)` of two
Hermitian matrices is Hermitian (`Matrix.IsHermitian.invOf_two_smul_mul_add_mul`).
-/

public section

namespace Matrix

/-- A real diagonal matrix is Hermitian over any `RCLike` field. -/
@[simp]
theorem isHermitian_diagonal_ofReal {n 𝕜 : Type*} [DecidableEq n] [RCLike 𝕜]
    (d : n → ℝ) : (diagonal fun i ↦ (d i : 𝕜)).IsHermitian := by
  simp [isHermitian_diagonal_iff, isSelfAdjoint_iff]

/-- The perturbation `H + U Θ Uᴴ` of a Hermitian matrix `H` by a real diagonal matrix
`Θ = diagonal θ` is Hermitian. -/
theorem IsHermitian.add_mul_diagonal_ofReal_mul_conjTranspose {n m 𝕜 : Type*} [Fintype m]
    [DecidableEq m] [RCLike 𝕜] {H : Matrix n n 𝕜} (hH : H.IsHermitian) (U : Matrix n m 𝕜)
    (θ : m → ℝ) : (H + U * diagonal (fun i ↦ (θ i : 𝕜)) * Uᴴ).IsHermitian :=
  hH.add (isHermitian_mul_mul_conjTranspose U (isHermitian_diagonal_ofReal θ))

/-- Over a commutative semiring with trivial star, every scalar multiple of a column
Gram matrix is Hermitian. -/
theorem isHermitian_smul_transpose_mul_self {m n R S : Type*} [Fintype m]
    [NonUnitalCommSemiring R] [Star R] [TrivialStar R] [SMul S R]
    (X : Matrix m n R) (a : S) : (a • (Xᵀ * X)).IsHermitian :=
  isHermitian_iff_isSymm.mpr ((isSymm_transpose_mul_self X).smul a)

/-- If `A` and `A * S` are Hermitian, then `S` is self-adjoint for the form `A`, that is,
`Sᴴ * A = A * S`. -/
theorem IsHermitian.conjTranspose_mul_eq_mul_of_isHermitian_mul {n R : Type*} [Fintype n]
    [NonUnitalSemiring R] [StarRing R] {A S : Matrix n n R} (hA : A.IsHermitian)
    (hS : (A * S).IsHermitian) : Sᴴ * A = A * S := by
  simpa only [conjTranspose_mul, hA.eq] using hS.eq

/-- The self-adjoint part `(X + Xᴴ) / 2` of a matrix is Hermitian. -/
theorem isHermitian_selfAdjointPart {n 𝕜 : Type*} [RCLike 𝕜] (X : Matrix n n 𝕜) :
    (selfAdjointPart ℝ X : Matrix n n 𝕜).IsHermitian :=
  (selfAdjoint.isSelfAdjoint (x := selfAdjointPart ℝ X)).isHermitian

/-- A skew-Hermitian matrix `Xᴴ = -X` over an `RCLike` field has purely imaginary diagonal
entries (`RCLike.re (X i i) = 0`). -/
theorem re_apply_self_eq_zero_of_conjTranspose_eq_neg {𝕜 ι : Type*} [RCLike 𝕜]
    {X : Matrix ι ι 𝕜} (hX : Xᴴ = -X) (i : ι) :
    RCLike.re (X i i) = 0 := by
  have h : star (X i i) = -X i i := by
    simpa [conjTranspose_apply] using congrFun (congrFun hX i) i
  have hre := congrArg RCLike.re h
  simp only [RCLike.star_def, RCLike.conj_re, map_neg] at hre
  exact self_eq_neg.mp hre

/-- A Hermitian matrix over a singleton index type, such as a `1 × 1` matrix, is the real scalar
given by the real part of its unique entry. -/
theorem IsHermitian.eq_algebraMap_re {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Unique n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A = algebraMap ℝ (Matrix n n 𝕜) (RCLike.re (A default default)) := by
  ext i j
  rw [Subsingleton.elim i default, Subsingleton.elim j default]
  simpa [algebraMap_matrix_apply] using (RCLike.conj_eq_iff_re.1 (hA.apply default default)).symm

/-- If a Hermitian matrix `A` over an `RCLike` field `𝕜` is a scalar multiple of a Hermitian
matrix `G`, then `A` is a real scalar multiple of `G`. -/
theorem IsHermitian.exists_eq_real_smul_of_eq_smul {ι 𝕜 : Type*} [RCLike 𝕜]
    {A G : Matrix ι ι 𝕜} {c : 𝕜} (hA : A.IsHermitian) (hG : G.IsHermitian) (hc : A = c • G) :
    ∃ r : ℝ, A = (r : 𝕜) • G := by
  by_cases hG0 : G = 0
  · exact ⟨0, by simp [hc, hG0]⟩
  · have hstar : star c • G = c • G := by
      calc star c • G = (c • G)ᴴ := by rw [conjTranspose_smul, hG.eq]
        _ = Aᴴ := by rw [← hc]
        _ = A := hA.eq
        _ = c • G := hc
    obtain ⟨i, j, hij⟩ : ∃ i j, G i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hG0 (Matrix.ext h)
    have hc_conj : star c = c :=
      mul_right_cancel₀ hij (by simpa using congrFun (congrFun hstar i) j)
    refine ⟨RCLike.re c, ?_⟩
    rw [hc, RCLike.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hc_conj)]

/-- If the principal submatrices of `M` avoiding `u` and avoiding `v` are Hermitian, `u ≠ v`,
then the entries of `M` are conjugate-symmetric away from the positions `(u, v)` and `(v, u)`. -/
theorem star_apply_eq_of_isHermitian_submatrix_ne {ι R : Type*} [Star R] {M : Matrix ι ι R}
    {u v : ι} (huv : u ≠ v)
    (hu : (M.submatrix (Subtype.val : {i // i ≠ u} → ι) Subtype.val).IsHermitian)
    (hv : (M.submatrix (Subtype.val : {i // i ≠ v} → ι) Subtype.val).IsHermitian)
    {i j : ι} (hij : s(i, j) ≠ s(u, v)) : star (M i j) = M j i := by
  rcases eq_or_ne i u with rfl | hiu
  · rcases eq_or_ne j v with rfl | hjv
    · exact absurd rfl hij
    exact hv.apply ⟨j, hjv⟩ ⟨i, huv⟩
  rcases eq_or_ne j u with rfl | hju
  · rcases eq_or_ne i v with rfl | hiv
    · exact absurd Sym2.eq_swap hij
    exact hv.apply ⟨j, huv⟩ ⟨i, hiv⟩
  exact hu.apply ⟨j, hju⟩ ⟨i, hiu⟩

/-- The symmetrized product `⅟2 • (A * B + B * A)` of two Hermitian matrices is Hermitian. -/
theorem IsHermitian.invOf_two_smul_mul_add_mul {n K : Type*} [Fintype n] [Semiring K] [StarRing K]
    [Invertible (2 : K)] {A B : Matrix n n K} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (⅟(2 : K) • (A * B + B * A)).IsHermitian := by
  have hS : (A * B + B * A).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hA.eq, hB.eq,
      add_comm]
  have h2 : star ⅟(2 : K) = ⅟(2 : K) :=
    ((IsSelfAdjoint.invOf_iff (2 : K)).2 (IsSelfAdjoint.ofNat 2)).star_eq
  refine IsHermitian.ext fun i j ↦ ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, star_mul, hS.apply i j, h2]
  exact (Commute.ofNat_left 2 _).invOf_left.eq.symm

end Matrix
