/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic

/-!
# Basic facts about the orthogonal Lie algebras

Mathlib carries two descriptions of skew-symmetric matrices: the orthogonal Lie algebra
`LieAlgebra.Orthogonal.so n R`, cut out by `Aᵀ = -A`, and `skewAdjoint (Matrix n n R)`, the
skew-adjoint part of the star additive monoid `Matrix n n R`. When `R` carries the trivial star
(in particular over `ℝ`), conjugate transpose coincides with transpose and this file identifies the
two.

The bridge is purely algebraic, with no exponential or topological content, so it is stated here
and consumed by the exponential and Lie-subgroup files that compare `so` with star-algebra
statements about the unitary — that is, orthogonal — group of `Matrix n n ℝ`.

The file also records the elementary identities of the indefinite Gram matrix
`J = LieAlgebra.Orthogonal.indefiniteDiagonal p q R = diag(1, …, 1, -1, …, -1)`, on which the
groups preserving its form are built: it is invertible, `J * J = 1`, it is Hermitian, and it is the
block matrix `fromBlocks 1 0 0 (-1)`; it acts on vectors by scaling their coordinates by `±1`. It
records symmetry, Hermiticity, involutivity, and invertibility of the split even orthogonal Gram
matrix `LieAlgebra.Orthogonal.JD ι R` and the invariance of its bilinear form under renaming the
hyperbolic pairs, and symmetry and the invertibility characterization of the split odd orthogonal
Gram matrix `LieAlgebra.Orthogonal.JB ι R`.

## Main results

* `Matrix.mem_so_iff_mem_skewAdjoint` identifies the orthogonal Lie algebra with the skew-adjoint
  matrices over any commutative ring with trivial star.
* `LieAlgebra.Orthogonal.mul_mul_transpose_mem_so`: congruence `A ↦ M A Mᵀ` maps `so n R` into
  `so m R` for any matrix `M : Matrix m n R`, in particular conjugation by orthogonal matrices.
* `LieAlgebra.Orthogonal.conjTranspose_mem_so`: the orthogonal Lie algebra is closed under
  conjugate transpose over a star additive monoid.
* `LieAlgebra.Orthogonal.apply_swap_of_mem_so`: the entries of an element of `so n R` satisfy
  `X j i = -X i j`.
* `LieAlgebra.Orthogonal.mul_indefiniteDiagonal_mem_so_iff`: `X ∈ 𝔰𝔬(p, q)` exactly when `X J` is
  skew-symmetric, for the Gram matrix `J = diag(1_p, -1_q)`.
* `LieAlgebra.Orthogonal.indefiniteDiagonal_of_isEmpty` and
  `LieAlgebra.Orthogonal.indefiniteDiagonal_eq_neg_one_of_isEmpty`: with no negative (respectively
  positive) coordinates the Gram matrix of the indefinite form is `1` (respectively `-1`).
* `LieAlgebra.Orthogonal.indefiniteDiagonal_apply_self_eq_one_or_eq_neg_one`,
  `LieAlgebra.Orthogonal.indefiniteDiagonal_apply_self_ne_zero`,
  `LieAlgebra.Orthogonal.indefiniteDiagonal_eq_fromBlocks`,
  `LieAlgebra.Orthogonal.isHermitian_indefiniteDiagonal`,
  `LieAlgebra.Orthogonal.star_indefiniteDiagonal`,
  `LieAlgebra.Orthogonal.indefiniteDiagonal_mul_indefiniteDiagonal`,
  `LieAlgebra.Orthogonal.isUnit_indefiniteDiagonal`,
  `LieAlgebra.Orthogonal.indefiniteDiagonal_mul_indefiniteDiagonal_mul` and
  `LieAlgebra.Orthogonal.inv_indefiniteDiagonal`: its diagonal entries are `±1` (hence nonzero
  over a nontrivial ring), it is `fromBlocks 1 0 0 (-1)`, it is Hermitian (self-adjoint), and it
  squares to one, so it is invertible and its own inverse.
* `LieAlgebra.Orthogonal.indefiniteDiagonal_mulVec_apply` and
  `LieAlgebra.Orthogonal.vecMul_indefiniteDiagonal_apply`: it scales the coordinates of a vector by
  its diagonal entries.
* `LieAlgebra.Orthogonal.mem_so'` and `LieAlgebra.Orthogonal.mem_so'_iff_forall`: membership in
  the indefinite orthogonal Lie algebra is the matrix equation `Xᵀ J = J (-X)`, or entrywise.
* `LieAlgebra.Orthogonal.diag_eq_zero_of_mem_so'`,
  `LieAlgebra.Orthogonal.apply_self_of_mem_so'`,
  `LieAlgebra.Orthogonal.apply_inr_inl_of_mem_so'` and
  `LieAlgebra.Orthogonal.apply_inr_inr_of_mem_so'`: entrywise, an element of `𝔰𝔬(p, q)` has zero
  diagonal (when `2` is regular), transposed off-diagonal blocks and a skew-symmetric lower
  diagonal block.
* `LieAlgebra.Orthogonal.isLieAbelian_so'`: `𝔰𝔬(p, q)` is abelian for `p + q ≤ 2` (when `2` is
  regular).
* `LieAlgebra.Orthogonal.transpose_mem_so'` and `LieAlgebra.Orthogonal.conjTranspose_mem_so'`: the
  indefinite orthogonal Lie algebra is closed under transpose, and under conjugate transpose over
  a star additive monoid.
* `LieAlgebra.Orthogonal.isSymm_JD`, `LieAlgebra.Orthogonal.isHermitian_JD`,
  `LieAlgebra.Orthogonal.JD_mul_JD` and `LieAlgebra.Orthogonal.isUnit_JD`: the split even
  orthogonal Gram matrix is symmetric, Hermitian, squares to one, and is invertible.
* `LieAlgebra.Orthogonal.JD_map`: a ring homomorphism applied entrywise keeps it.
* `LieAlgebra.Orthogonal.fromCols_mul_JD` and `LieAlgebra.Orthogonal.mul_fromBlocks_JD`:
  multiplying by it on the right exchanges the two blocks of columns.
* `LieAlgebra.Orthogonal.toBilin'_JD_comp_sumMap`: the split even orthogonal form is unchanged by
  renaming its hyperbolic pairs along an equivalence.
* `LieAlgebra.Orthogonal.isSymm_JB` and `LieAlgebra.Orthogonal.isUnit_JB_iff`: the split odd
  orthogonal Gram matrix is symmetric and is invertible if and only if two is a unit.
-/

public section

namespace Matrix

/-- Over a commutative ring with trivial star, the orthogonal Lie algebra is the skew-adjoint part
of the matrix algebra: the star of a matrix is its conjugate transpose, which is its transpose. -/
theorem mem_so_iff_mem_skewAdjoint {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [StarAddMonoid R] [TrivialStar R] (A : Matrix n n R) :
    A ∈ LieAlgebra.Orthogonal.so n R ↔ A ∈ skewAdjoint (Matrix n n R) := by
  rw [LieAlgebra.Orthogonal.mem_so, skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

end Matrix

namespace LieAlgebra.Orthogonal

open Matrix

section so

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Congruence `A ↦ M A Mᵀ` maps the orthogonal Lie algebra `so n R` into `so m R` for every
matrix `M : Matrix m n R`; for an orthogonal square matrix `M` this is conjugation by `M`. -/
theorem mul_mul_transpose_mem_so {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m n R)
    {A : Matrix n n R} (hA : A ∈ so n R) : M * A * Mᵀ ∈ so m R :=
  (mem_so _ _ _).mpr (transpose_mul_mul_transpose_eq_neg M ((mem_so _ _ A).mp hA))

/-- **Conjugate transpose preserves the orthogonal Lie algebra** of skew-symmetric matrices, over
any commutative ring with a compatible additive star operation. -/
theorem conjTranspose_mem_so [StarAddMonoid R] {X : Matrix n n R} (hX : X ∈ so n R) :
    Xᴴ ∈ so n R := by
  rw [mem_so] at hX ⊢
  rw [← conjTranspose_transpose_eq_transpose_conjTranspose, hX, conjTranspose_neg]

/-- The entries of an element of the orthogonal Lie algebra `so n R` are skew under swapping the
indices. -/
theorem apply_swap_of_mem_so {X : Matrix n n R} (hX : X ∈ so n R) (i j : n) : X j i = -X i j := by
  rw [← transpose_apply X i j, (mem_so n R X).1 hX, Matrix.neg_apply]

end so

section IndefiniteDiagonal

variable {p q R : Type*} [DecidableEq p] [DecidableEq q] [CommRing R]

/-- With no negative coordinates, the Gram matrix `diag(1, …, 1, -1, …, -1)` of the indefinite
form is the identity. -/
@[simp]
theorem indefiniteDiagonal_of_isEmpty [IsEmpty q] : indefiniteDiagonal p q R = 1 := by
  rw [indefiniteDiagonal, ← diagonal_one]
  congr 1
  ext (i | i)
  · rfl
  · exact isEmptyElim i

/-- With no positive coordinates, the Gram matrix of the indefinite form is minus the identity. -/
@[simp]
theorem indefiniteDiagonal_eq_neg_one_of_isEmpty [IsEmpty p] :
    indefiniteDiagonal p q R = -1 := by
  rw [indefiniteDiagonal, ← diagonal_one, diagonal_neg]
  congr 1
  ext (i | i)
  · exact isEmptyElim i
  · rfl

/-- Each diagonal entry of the Gram matrix of the indefinite form is `1` or `-1`. -/
theorem indefiniteDiagonal_apply_self_eq_one_or_eq_neg_one (i : p ⊕ q) :
    indefiniteDiagonal p q R i i = 1 ∨ indefiniteDiagonal p q R i i = -1 := by
  cases i <;> simp [indefiniteDiagonal]

/-- Over a nontrivial ring, the diagonal entries of the Gram matrix of the indefinite form are
nonzero. -/
theorem indefiniteDiagonal_apply_self_ne_zero [Nontrivial R] (i : p ⊕ q) :
    indefiniteDiagonal p q R i i ≠ 0 := by
  rcases indefiniteDiagonal_apply_self_eq_one_or_eq_neg_one (p := p) (q := q) (R := R) i
    with h | h <;> simp [h]

/-- The Gram matrix of the indefinite form is the block matrix `fromBlocks 1 0 0 (-1)`. -/
theorem indefiniteDiagonal_eq_fromBlocks :
    indefiniteDiagonal p q R = fromBlocks 1 0 0 (-1) := by
  ext (i | i) (j | j) <;> simp [indefiniteDiagonal, Matrix.one_apply, diagonal_apply, neg_ite]

/-- The Gram matrix of the indefinite form is Hermitian. -/
@[simp]
theorem isHermitian_indefiniteDiagonal [StarRing R] : (indefiniteDiagonal p q R).IsHermitian := by
  rw [Matrix.IsHermitian, indefiniteDiagonal, diagonal_conjTranspose]
  congr 1
  ext (i | i) <;> simp

/-- The Gram matrix of the indefinite form is self-adjoint. -/
@[simp]
theorem star_indefiniteDiagonal [StarRing R] :
    star (indefiniteDiagonal p q R) = indefiniteDiagonal p q R :=
  isHermitian_indefiniteDiagonal.star_eq

variable [Fintype p] [Fintype q]

/-- The Gram matrix `diag(1, …, 1, -1, …, -1)` of the indefinite form squares to one. -/
@[simp]
theorem indefiniteDiagonal_mul_indefiniteDiagonal :
    indefiniteDiagonal p q R * indefiniteDiagonal p q R = 1 := by
  rw [indefiniteDiagonal, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext (i | i) <;> simp

/-- The Gram matrix `diag(1, …, 1, -1, …, -1)` of the indefinite form is invertible; it is its
own inverse. -/
@[simp]
theorem isUnit_indefiniteDiagonal : IsUnit (indefiniteDiagonal p q R) :=
  IsUnit.of_mul_eq_one_right _ indefiniteDiagonal_mul_indefiniteDiagonal

/-- Multiplying twice on the left by the Gram matrix `diag(1, …, 1, -1, …, -1)` of the indefinite
form is the identity. -/
@[simp]
theorem indefiniteDiagonal_mul_indefiniteDiagonal_mul {m : Type*} (A : Matrix (p ⊕ q) m R) :
    indefiniteDiagonal p q R * (indefiniteDiagonal p q R * A) = A := by
  rw [← Matrix.mul_assoc, indefiniteDiagonal_mul_indefiniteDiagonal, Matrix.one_mul]

/-- The Gram matrix `diag(1, …, 1, -1, …, -1)` of the indefinite form is its own inverse. -/
@[simp]
theorem inv_indefiniteDiagonal : (indefiniteDiagonal p q R)⁻¹ = indefiniteDiagonal p q R :=
  inv_eq_left_inv indefiniteDiagonal_mul_indefiniteDiagonal

/-- The Gram matrix of the indefinite form acts on a vector by scaling its coordinates by the
diagonal entries `±1`. -/
@[simp]
theorem indefiniteDiagonal_mulVec_apply (v : p ⊕ q → R) (i : p ⊕ q) :
    (indefiniteDiagonal p q R *ᵥ v) i = indefiniteDiagonal p q R i i * v i := by
  simp [indefiniteDiagonal, mulVec_diagonal]

/-- The Gram matrix of the indefinite form acts on a row vector by scaling its coordinates by the
diagonal entries `±1`. -/
@[simp]
theorem vecMul_indefiniteDiagonal_apply (v : p ⊕ q → R) (i : p ⊕ q) :
    (v ᵥ* indefiniteDiagonal p q R) i = v i * indefiniteDiagonal p q R i i := by
  simp [indefiniteDiagonal, vecMul_diagonal]

end IndefiniteDiagonal

section so'

variable {p q R : Type*} [DecidableEq p] [DecidableEq q] [Fintype p] [Fintype q] [CommRing R]

/-- Membership in `𝔰𝔬(p, q)` is skew-adjointness for the indefinite Gram matrix `J`:
`Xᵀ J = J (-X)`. -/
theorem mem_so' {X : Matrix (p ⊕ q) (p ⊕ q) R} :
    X ∈ so' p q R ↔ Xᵀ * indefiniteDiagonal p q R = indefiniteDiagonal p q R * -X := by
  rw [so', mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]

/-- Membership in the indefinite orthogonal Lie algebra `so' p q R`, entrywise: `Nᵀ D = -(D N)`
for the diagonal Gram matrix `D = indefiniteDiagonal p q R`. -/
theorem mem_so'_iff_forall (N : Matrix (p ⊕ q) (p ⊕ q) R) :
    N ∈ so' p q R ↔
      ∀ a b, N b a * indefiniteDiagonal p q R b b = -(indefiniteDiagonal p q R a a * N a b) := by
  rw [mem_so', ← Matrix.ext_iff]
  simp [indefiniteDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The diagonal of an element of `𝔰𝔬(p, q)` vanishes when `2` is regular in `R`. -/
theorem diag_eq_zero_of_mem_so' {X : Matrix (p ⊕ q) (p ⊕ q) R} (hX : X ∈ so' p q R)
    (h2 : IsRegular (2 : R)) : X.diag = 0 := by
  funext a
  have h := (mem_so'_iff_forall X).mp hX a a
  apply h2.left
  dsimp only [Matrix.diag_apply, Pi.zero_apply]
  rcases a with a | a <;>
  · simp only [indefiniteDiagonal, Matrix.diagonal_apply_eq, Sum.elim_inl, Sum.elim_inr,
      mul_one, one_mul, mul_neg, neg_mul, neg_neg] at h
    grind

/-- The diagonal entries of an element of `𝔰𝔬(p, q)` vanish when `2` is regular in `R`. -/
theorem apply_self_of_mem_so' {X : Matrix (p ⊕ q) (p ⊕ q) R} (hX : X ∈ so' p q R)
    (h2 : IsRegular (2 : R)) (a : p ⊕ q) : X a a = 0 :=
  congrFun (diag_eq_zero_of_mem_so' hX h2) a

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- `𝔰𝔬(p, q)` is abelian when `p + q ≤ 2`, over any commutative ring in which `2` is regular. -/
theorem isLieAbelian_so' (h2 : IsRegular (2 : R))
    (hpq : Fintype.card p + Fintype.card q ≤ 2) : IsLieAbelian (so' p q R) := by
  refine ⟨fun X Y ↦ Subtype.ext (Matrix.ext fun a b ↦ ?_)⟩
  by_cases hab : a = b
  · simpa [hab] using apply_self_of_mem_so' ⁅X, Y⁆.property h2 b
  have hmem (c : p ⊕ q) : c = a ∨ c = b := by
    by_contra! hc
    have := Finset.card_le_univ {c, a, b}
    rw [Finset.card_eq_three.mpr ⟨c, a, b, hc.1, hc.2, hab, rfl⟩, Fintype.card_sum] at this
    omega
  -- There is no third index, and the diagonals of `Z` and `W` vanish.
  have hmul (Z W : so' p q R) : (Z.val * W.val) a b = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rcases hmem c with rfl | rfl
    · rw [apply_self_of_mem_so' Z.property h2, zero_mul]
    · rw [apply_self_of_mem_so' W.property h2, mul_zero]
  simp [Ring.lie_def, hmul]

/-- The off-diagonal blocks of an element of `𝔰𝔬(p, q)` are transposes of each other. -/
theorem apply_inr_inl_of_mem_so' {X : Matrix (p ⊕ q) (p ⊕ q) R} (hX : X ∈ so' p q R) (i : p)
    (j : q) : X (.inr j) (.inl i) = X (.inl i) (.inr j) := by
  simpa [indefiniteDiagonal] using (mem_so'_iff_forall X).mp hX (.inl i) (.inr j)

/-- The lower diagonal block of an element of `𝔰𝔬(p, q)` is skew-symmetric. -/
theorem apply_inr_inr_of_mem_so' {X : Matrix (p ⊕ q) (p ⊕ q) R} (hX : X ∈ so' p q R)
    (j j' : q) : X (.inr j') (.inr j) = -X (.inr j) (.inr j') := by
  simpa [indefiniteDiagonal, neg_eq_iff_eq_neg] using
    (mem_so'_iff_forall X).mp hX (.inr j) (.inr j')

/-- The indefinite orthogonal Lie algebra `𝔰𝔬(p, q)` is closed under transpose. -/
theorem transpose_mem_so' {X : Matrix (p ⊕ q) (p ⊕ q) R} (hX : X ∈ so' p q R) :
    Xᵀ ∈ so' p q R := by
  rw [mem_so'] at hX ⊢
  set J := indefiniteDiagonal p q R
  have hJ : J * J = 1 := indefiniteDiagonal_mul_indefiniteDiagonal
  have h1 : J * X = -(Xᵀ * J) := by rw [hX, Matrix.mul_neg, neg_neg]
  calc Xᵀᵀ * J = J * (J * X) * J := by
        rw [transpose_transpose, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
    _ = J * -Xᵀ := by rw [h1]; simp [Matrix.mul_assoc, hJ]

/-- Multiplying by the Gram matrix `J = diag(1_p, -1_q)` identifies `𝔰𝔬(p, q)` with the
skew-symmetric matrices: `X ∈ 𝔰𝔬(p, q)` exactly when `X J` is skew-symmetric. -/
theorem mul_indefiniteDiagonal_mem_so_iff {X : Matrix (p ⊕ q) (p ⊕ q) R} :
    X * indefiniteDiagonal p q R ∈ so (p ⊕ q) R ↔ X ∈ so' p q R := by
  have hJ : (indefiniteDiagonal p q R)ᵀ = indefiniteDiagonal p q R := by
    rw [indefiniteDiagonal, diagonal_transpose]
  -- skew-symmetry of `X J` is the defining equation of `𝔰𝔬(p, q)` for `Xᵀ`
  have h : X * indefiniteDiagonal p q R ∈ so (p ⊕ q) R ↔ Xᵀ ∈ so' p q R := by
    rw [mem_so, mem_so', transpose_mul, hJ, transpose_transpose, Matrix.mul_neg, eq_comm,
      neg_eq_iff_eq_neg]
  exact h.trans ⟨fun hX ↦ by simpa using transpose_mem_so' hX, transpose_mem_so'⟩

/-- The indefinite orthogonal Lie algebra `𝔰𝔬(p, q)` is closed under conjugate transpose over a
commutative ring with a compatible additive star operation. -/
theorem conjTranspose_mem_so' [StarAddMonoid R] {X : Matrix (p ⊕ q) (p ⊕ q) R}
    (hX : X ∈ so' p q R) : Xᴴ ∈ so' p q R := by
  rw [mem_so'_iff_forall] at hX ⊢
  intro a b
  have h := congrArg star (hX b a)
  cases a <;> cases b <;> simpa [indefiniteDiagonal, Matrix.conjTranspose_apply, star_neg] using h

end so'

section SplitOrthogonal

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- The Gram matrix of the split even orthogonal form is symmetric. -/
@[simp]
theorem isSymm_JD : (JD ι R).IsSymm := by
  simp [Matrix.IsSymm, JD, Matrix.fromBlocks_transpose]

/-- The hyperbolic Gram matrix `(0 1; 1 0)` is Hermitian. -/
@[simp]
theorem isHermitian_JD [StarRing R] : (JD ι R).IsHermitian := by
  simp [IsHermitian, JD, fromBlocks_conjTranspose]

/-- The hyperbolic Gram matrix `(0 1; 1 0)` is its own inverse. -/
@[simp]
theorem JD_mul_JD [Fintype ι] : JD ι R * JD ι R = 1 := by
  simp [JD, fromBlocks_multiply]

/-- The hyperbolic Gram matrix `(0 1; 1 0)` is invertible. -/
@[simp]
theorem isUnit_JD [Fintype ι] : IsUnit (JD ι R) :=
  IsUnit.of_mul_eq_one_right _ JD_mul_JD

/-- A ring homomorphism maps the hyperbolic Gram matrix `(0 1; 1 0)` to the same matrix. -/
@[simp]
theorem JD_map {S : Type*} [CommRing S] (f : R →+* S) : (JD ι R).map f = JD ι S := by
  simp [JD, fromBlocks_map]

/-- Multiplying by the hyperbolic Gram matrix `(0 1; 1 0)` on the right exchanges the two blocks of
columns. -/
@[simp]
theorem fromCols_mul_JD {m : Type*} [Fintype ι] (L K : Matrix m ι R) :
    fromCols L K * JD ι R = fromCols K L := by
  simp [JD, fromCols_mul_fromBlocks]

/-- Multiplying by `diag((0 1; 1 0), B)` on the right exchanges the first two blocks of columns and
multiplies the third by `B`. -/
theorem mul_fromBlocks_JD {m n l : Type*} [Fintype ι] [Fintype n] (M : Matrix m ((ι ⊕ ι) ⊕ n) R)
    (B : Matrix n l R) :
    M * fromBlocks (JD ι R) 0 0 B =
      fromCols (fromCols (M.submatrix id (Sum.inl ∘ Sum.inr)) (M.submatrix id (Sum.inl ∘ Sum.inl)))
        (M.submatrix id Sum.inr * B) := by
  obtain ⟨M₁, M₂, rfl⟩ : ∃ M₁ M₂, M = fromCols M₁ M₂ := ⟨_, _, (fromCols_toCols M).symm⟩
  obtain ⟨L, K, rfl⟩ : ∃ L K, M₁ = fromCols L K := ⟨_, _, (fromCols_toCols M₁).symm⟩
  rw [fromCols_mul_fromBlocks, fromCols_mul_JD, Matrix.mul_zero, Matrix.mul_zero, add_zero,
    zero_add]
  ext i ((j | j) | j) <;> simp [Matrix.mul_apply]

/-- The split even orthogonal form does not depend on the names of the hyperbolic pairs:
renaming both isotropic blocks along an equivalence preserves its values. -/
theorem toBilin'_JD_comp_sumMap {κ : Type*} [DecidableEq κ] [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (v w : κ ⊕ κ → R) :
    (JD ι R).toBilin' (fun s => v (Sum.map e e s)) (fun s => w (Sum.map e e s)) =
      (JD κ R).toBilin' v w := by
  simp only [Matrix.toBilin'_apply', JD, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
    Matrix.one_mulVec, zero_add, add_zero, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Function.comp_apply, Sum.map_inl, Sum.map_inr]
  exact congrArg₂ (· + ·) (Equiv.sum_comp e fun j => v (.inl j) * w (.inr j))
    (Equiv.sum_comp e fun j => v (.inr j) * w (.inl j))

/-- The Gram matrix of the split odd orthogonal form is symmetric. -/
@[simp]
theorem isSymm_JB : (JB ι R).IsSymm := by
  simp [Matrix.IsSymm, JB, JD, Matrix.fromBlocks_transpose]

/-- The Gram matrix of the split odd orthogonal form is invertible if and only if two is a
unit. -/
@[simp]
theorem isUnit_JB_iff [Fintype ι] : IsUnit (JB ι R) ↔ IsUnit (2 : R) := by
  constructor
  · intro hJB
    obtain ⟨M, hM⟩ := isUnit_iff_exists_inv.mp hJB
    refine IsUnit.of_mul_eq_one (M (.inl ()) (.inl ())) ?_
    simpa [JB, Matrix.mul_apply] using congrFun (congrFun hM (.inl ())) (.inl ())
  · rintro ⟨u, hu⟩
    refine isUnit_iff_exists_inv.mpr
      ⟨Matrix.fromBlocks ((↑(u⁻¹) : R) • 1) 0 0 (JD ι R), ?_⟩
    simp [JB, JD, Matrix.fromBlocks_multiply, Matrix.mul_smul, ← hu, smul_smul]

end SplitOrthogonal

end LieAlgebra.Orthogonal
