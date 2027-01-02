/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Star.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Data.Matrix.DotProduct

/-!
# Quadratic forms, idempotents, and the number of symmetric matrices

For a symmetric matrix `A` over a commutative ring, every congruent matrix `P A Pᵀ` is symmetric,
and the quadratic form `x ↦ xᵀ A x` satisfies the polarization identities
`(x ± y)ᵀ A (x ± y) = xᵀ A x + yᵀ A y ± 2 xᵀ A y`. If moreover `A` is invertible, translating `x`
by `A y` changes the quadratic form of `A⁻¹` by
`(x + A y)ᵀ A⁻¹ (x + A y) = xᵀ A⁻¹ x + 2 xᵀ y + yᵀ A y`. The matrix `N M⁻¹` is symmetric
whenever `Mᵀ N` is. Over a commutative semiring, a right inverse of a symmetric
matrix up to a cancellable scalar is symmetric.

For a symmetric integer matrix `A` and an integer vector `m`, the quadratic form
`mᵀ A m = ∑ᵢⱼ mᵢ mⱼ aᵢⱼ` agrees modulo two with `∑ᵢ mᵢ aᵢᵢ`: its off-diagonal part is even
because the summand is symmetric under swapping the indices, and `mᵢ² ≡ mᵢ` modulo two. In
particular `∑ᵢ mᵢ aᵢᵢ` is even whenever `mᵀ A m = 0`, for instance whenever `A m = 0`.

A symmetric idempotent matrix fixes each of its rows, since each row is also a column. A
symmetric matrix kills a vector exactly when the vector is orthogonal to the range of its action.
A finite sum of symmetric matrices is symmetric.

If a symmetric matrix over an ordered ring has nonpositive off-diagonal entries and constant row
sums `d` on a block `O`, the Laplacian identity
`∑_{i, i' ∈ O} A i i' (sᵢ - sᵢ')² = 2 (d ∑ sᵢ² - ∑_{i, i' ∈ O} sᵢ A i i' sᵢ')` bounds the quadratic
form on `O` below by `d ∑ sᵢ²`.

For a symmetric matrix `M` over a commutative ring and vectors `a`, `ψ`, the form of `M` at the
entrywise product `a ψ` differs from `(a a ψ)ᵀ M ψ` by half of `∑_{x,y} M_xy (a_x - a_y)² ψ_x ψ_y`,
the identity of Duval and Reiner; when `M ψ = θ ψ`, `(a a ψ)ᵀ M ψ` is `θ` times the squared norm of
`a ψ`, and the signs of the terms control the form of `M` on vectors `a ψ`.

A symmetric matrix whose entries are divisible by `c` is `c • F` for a symmetric `F`; if its
diagonal entries are also divisible by `2 * c`, it is `c • (D + Dᵀ)`, the shape in which even
forms enter Hensel-type arguments when `2` is not a unit. The inverse of an invertible symmetric
matrix with even diagonal has even diagonal, and the trace of the product of two symmetric
matrices, one of them with even diagonal, is even.

If `G` is symmetric and `G * H = a • 1`, a symmetric perturbation `G - (a * r) • E` with `2 ∣ r`
has determinant `(1 + 2 r t) det G`, provided `H` or `E` has even diagonal. Indeed
`G - (a * r) • E = G * (1 - r • (H * E))`, so to first order the determinant changes by
`-r tr(E H) det G`; since `det G • H = a • adjugate G` is symmetric, this term is `-2 r s det G`
for some `s`. No cancellation is needed, so `a` may be a zero divisor.

A symmetric `n × n` matrix is determined by its entries on and above the diagonal, that is by a
function on the unordered pairs `Sym2 n`, so there are `#R ^ (n (n + 1) / 2)` of them. For
linearly ordered indices, the diagonal entries and the entries strictly above the diagonal can be
chosen freely. More generally, for an alternating matrix `Q` the solutions `S` of `S - Sᵀ = Q` are
determined in the same way by their entries on and above the diagonal, in every characteristic.

A symmetric matrix on `ι ⊕ Unit` is the same as a symmetric matrix on `ι` together with a border
column and a corner, the transpose of the column filling the last row.

Over a commutative star semiring, a star-invariant congruence `Jᵀ * G * J = H` with `H` symmetric
preserves the star-bilinear pairing: `(J *ᵥ v) ⬝ᵥ G *ᵥ star (J *ᵥ v) = star v ⬝ᵥ H *ᵥ v`.

## Main results

* `Matrix.isSymm_vecMulVec_self`: the outer product `v vᵀ` of a vector with itself is symmetric.
* `Matrix.IsSymm.sum`: a finite sum of symmetric matrices is symmetric.
* `Function.Even.isSymm_of_sub`: for an even function `γ` the matrix `(γ(xᵢ - xⱼ))` is symmetric.
* `Matrix.IsSymm.mul_mul_transpose`: a congruence `P A Pᵀ` of a symmetric matrix is symmetric.
* `Matrix.IsSymm.mul_transpose_sub_transpose_mul_eq_neg_smul`: for symmetric `H`, transposition
  takes an eigenvector `X` of `X ↦ H * X - X * H` to an eigenvector for the opposite eigenvalue.
* `Matrix.IsSymm.inv_transpose_mul_mul`: if `A` is symmetric, then so is `(Fᵀ A F)⁻¹`.
* `Matrix.IsSymm.of_mul_eq_smul_one`: if `G` is symmetric and `G * H = a • 1` with `a` regular,
  then `H` is symmetric.
* `Matrix.isSymm_mul_nonsing_inv_of_transpose_mul_eq`: `N M⁻¹` is symmetric when `Mᵀ N` is.
* `Matrix.transpose_inv_eq_smul_iff`: an invertible matrix satisfies `Cᵀ = ε C` exactly when its
  inverse does.
* `Matrix.IsSymm.add_dotProduct_mulVec_add` and `Matrix.IsSymm.sub_dotProduct_mulVec_sub`: the
  polarization identities for a symmetric matrix.
* `Matrix.IsSymm.sub_smul_dotProduct_mulVec_sub_smul`: the bilinear form of a symmetric matrix on
  the residuals of two vectors after projection along a third.
* `Matrix.IsSymm.add_mulVec_dotProduct_inv_mulVec_add_mulVec`: for an invertible symmetric `A`,
  `(x + A y)ᵀ A⁻¹ (x + A y) = xᵀ A⁻¹ x + 2 xᵀ y + yᵀ A y`.
* `Matrix.IsSymm.dotProduct_eq_zero_of_mem_eigenspace`: distinct eigenspaces of a symmetric matrix
  are orthogonal.
* `Matrix.IsSymm.even_sum_mul_diag_iff_even_dotProduct_mulVec`: if `A` is a symmetric integer
  matrix then `∑ᵢ mᵢ aᵢᵢ` is even if and only if `mᵀ A m` is.
* `Matrix.IsSymm.even_sum_mul_diag_of_dotProduct_mulVec_eq_zero`: if `A` is a symmetric integer
  matrix and `mᵀ A m = 0`, then `∑ᵢ mᵢ aᵢᵢ` is even.
* `Matrix.IsSymm.mulVec_eq_zero_iff_forall_dotProduct_eq_zero`: a symmetric matrix kills a vector
  exactly when the vector is orthogonal to the range of its action.
* `Matrix.IsSymm.mulVec_row_of_isIdempotentElem`: a symmetric idempotent matrix fixes its rows.
* `Matrix.IsSymm.mul_sum_sq_le`: with nonpositive off-diagonal entries and constant row sums `d`
  on a block `O`, `d ∑_{i ∈ O} sᵢ² ≤ ∑_{i, i' ∈ O} sᵢ A i i' sᵢ'`.
* `Matrix.IsSymm.sum_sum_mul_sub_sq_mul_mul`: for symmetric `M`,
  `∑_{x,y} M_xy (a_x - a_y)² ψ_x ψ_y = 2 ((a a ψ)ᵀ M ψ - (a ψ)ᵀ M (a ψ))`; for `M ψ = θ ψ` the first
  term is `θ` times the squared norm of `a ψ`
  (`Matrix.IsSymm.sum_sum_mul_sub_sq_mul_mul_of_mulVec_eq_smul`).
* `Matrix.IsSymm.exists_eq_smul`: a symmetric matrix with entries divisible by `c` is `c • F` for a
  symmetric `F`.
* `Matrix.IsSymm.exists_eq_smul_add_transpose`: a symmetric matrix with entries divisible by `c`
  and diagonal entries divisible by `2 * c` is `c • (D + Dᵀ)`.
* `Matrix.IsSymm.two_dvd_inv_apply_self`: the inverse of a symmetric matrix with even diagonal has
  even diagonal.
* `Matrix.IsSymm.two_dvd_trace_mul`: the trace of the product of two symmetric matrices, the second
  with even diagonal, is even.
* `Matrix.IsSymm.exists_det_sub_smul_eq_mul_det`: perturbing a symmetric matrix with an inverse up
  to the scalar `a` by `(a * r) • E` multiplies its determinant by an element of `1 + 2 r R`.
* `Matrix.natCard_isSymm`: the number of symmetric `n × n` matrices over `R` is
  `Nat.card R ^ (n + 1).choose 2`.
* `Matrix.isSymmSumUnitEquiv`: a symmetric matrix on `ι ⊕ Unit` is a symmetric matrix on `ι`
  bordered by a column, its transpose and a corner.
* `Matrix.isSymmDiagUpperEquiv`: a symmetric matrix on a linearly ordered index type is the same as
  a free choice of its diagonal entries and its entries strictly above the diagonal;
  `Matrix.isSymmDiagUpperIndex` names the parameter that each entry equals.
* `Matrix.subTransposeEqEquiv`: for an alternating `Q`, the solutions of `S - Sᵀ = Q` are
  parametrized by the functions on `Sym2 n`.
* `Matrix.dotProduct_mulVec_star_mulVec`: a star-invariant congruence `Jᵀ * G * J = H` with `H`
  symmetric preserves the star-bilinear pairing.
* `Matrix.exists_star_dotProduct_map_mulVec_eq_and_dotProduct_map_mul_mulVec_eq`: for a
  congruence `Jᵀ * G' * J = G` with `G'` symmetric, pairing with `v` through `G' * J` is the
  Hermitian product with a vector of the same norm.

## References

* A. M. Duval and V. Reiner, *Perron–Frobenius type results and discrete versions of nodal domain
  theorems*, Linear Algebra Appl. 294 (1999), 259–268.
* K. Naderi and K. Pankrashkin, *Introduction to Spectral Graph Theory*, Compact Textbooks in
  Mathematics, Birkhäuser, 2025, Lemma 3.3.4.
-/

public section

namespace Matrix

open Finset

/-- The outer product `v vᵀ` of a vector `v` with itself is symmetric. -/
theorem isSymm_vecMulVec_self {n α : Type*} [CommMagma α] (v : n → α) :
    (vecMulVec v v).IsSymm :=
  transpose_vecMulVec v v

/-- If `H` is symmetric and `X` is an eigenvector of the commutator with `H`, then `Xᵀ` is an
eigenvector for the opposite eigenvalue. -/
theorem IsSymm.mul_transpose_sub_transpose_mul_eq_neg_smul {n R S : Type*} [Fintype n]
    [AddCommGroup R] [CommMagma R] [SMul S R] {H X : Matrix n n R} (hH : H.IsSymm) {c : S}
    (h : H * X - X * H = c • X) : H * Xᵀ - Xᵀ * H = -(c • Xᵀ) := by
  rw [← transpose_smul, ← h, transpose_sub, transpose_mul, transpose_mul, hH.eq, neg_sub]

/-- A finite sum of symmetric matrices is symmetric. -/
theorem IsSymm.sum {ι R n : Type*} [AddCommMonoid R] {s : Finset ι} {A : ι → Matrix n n R}
    (hA : ∀ i ∈ s, (A i).IsSymm) : (∑ i ∈ s, A i).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i hi => (hA i hi).eq

/-- For an even `γ` and points `x : ι → G`, the matrix `(γ(xᵢ - xⱼ))` is symmetric. -/
theorem _root_.Function.Even.isSymm_of_sub {G R ι : Type*} [SubtractionMonoid G] {γ : G → R}
    (heven : Function.Even γ) (x : ι → G) :
    (of fun i j ↦ γ (x i - x j)).IsSymm :=
  IsSymm.ext fun i j ↦ by simp only [of_apply, ← neg_sub (x i), heven.eq]

/-- A congruence `P A Pᵀ` of a symmetric matrix `A` is symmetric. -/
theorem IsSymm.mul_mul_transpose {m n R : Type*} [Fintype n] [NonUnitalCommSemiring R]
    {A : Matrix n n R} (hA : A.IsSymm) (P : Matrix m n R) : (P * A * Pᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

/-- If `A` is symmetric, then so is `(Fᵀ A F)⁻¹`. -/
theorem IsSymm.inv_transpose_mul_mul {m n R : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [CommRing R] {A : Matrix n n R} (hA : A.IsSymm) (F : Matrix n m R) :
    ((Fᵀ * A * F)⁻¹).IsSymm := by
  simpa only [transpose_transpose] using (hA.mul_mul_transpose Fᵀ).inv

/-- A right inverse of a symmetric matrix up to a cancellable scalar is symmetric. -/
theorem IsSymm.of_mul_eq_smul_one {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    {G H : Matrix n n R} {a : R} (hG : G.IsSymm) (ha : IsLeftRegular a) (hGH : G * H = a • 1) :
    H.IsSymm := by
  -- The symmetric congruence Hᵀ * G * H equals a • Hᵀ.
  have h : (a • Hᵀ).IsSymm := by
    simpa only [transpose_transpose, Matrix.mul_assoc, hGH, Matrix.mul_smul, Matrix.mul_one]
      using hG.mul_mul_transpose Hᵀ
  refine IsSymm.ext fun i j ↦ ha ?_
  simpa only [Matrix.smul_apply, smul_eq_mul, transpose_apply] using h.apply j i

/-- If `Mᵀ N` is symmetric, then so is `N M⁻¹`. For a frame `M + i N` of a Lagrangian subspace
of `ℂⁿ` with invertible `M`, this is the symmetric matrix whose graph is the Lagrangian. When `M`
is singular, `M⁻¹ = 0`. -/
theorem isSymm_mul_nonsing_inv_of_transpose_mul_eq {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {M N : Matrix n n R} (h : Mᵀ * N = Nᵀ * M) : (N * M⁻¹).IsSymm := by
  by_cases hM : IsUnit M.det
  swap
  · rw [nonsing_inv_apply_not_isUnit _ hM, Matrix.mul_zero]
    exact isSymm_zero
  have hMT : IsUnit Mᵀ.det := by rwa [det_transpose]
  calc (N * M⁻¹)ᵀ = Mᵀ⁻¹ * (Nᵀ * M) * M⁻¹ := by
        rw [transpose_mul, transpose_nonsing_inv, Matrix.mul_assoc, Matrix.mul_assoc,
          mul_nonsing_inv _ hM, Matrix.mul_one]
    _ = N * M⁻¹ := by
        rw [← h, ← Matrix.mul_assoc, nonsing_inv_mul _ hMT, Matrix.one_mul]

/-- An invertible matrix `C` satisfies `Cᵀ = ε C` exactly when its inverse does. For `ε = 1` and
`ε = -1` these are the symmetric and the skew-symmetric matrices. -/
theorem transpose_inv_eq_smul_iff {I R : Type*} [CommRing R] [DecidableEq I] [Fintype I]
    {C : Matrix I I R} (hC : IsUnit C) {ε : R} : C⁻¹ᵀ = ε • C⁻¹ ↔ Cᵀ = ε • C := by
  have key {D : Matrix I I R} (hD : IsUnit D) (h : Dᵀ = ε • D) : D⁻¹ᵀ = ε • D⁻¹ := by
    have hdet := (isUnit_iff_isUnit_det D).mp hD
    have h1 : ε • D⁻¹ᵀ * D = 1 := by
      rw [Matrix.smul_mul, ← Matrix.mul_smul, ← h, ← transpose_mul, mul_nonsing_inv _ hdet,
        transpose_one]
    simpa using congrArg transpose (inv_eq_left_inv h1)
  refine ⟨fun h ↦ ?_, key hC⟩
  simpa [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det C).mp hC)] using
    key (isUnit_nonsing_inv_iff.mpr hC) h

/-- Expanding the quadratic form of a symmetric matrix at a sum. -/
theorem IsSymm.add_dotProduct_mulVec_add {ι R : Type*} [Fintype ι] [CommSemiring R]
    {A : Matrix ι ι R} (hA : A.IsSymm) (x y : ι → R) :
    (x + y) ⬝ᵥ A *ᵥ (x + y) = x ⬝ᵥ A *ᵥ x + y ⬝ᵥ A *ᵥ y + 2 * (x ⬝ᵥ A *ᵥ y) := by
  rw [Matrix.add_dotProduct_mulVec_add, hA.eq, add_mulVec, dotProduct_add,
    hA.dotProduct_mulVec_comm (x := y) (y := x)]
  ring

/-- Expanding the quadratic form of a symmetric matrix at a difference. -/
theorem IsSymm.sub_dotProduct_mulVec_sub {ι R : Type*} [Fintype ι] [CommRing R]
    {A : Matrix ι ι R} (hA : A.IsSymm) (x y : ι → R) :
    (x - y) ⬝ᵥ A *ᵥ (x - y) = x ⬝ᵥ A *ᵥ x + y ⬝ᵥ A *ᵥ y - 2 * (x ⬝ᵥ A *ᵥ y) := by
  rw [sub_eq_add_neg, hA.add_dotProduct_mulVec_add, mulVec_neg, neg_dotProduct, dotProduct_neg,
    dotProduct_neg, neg_neg]
  ring

/-- The bilinear form of a symmetric matrix on the residuals of `x` and `y` after projection along a
vector `v` with `vᵀ A v ≠ 0`. -/
theorem IsSymm.sub_smul_dotProduct_mulVec_sub_smul {ι K : Type*} [Fintype ι] [Field K]
    {A : Matrix ι ι K} (hA : A.IsSymm) {v : ι → K} (hv : v ⬝ᵥ A *ᵥ v ≠ 0) (x y : ι → K) :
    (x - ((v ⬝ᵥ A *ᵥ x) / (v ⬝ᵥ A *ᵥ v)) • v) ⬝ᵥ
        A *ᵥ (y - ((v ⬝ᵥ A *ᵥ y) / (v ⬝ᵥ A *ᵥ v)) • v) =
      ((v ⬝ᵥ A *ᵥ v) * (x ⬝ᵥ A *ᵥ y) - (v ⬝ᵥ A *ᵥ x) * (v ⬝ᵥ A *ᵥ y)) / (v ⬝ᵥ A *ᵥ v) := by
  simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, hA.dotProduct_mulVec_comm (x := x) (y := v)]
  field_simp
  ring

/-- Translating `x` by `A y` in the quadratic form of the inverse of an invertible symmetric
matrix: `(x + A y)ᵀ A⁻¹ (x + A y) = xᵀ A⁻¹ x + 2 xᵀ y + yᵀ A y`. -/
theorem IsSymm.add_mulVec_dotProduct_inv_mulVec_add_mulVec {ι R : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing R] {A : Matrix ι ι R} (hA : A.IsSymm) (hdet : IsUnit A.det)
    (x y : ι → R) :
    (x + A *ᵥ y) ⬝ᵥ A⁻¹ *ᵥ (x + A *ᵥ y) = x ⬝ᵥ A⁻¹ *ᵥ x + 2 * (x ⬝ᵥ y) + y ⬝ᵥ A *ᵥ y := by
  -- `A⁻¹ (A y) = y` and, by symmetry of `A`, `(A y)ᵀ A⁻¹ x = yᵀ A (A⁻¹ x) = xᵀ y`.
  have hinv : A⁻¹ *ᵥ (A *ᵥ y) = y := by
    rw [mulVec_mulVec, nonsing_inv_mul A hdet, one_mulVec]
  have hswap : (A *ᵥ y) ⬝ᵥ A⁻¹ *ᵥ x = x ⬝ᵥ y := by
    rw [dotProduct_comm, hA.dotProduct_mulVec_comm, mulVec_mulVec, mul_nonsing_inv A hdet,
      one_mulVec, dotProduct_comm]
  rw [mulVec_add, hinv, add_dotProduct, dotProduct_add, dotProduct_add, hswap,
    dotProduct_comm (A *ᵥ y) y]
  ring

/-- **Distinct eigenspaces of a symmetric matrix are orthogonal** for the dot product, over a ring
without zero divisors: `ν (u ⬝ᵥ v) = u ⬝ᵥ A v = v ⬝ᵥ A u = μ (u ⬝ᵥ v)`. -/
theorem IsSymm.dotProduct_eq_zero_of_mem_eigenspace {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [NoZeroDivisors R] {A : Matrix ι ι R} (hA : A.IsSymm) {μ ν : R} (h : μ ≠ ν)
    {u v : ι → R} (hu : u ∈ Module.End.eigenspace A.toLin' μ)
    (hv : v ∈ Module.End.eigenspace A.toLin' ν) : u ⬝ᵥ v = 0 := by
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply', mulVecLin_apply] at hu hv
  have key := hA.dotProduct_mulVec_comm (x := u) (y := v)
  rw [hu, hv, dotProduct_smul, dotProduct_smul, dotProduct_comm v, smul_eq_mul, smul_eq_mul,
    ← sub_eq_zero, ← sub_mul] at key
  exact (mul_eq_zero.1 key).resolve_left (sub_ne_zero.2 h.symm)

/-- If `A` is a symmetric integer matrix and `m` is an integer vector, then `∑ᵢ mᵢ aᵢᵢ` has the
same parity as the quadratic form `mᵀ A m`. The individual terms `mᵢ aᵢᵢ` need not be even. -/
theorem IsSymm.even_sum_mul_diag_iff_even_dotProduct_mulVec {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℤ} (hA : A.IsSymm) (m : ι → ℤ) :
    Even (∑ i, m i * A i i) ↔ Even (m ⬝ᵥ A *ᵥ m) := by
  classical
  have hoff : Even (∑ i, ∑ j ∈ univ.erase i, m i * m j * A i j) :=
    univ.even_sum_sum_erase fun i _ j _ ↦ by rw [hA.apply i j]; ring
  have hcorr : Even (∑ i, (m i * m i * A i i - m i * A i i)) := by
    rw [even_iff_two_dvd]
    refine Finset.dvd_sum fun i _ ↦ ?_
    obtain ⟨c, hc⟩ := (Int.even_mul_pred_self (m i)).two_dvd
    exact ⟨c * A i i, by linear_combination A i i * hc⟩
  have htotal : m ⬝ᵥ A *ᵥ m = ∑ i, ∑ j, m i * m j * A i j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  -- Splitting off the diagonal, `mᵀ A m` is `∑ᵢ mᵢ aᵢᵢ` plus the two even sums above.
  have hsum : m ⬝ᵥ A *ᵥ m = (∑ i, m i * A i i) +
      ((∑ i, (m i * m i * A i i - m i * A i i)) +
        ∑ i, ∑ j ∈ univ.erase i, m i * m j * A i j) := by
    have hrow (i : ι) : ∑ j, m i * m j * A i j = m i * A i i +
        ((m i * m i * A i i - m i * A i i) + ∑ j ∈ univ.erase i, m i * m j * A i j) := by
      rw [← Finset.add_sum_erase univ (fun j ↦ m i * m j * A i j) (mem_univ i)]
      ring
    rw [htotal, Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
  rw [hsum, Int.even_add]
  exact ⟨fun h ↦ iff_of_true h (hcorr.add hoff), fun h ↦ h.mpr (hcorr.add hoff)⟩

/-- If `A` is a symmetric integer matrix and `m` is an integer vector with `mᵀ A m = 0`, then
`∑ᵢ mᵢ aᵢᵢ` is even. The individual terms `mᵢ aᵢᵢ` need not be even. -/
theorem IsSymm.even_sum_mul_diag_of_dotProduct_mulVec_eq_zero {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℤ} (hA : A.IsSymm) {m : ι → ℤ} (hm : m ⬝ᵥ A *ᵥ m = 0) :
    Even (∑ i, m i * A i i) :=
  (hA.even_sum_mul_diag_iff_even_dotProduct_mulVec m).2 (hm ▸ Even.zero)

/-- A symmetric idempotent matrix fixes each of its rows, since the row `A i` is also the column
`A *ᵥ Pi.single i 1`. -/
theorem IsSymm.mulVec_row_of_isIdempotentElem {ι R : Type*} [Fintype ι] [Semiring R]
    {A : Matrix ι ι R} (hS : A.IsSymm) (hI : IsIdempotentElem A) (i : ι) : A *ᵥ A i = A i := by
  classical
  have hcol : A *ᵥ Pi.single i 1 = A i := by
    ext j
    rw [mulVec_single_one, col_apply, hS.apply]
  rw [← hcol, mulVec_mulVec, hI.eq]

/-- A symmetric matrix kills a vector exactly when the vector is orthogonal to the range of its
action. -/
theorem IsSymm.mulVec_eq_zero_iff_forall_dotProduct_eq_zero {ι R : Type*} [Fintype ι]
    [CommSemiring R] {P : Matrix ι ι R} (hP : P.IsSymm) (z : ι → R) :
    P *ᵥ z = 0 ↔ ∀ f ∈ LinearMap.range P.mulVecLin, z ⬝ᵥ f = 0 := by
  constructor
  · rintro hz _ ⟨u, rfl⟩
    rw [mulVecLin_apply, hP.dotProduct_mulVec_comm, hz, dotProduct_zero]
  · refine fun h => dotProduct_eq_zero_iff.mp fun u => ?_
    rw [dotProduct_comm, hP.dotProduct_mulVec_comm]
    exact h _ ⟨u, rfl⟩

/-- **A Laplacian bound on a block with constant row sums.** If a symmetric matrix `A` over an
ordered commutative ring has nonpositive off-diagonal entries and constant row sums `d` on a
finite set `O` of indices, then `d ∑_{i ∈ O} sᵢ² ≤ ∑_{i, i' ∈ O} sᵢ A i i' sᵢ'`. Twice the
difference is `-∑_{i, i' ∈ O} A i i' (sᵢ - sᵢ')²`. -/
theorem IsSymm.mul_sum_sq_le {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {A : Matrix ι ι R} (hA : A.IsSymm) (hoff : ∀ i j, i ≠ j → A i j ≤ 0) {O : Finset ι}
    {d : R} (hrow : ∀ i ∈ O, ∑ i' ∈ O, A i i' = d) (s : ι → R) :
    d * ∑ i ∈ O, s i ^ 2 ≤ ∑ i ∈ O, ∑ i' ∈ O, s i * A i i' * s i' := by
  have h1 : ∑ i ∈ O, ∑ i' ∈ O, A i i' * s i ^ 2 = d * ∑ i ∈ O, s i ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi ↦ by rw [← sum_mul, hrow i hi]
  have h2 : ∑ i ∈ O, ∑ i' ∈ O, A i i' * s i' ^ 2 = d * ∑ i ∈ O, s i ^ 2 := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i' hi' ↦ ?_
    rw [← sum_mul, ← hrow i' hi']
    exact congrArg (· * _) (sum_congr rfl fun i _ ↦ hA.apply i' i)
  have hexp : ∑ i ∈ O, ∑ i' ∈ O, A i i' * (s i - s i') ^ 2 =
      2 * (d * ∑ i ∈ O, s i ^ 2) - 2 * ∑ i ∈ O, ∑ i' ∈ O, s i * A i i' * s i' := by
    calc _ = ∑ i ∈ O, ∑ i' ∈ O,
          (A i i' * s i ^ 2 + A i i' * s i' ^ 2 - 2 * (s i * A i i' * s i')) :=
          sum_congr rfl fun i _ ↦ sum_congr rfl fun i' _ ↦ by ring
      _ = _ := by simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, h1, h2]; ring
  have hnonpos : ∑ i ∈ O, ∑ i' ∈ O, A i i' * (s i - s i') ^ 2 ≤ 0 :=
    sum_nonpos fun i _ ↦ sum_nonpos fun i' _ ↦ by
      rcases eq_or_ne i i' with rfl | h
      · simp
      · exact mul_nonpos_of_nonpos_of_nonneg (hoff i i' h) (sq_nonneg _)
  linarith

/-- **The form of a symmetric matrix at a product.** For a symmetric matrix `M` over a commutative
ring and vectors `a`, `ψ`, the sum `∑_{x,y} M_xy (a_x - a_y)² ψ_x ψ_y` is twice the difference
between `(a a ψ)ᵀ M ψ` and the form `(a ψ)ᵀ M (a ψ)` of `M` at the entrywise product `a ψ`. When
`M ψ = θ ψ`, the first term is `θ` times the squared norm of `a ψ`. This is the identity of
Duval and Reiner (1999), Lemma 3.3.4 of Naderi and Pankrashkin (2025); see the references in the
module docstring. -/
theorem IsSymm.sum_sum_mul_sub_sq_mul_mul {n R : Type*} [Fintype n] [CommRing R]
    {M : Matrix n n R} (hM : M.IsSymm) (a ψ : n → R) :
    ∑ x, ∑ y, M x y * (a x - a y) ^ 2 * (ψ x * ψ y) =
      2 * ((a * a * ψ) ⬝ᵥ M *ᵥ ψ - (a * ψ) ⬝ᵥ M *ᵥ (a * ψ)) := by
  -- The terms `a y ^ 2` contribute as much as the terms `a x ^ 2`, by the symmetry of `M`.
  have h : ∑ x, ∑ y, M x y * a y ^ 2 * (ψ x * ψ y) =
      ∑ x, ∑ y, M x y * a x ^ 2 * (ψ x * ψ y) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [hM.apply]; ring
  have h₁ : (a * a * ψ) ⬝ᵥ M *ᵥ ψ = ∑ x, ∑ y, M x y * a x ^ 2 * (ψ x * ψ y) := by
    simp only [dotProduct, mulVec, Pi.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have h₂ : (a * ψ) ⬝ᵥ M *ᵥ (a * ψ) = ∑ x, ∑ y, M x y * (a x * ψ x) * (a y * ψ y) := by
    simp only [dotProduct, mulVec, Pi.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hexp : ∑ x, ∑ y, M x y * (a x - a y) ^ 2 * (ψ x * ψ y) =
      ∑ x, ∑ y, M x y * a x ^ 2 * (ψ x * ψ y) + ∑ x, ∑ y, M x y * a y ^ 2 * (ψ x * ψ y) -
        2 * ∑ x, ∑ y, M x y * (a x * ψ x) * (a y * ψ y) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hexp, h, h₁, h₂]
  ring

/-- **The form of a symmetric matrix at a product with an eigenvector.** If `M ψ = θ ψ` for a
symmetric matrix `M` over a commutative ring, then `∑_{x,y} M_xy (a_x - a_y)² ψ_x ψ_y` is twice the
difference between `θ` times the squared norm of the entrywise product `a ψ` and the form of `M` at
`a ψ`. -/
theorem IsSymm.sum_sum_mul_sub_sq_mul_mul_of_mulVec_eq_smul {n R : Type*} [Fintype n] [CommRing R]
    {M : Matrix n n R} (hM : M.IsSymm) {ψ : n → R} {θ : R} (hψ : M *ᵥ ψ = θ • ψ) (a : n → R) :
    ∑ x, ∑ y, M x y * (a x - a y) ^ 2 * (ψ x * ψ y) =
      2 * (θ * ((a * ψ) ⬝ᵥ (a * ψ)) - (a * ψ) ⬝ᵥ M *ᵥ (a * ψ)) := by
  rw [hM.sum_sum_mul_sub_sq_mul_mul a ψ, hψ, dotProduct_smul, smul_eq_mul]
  congr 3
  exact Finset.sum_congr rfl fun v _ ↦ by simp only [Pi.mul_apply]; ring

/-- A symmetric matrix all of whose entries are divisible by `c` is `c • F` for a symmetric
matrix `F`. -/
theorem IsSymm.exists_eq_smul {n R : Type*} [Semigroup R] {E : Matrix n n R} (hE : E.IsSymm)
    (c : R) (h : ∀ i i', c ∣ E i i') : ∃ F : Matrix n n R, F.IsSymm ∧ E = c • F := by
  -- Divide the entries by `c` through one function `R → R`, so that the quotient stays symmetric.
  have : Nonempty R := ⟨c⟩
  choose! s hs using fun x (hx : c ∣ x) ↦ dvd_def.mp hx
  exact ⟨E.map s, hE.map s, Matrix.ext fun i i' ↦ by simpa using hs _ (h i i')⟩

/-- A symmetric matrix all of whose entries are divisible by `c`, and whose diagonal entries are
divisible by `2 * c`, is `c • (D + Dᵀ)` for some matrix `D`. -/
theorem IsSymm.exists_eq_smul_add_transpose {n R : Type*} [CommRing R] {E : Matrix n n R}
    (hE : E.IsSymm) (c : R) (h₁ : ∀ i i', c ∣ E i i') (h₂ : ∀ i, 2 * c ∣ E i i) :
    ∃ D : Matrix n n R, E = c • (D + Dᵀ) := by
  let : LinearOrder n := IsWellOrder.linearOrder WellOrderingRel
  choose e he using h₁
  choose f hf using h₂
  refine ⟨Matrix.of fun i i' ↦ if i < i' then e i i' else if i = i' then f i else 0, ?_⟩
  ext i i'
  simp only [Matrix.smul_apply, Matrix.add_apply, transpose_apply, of_apply, smul_eq_mul]
  rcases lt_trichotomy i i' with h | rfl | h
  · simp [h, h.ne', not_lt_of_gt h, he]
  · simp [hf, mul_comm 2 c, mul_assoc, two_mul]
  · have hsymm := congrFun (congrFun hE.eq i) i'
    rw [transpose_apply] at hsymm
    simp [not_lt_of_gt h, h.ne', h, ← hsymm, he]

/-- The inverse of a symmetric matrix with even diagonal has even diagonal. When `det U` is not a
unit, `U⁻¹ = 0` by Mathlib's convention and the claim is trivial. -/
theorem IsSymm.two_dvd_inv_apply_self {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {U : Matrix n n R} (hU : U.IsSymm) (hd : ∀ i, 2 ∣ U i i) (i : n) :
    2 ∣ U⁻¹ i i := by
  by_cases hdet : IsUnit U.det
  swap
  · rw [nonsing_inv_apply_not_isUnit U hdet]
    exact dvd_zero 2
  obtain ⟨K, hK⟩ := hU.exists_eq_smul_add_transpose 1 (fun _ _ ↦ one_dvd _) (by simpa using hd)
  rw [one_smul] at hK
  have hinv : (U⁻¹)ᵀ = U⁻¹ := by rw [transpose_nonsing_inv, hU.eq]
  -- `U⁻¹ = U⁻¹ * U * U⁻¹ = W + Wᵀ` with `W = U⁻¹ * K * U⁻¹`.
  have : U⁻¹ = U⁻¹ * K * U⁻¹ + (U⁻¹ * K * U⁻¹)ᵀ := by
    rw [transpose_mul, transpose_mul, hinv, Matrix.mul_assoc, ← Matrix.mul_add,
      ← Matrix.add_mul, ← hK, mul_nonsing_inv _ hdet, Matrix.mul_one]
  rw [this, Matrix.add_apply, transpose_apply, ← two_mul]
  exact dvd_mul_right _ _

/-- The trace of the product of two symmetric matrices, the second with even diagonal, is even:
the off-diagonal terms `H i i' * E i' i` and `H i' i * E i i'` agree. -/
theorem IsSymm.two_dvd_trace_mul {n R : Type*} [Fintype n] [CommRing R] {H E : Matrix n n R}
    (hH : H.IsSymm) (hE : E.IsSymm) (hd : ∀ i, 2 ∣ E i i) : 2 ∣ (H * E).trace := by
  obtain ⟨D, hD⟩ := hE.exists_eq_smul_add_transpose 1 (fun _ _ ↦ one_dvd _) (by simpa using hd)
  rw [one_smul] at hD
  have hDt : (H * Dᵀ).trace = (H * D).trace := by
    rw [← trace_transpose, transpose_mul, transpose_transpose, hH.eq, trace_mul_comm]
  exact ⟨(H * D).trace, by rw [hD, Matrix.mul_add, trace_add, hDt, two_mul]⟩

/-- **Determinants of symmetric perturbations.** Let `G` be symmetric with `G * H = a • 1`, and let
`E` be symmetric, with `H` or `E` of even diagonal. If `2 ∣ r`, then
`det (G - (a * r) • E) = (1 + 2 r t) det G` for some `t`. For instance, if the entries of the
symmetric matrix `G` lie in `ℤ_[2]` and `G` is perturbed by `2 a` times a symmetric matrix, where
`a • G⁻¹` is integral with even diagonal, then the determinant changes by a factor `1 + 4 t`: its
unit part is unchanged modulo `4`. -/
theorem IsSymm.exists_det_sub_smul_eq_mul_det {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {G H E : Matrix n n R} {a r : R} (hG : G.IsSymm) (hE : E.IsSymm)
    (hGH : G * H = a • 1) (hd : (∀ i, 2 ∣ H i i) ∨ ∀ i, 2 ∣ E i i) (hr : 2 ∣ r) :
    ∃ t, (G - (a * r) • E).det = (1 + 2 * r * t) * G.det := by
  obtain ⟨k, rfl⟩ := hr
  -- `det G • H = a • adjugate G` is symmetric, which replaces the symmetry of `H`.
  have hK : (G.det • H).IsSymm := by
    have : G.det • H = a • G.adjugate :=
      calc G.det • H = (G.det • (1 : Matrix n n R)) * H := by simp
        _ = G.adjugate * (G * H) := by rw [← adjugate_mul, Matrix.mul_assoc]
        _ = a • G.adjugate := by simp [hGH]
    exact this ▸ hG.adjugate.smul a
  have htr : G.det * (E * H).trace = (E * (G.det • H)).trace := by simp
  -- The trace of `E * H` is even, after multiplying by `det G`.
  obtain ⟨s, hs⟩ : ∃ s, G.det * (E * H).trace = G.det * (2 * s) := by
    rcases hd with hd | hd
    · obtain ⟨D, hD⟩ := hK.exists_eq_smul_add_transpose G.det (fun i i' ↦ by simp)
        fun i ↦ by rw [mul_comm]; simpa using mul_dvd_mul_left G.det (hd i)
      have hEDt : (E * Dᵀ).trace = (E * D).trace := by rw [← trace_transpose_mul E D, hE.eq]
      refine ⟨(E * D).trace, ?_⟩
      rw [htr, hD]
      simp [hEDt, two_mul, mul_add]
    · obtain ⟨D, hD⟩ := hE.exists_eq_smul_add_transpose 1 (fun _ _ ↦ one_dvd _) (by simpa using hd)
      rw [one_smul] at hD
      have hDK : (Dᵀ * (G.det • H)).trace = (D * (G.det • H)).trace := by
        rw [← trace_transpose_mul D (G.det • H), hK.eq]
      refine ⟨(D * H).trace, ?_⟩
      rw [htr, hD, Matrix.add_mul, trace_add, hDK]
      simp [two_mul, mul_add]
  -- `G - (a * r) • E = G * (1 - r • (H * E))`, and to first order `det (1 + r • X) = 1 + r tr X`.
  have hfac : G - (a * (2 * k)) • E = G * (1 + (2 * k) • -(H * E)) := by
    simp [Matrix.mul_add, ← Matrix.mul_assoc, hGH, smul_smul, mul_comm (2 * k) a, sub_eq_add_neg]
  obtain ⟨c, hc⟩ : ∃ c, det (1 + (2 * k) • -(H * E)) =
      1 + -(E * H).trace * (2 * k) + c * (2 * k) ^ 2 :=
    ⟨_, by rw [det_one_add_smul, trace_neg, trace_mul_comm]⟩
  refine ⟨-s + k * c, ?_⟩
  rw [hfac, det_mul, hc]
  linear_combination (-(2 * k)) * hs

/-- **The number of symmetric matrices**: a symmetric `n × n` matrix over `R` is a function on the
unordered pairs of indices, so there are `Nat.card R ^ (n + 1).choose 2` of them. -/
theorem natCard_isSymm (n R : Type*) [Fintype n] :
    Nat.card {M : Matrix n n R // M.IsSymm} = Nat.card R ^ (Fintype.card n + 1).choose 2 := by
  classical
  rw [← Sym2.card, ← Nat.card_eq_fintype_card, ← Nat.card_fun]
  refine Nat.card_congr <| (Equiv.subtypeEquiv (of.symm : Matrix n n R ≃ (n → n → R))
    fun M => ?_).trans (Sym2.lift (α := n) (β := R))
  rw [IsSymm.ext_iff]
  exact ⟨fun h a b => h b a, fun h a b => h b a⟩

section SumUnit

variable (α ι : Type*)

/-- A symmetric matrix on `ι ⊕ Unit` is a symmetric matrix on `ι` bordered by a column, its
transpose and a corner. -/
def isSymmSumUnitEquiv :
    {M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) α // M.IsSymm} ≃
      {S : Matrix ι ι α // S.IsSymm} × (ι → α) × α where
  toFun M := (⟨M.val.toBlocks₁₁,
    (isSymm_fromBlocks_iff.mp (M.val.fromBlocks_toBlocks ▸ M.property)).left⟩,
    fun i => M.val (.inl i) (.inr ()), M.val (.inr ()) (.inr ()))
  invFun p := ⟨fromBlocks p.1.val (replicateCol Unit p.2.1) (replicateRow Unit p.2.1)
    (of fun _ _ => p.2.2), p.1.property.fromBlocks (by simp) (by ext; simp)⟩
  left_inv M := by
    ext (i | i) (j | _)
    · simp [toBlocks₁₁]
    · simp
    · simpa using (M.property.apply _ _).symm
    · simp
  right_inv p := by ext <;> simp [toBlocks₁₁]

variable {α ι}

/-- The symmetric block of a symmetric matrix on `ι ⊕ Unit` is its `ι × ι` block. -/
@[simp]
theorem coe_isSymmSumUnitEquiv_apply_fst (M : {M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) α // M.IsSymm}) :
    ((isSymmSumUnitEquiv α ι M).1 : Matrix ι ι α) = M.val.toBlocks₁₁ :=
  (rfl)

/-- The border column of a symmetric matrix on `ι ⊕ Unit` is its last column. -/
@[simp]
theorem isSymmSumUnitEquiv_apply_snd_fst (M : {M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) α // M.IsSymm}) :
    (isSymmSumUnitEquiv α ι M).2.1 = fun i => M.val (.inl i) (.inr ()) :=
  (rfl)

/-- The corner of a symmetric matrix on `ι ⊕ Unit` is its last diagonal entry. -/
@[simp]
theorem isSymmSumUnitEquiv_apply_snd_snd (M : {M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) α // M.IsSymm}) :
    (isSymmSumUnitEquiv α ι M).2.2 = M.val (.inr ()) (.inr ()) :=
  (rfl)

/-- The symmetric matrix with block `S`, border column `v` and corner `a` is
`[[S, v], [vᵀ, a]]`. -/
@[simp]
theorem coe_isSymmSumUnitEquiv_symm_apply (p : {S : Matrix ι ι α // S.IsSymm} × (ι → α) × α) :
    ((isSymmSumUnitEquiv α ι).symm p : Matrix (ι ⊕ Unit) (ι ⊕ Unit) α) =
      fromBlocks p.1.val (replicateCol Unit p.2.1) (replicateRow Unit p.2.1)
        (of fun _ _ => p.2.2) :=
  (rfl)

end SumUnit

section DiagUpper

variable (α n : Type*) [LinearOrder n]

section Index

variable {n}

/-- The parameter of `isSymmDiagUpperEquiv` that the entry at `(i, j)` of a symmetric matrix
equals: the diagonal parameter `.inl i` if `i = j`, and otherwise the parameter
`.inr (min i j, max i j)` strictly above the diagonal. -/
def isSymmDiagUpperIndex (i j : n) : n ⊕ {p : n × n // p.1 < p.2} :=
  if h : i = j then .inl i else .inr ⟨(min i j, max i j), min_lt_max.mpr h⟩

/-- The entries at `(i, j)` and `(j, i)` of a symmetric matrix are the same parameter. -/
theorem isSymmDiagUpperIndex_comm (i j : n) :
    isSymmDiagUpperIndex i j = isSymmDiagUpperIndex j i := by
  unfold isSymmDiagUpperIndex
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h, min_comm, max_comm]

/-- The entry at `(i, i)` of a symmetric matrix is the diagonal parameter at `i`. -/
@[simp]
theorem isSymmDiagUpperIndex_self (i : n) : isSymmDiagUpperIndex i i = .inl i := by
  simp [isSymmDiagUpperIndex]

/-- The entry at `(i, j)`, `i < j`, of a symmetric matrix is the parameter at the pair `(i, j)`. -/
theorem isSymmDiagUpperIndex_of_lt {i j : n} (h : i < j) :
    isSymmDiagUpperIndex i j = .inr ⟨(i, j), h⟩ := by
  simp [isSymmDiagUpperIndex, h.ne, min_eq_left h.le, max_eq_right h.le]

/-- The entry at `(i, j)` of a symmetric matrix is the diagonal parameter at `a` exactly when
`i = j = a`. -/
theorem isSymmDiagUpperIndex_eq_inl_iff {i j a : n} :
    isSymmDiagUpperIndex i j = .inl a ↔ i = j ∧ j = a := by
  grind [isSymmDiagUpperIndex]

/-- The entry at `(i, j)` of a symmetric matrix is the parameter at a pair `p` strictly above the
diagonal exactly when `(i, j)` is `p` or its swap. -/
theorem isSymmDiagUpperIndex_eq_inr_iff {i j : n} {p : {p : n × n // p.1 < p.2}} :
    isSymmDiagUpperIndex i j = .inr p ↔
      (i = p.val.1 ∧ j = p.val.2) ∨ (i = p.val.2 ∧ j = p.val.1) := by
  grind [isSymmDiagUpperIndex]

end Index

/-- A symmetric matrix is determined by its diagonal entries and its entries strictly above the
diagonal, and these can be chosen freely. -/
def isSymmDiagUpperEquiv :
    {A : Matrix n n α // A.IsSymm} ≃ (n ⊕ {p : n × n // p.1 < p.2} → α) where
  toFun A := fun
    | .inl i => A.val i i
    | .inr p => A.val p.val.1 p.val.2
  invFun m := ⟨of fun i j => m (isSymmDiagUpperIndex i j),
    IsSymm.ext fun i j => congrArg m (isSymmDiagUpperIndex_comm j i)⟩
  left_inv A := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [isSymmDiagUpperIndex_of_lt h]
    · simp
    · simpa [isSymmDiagUpperIndex_comm i j, isSymmDiagUpperIndex_of_lt h] using A.property.apply i j
  right_inv m := by
    ext (i | ⟨⟨i, j⟩, h⟩)
    · simp
    · simp [isSymmDiagUpperIndex_of_lt h]

variable {α n}

/-- The diagonal parameter of a symmetric matrix at `i` is its entry at `(i, i)`. -/
@[simp]
theorem isSymmDiagUpperEquiv_apply_inl (A : {A : Matrix n n α // A.IsSymm}) (i : n) :
    isSymmDiagUpperEquiv α n A (.inl i) = A.val i i :=
  (rfl)

/-- The parameter of a symmetric matrix at a pair `i < j` is its entry at `(i, j)`. -/
@[simp]
theorem isSymmDiagUpperEquiv_apply_inr (A : {A : Matrix n n α // A.IsSymm})
    (p : {p : n × n // p.1 < p.2}) :
    isSymmDiagUpperEquiv α n A (.inr p) = A.val p.val.1 p.val.2 :=
  (rfl)

/-- The symmetric matrix with parameters `m` has the entry `m (isSymmDiagUpperIndex i j)` at
`(i, j)`. -/
@[simp]
theorem coe_isSymmDiagUpperEquiv_symm_apply (m : n ⊕ {p : n × n // p.1 < p.2} → α) (i j : n) :
    ((isSymmDiagUpperEquiv α n).symm m).val i j = m (isSymmDiagUpperIndex i j) :=
  (rfl)

/-- Above the diagonal, the symmetric matrix with parameters `m` has the entry `m (.inr (i, j))`
at `(i, j)`. -/
theorem coe_isSymmDiagUpperEquiv_symm_apply_of_lt (m : n ⊕ {p : n × n // p.1 < p.2} → α)
    {i j : n} (h : i < j) :
    ((isSymmDiagUpperEquiv α n).symm m).val i j = m (.inr ⟨(i, j), h⟩) := by
  rw [coe_isSymmDiagUpperEquiv_symm_apply, isSymmDiagUpperIndex_of_lt h]

/-- Below the diagonal, the symmetric matrix with parameters `m` has the entry `m (.inr (j, i))`
at `(i, j)`. -/
theorem coe_isSymmDiagUpperEquiv_symm_apply_of_gt (m : n ⊕ {p : n × n // p.1 < p.2} → α)
    {i j : n} (h : j < i) :
    ((isSymmDiagUpperEquiv α n).symm m).val i j = m (.inr ⟨(j, i), h⟩) := by
  rw [coe_isSymmDiagUpperEquiv_symm_apply, isSymmDiagUpperIndex_comm, isSymmDiagUpperIndex_of_lt h]

end DiagUpper

section SubTranspose

variable {n R : Type*} [AddCommGroup R] [LinearOrder n] {Q : Matrix n n R}

/-- For an alternating matrix `Q`, with `Qᵀ = -Q` and zero diagonal, the solutions `S` of
`S - Sᵀ = Q` are parametrized by their entries on and above the diagonal, that is by a function on
the unordered pairs `Sym2 n`: the solution attached to `g` is the symmetric matrix of `g` plus the
strictly lower triangular part of `Q`. No division by two is involved, so this holds with entries
in every additive commutative group, including rings of characteristic two. -/
def subTransposeEqEquiv (hQ : Qᵀ = -Q) (hQd : ∀ i, Q i i = 0) :
    {S : Matrix n n R // S - Sᵀ = Q} ≃ (Sym2 n → R) where
  toFun S := Sym2.lift ⟨fun i j => S.val (min i j) (max i j), fun i j => by
    simp only [min_comm i j, max_comm i j]⟩
  invFun g := ⟨of fun i j => g s(i, j) + if j < i then Q i j else 0, by
    ext i j
    have hji : Q j i = -Q i j := by simpa using congrFun (congrFun hQ i) j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt, hji, Sym2.eq_swap, Function.swap]
    · simp [hQd]
    · simp [h, h.not_gt, Sym2.eq_swap, Function.swap]⟩
  left_inv S := by
    ext i j
    have hS : S.val i j - S.val j i = Q i j := by simpa using congrFun (congrFun S.property i) j
    rcases le_or_gt i j with h | h
    · simp [h, h.not_gt]
    · simp [h, h.le, ← hS]
  right_inv g := by
    funext z
    induction z using Sym2.ind with
    | mk i j =>
      rcases le_total i j with h | h
      · simp [h]
      · simp [h, Sym2.eq_swap]

/-- The parameter of a solution of `S - Sᵀ = Q` records its entries on and above the diagonal. -/
theorem subTransposeEqEquiv_apply_mk_of_le (hQ : Qᵀ = -Q) (hQd : ∀ i, Q i i = 0)
    (S : {S : Matrix n n R // S - Sᵀ = Q}) {i j : n} (h : i ≤ j) :
    subTransposeEqEquiv hQ hQd S s(i, j) = S.val i j := by
  simp [subTransposeEqEquiv, h]

/-- The solution of `S - Sᵀ = Q` with parameter `g` has entries `g s(i, j)` on and above the
diagonal, and `g s(i, j) + Q i j` below it. -/
@[simp]
theorem coe_subTransposeEqEquiv_symm_apply (hQ : Qᵀ = -Q) (hQd : ∀ i, Q i i = 0)
    (g : Sym2 n → R) (i j : n) :
    ((subTransposeEqEquiv hQ hQd).symm g).val i j = g s(i, j) + if j < i then Q i j else 0 :=
  (rfl)

end SubTranspose

/-- A star-invariant congruence `Jᵀ * G * J = H` with `H` symmetric preserves the star-bilinear
pairing: `(J *ᵥ v) ⬝ᵥ G *ᵥ star (J *ᵥ v) = star v ⬝ᵥ H *ᵥ v`. -/
theorem dotProduct_mulVec_star_mulVec {m n R : Type*} [Fintype m] [Fintype n]
    [CommSemiring R] [StarRing R]
    {G : Matrix m m R} {H : Matrix n n R} {J : Matrix m n R}
    (hJstar : J.map star = J) (hG : Jᵀ * G * J = H) (hH : H.IsSymm) (v : n → R) :
    (J *ᵥ v) ⬝ᵥ G *ᵥ star (J *ᵥ v) = star v ⬝ᵥ H *ᵥ v := by
  have hstar : star (J *ᵥ v) = J *ᵥ star v := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose, Matrix.transpose_map, hJstar,
      Matrix.vecMul_transpose]
  calc (J *ᵥ v) ⬝ᵥ G *ᵥ star (J *ᵥ v)
    _ = (J *ᵥ v) ⬝ᵥ G *ᵥ (J *ᵥ star v) := by rw [hstar]
    _ = v ⬝ᵥ (Jᵀ * G * J) *ᵥ star v := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
        Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
    _ = star v ⬝ᵥ H *ᵥ v := by
      rw [hG]
      exact hH.dotProduct_mulVec_comm ..

/-- For a congruence `Jᵀ * G' * J = G` with `G'` symmetric and a ring homomorphism `φ : R →+* S`
into a commutative star semiring with `star (φ x) = φ x`, every `v` admits `v'` with
`star v' ⬝ᵥ G'.map φ *ᵥ v' = star v ⬝ᵥ G.map φ *ᵥ v` and
`u ⬝ᵥ (G' * J).map φ *ᵥ v = star v' ⬝ᵥ G'.map φ *ᵥ u` for all `u`: pairing with `v` through `J` is
the Hermitian product with a vector of the same norm. Adapted from the Hermitian step of
`New.exists_isDualPairing_of_isHCParam` in `src/Lib/GLn/Dual.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). -/
theorem exists_star_dotProduct_map_mulVec_eq_and_dotProduct_map_mul_mulVec_eq
    {ι κ R S : Type*} [Fintype ι] [Fintype κ] [CommSemiring R] [CommSemiring S] [StarRing S]
    (φ : R →+* S) (hφ : ∀ x, star (φ x) = φ x) {G' : Matrix κ κ R} {G : Matrix ι ι R}
    (hG' : G'.IsSymm) {J : Matrix κ ι R} (hG : Jᵀ * G' * J = G) (v : ι → S) :
    ∃ v' : κ → S,
      star v' ⬝ᵥ G'.map φ *ᵥ v' = star v ⬝ᵥ G.map φ *ᵥ v ∧
      ∀ u : κ → S, u ⬝ᵥ (G' * J).map φ *ᵥ v = star v' ⬝ᵥ G'.map φ *ᵥ u := by
  have hJstar : (J.map φ).map star = J.map φ := by ext i j; simp [hφ]
  have hGS : (J.map φ)ᵀ * G'.map φ * J.map φ = G.map φ := by
    rw [← hG, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  have hGsymm : G.IsSymm := hG ▸ by simpa only [transpose_transpose] using hG'.mul_mul_transpose Jᵀ
  refine ⟨star (J.map φ *ᵥ v), ?_, fun u ↦ ?_⟩
  · rw [star_star]
    exact dotProduct_mulVec_star_mulVec hJstar hGS (hGsymm.map φ) v
  · rw [star_star, Matrix.map_mul, ← Matrix.mulVec_mulVec]
    exact (hG'.map φ).dotProduct_mulVec_comm ..

/-- A symmetric matrix gives the same weighted sum after transposing the entries it weights. -/
theorem IsSymm.sum_mul_swap {ι R : Type*} [AddCommMonoid R] [Mul R]
    {A : Matrix ι ι R} (hA : A.IsSymm) (s : Finset ι) (F : ι → ι → R) :
    (∑ k ∈ s, ∑ l ∈ s, A k l * F l k) = ∑ k ∈ s, ∑ l ∈ s, A k l * F k l := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hA.apply]

end Matrix
