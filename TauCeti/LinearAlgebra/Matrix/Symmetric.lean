/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.Ring.BooleanRing

/-!
# Quadratic forms, idempotents, and the number of symmetric matrices

For a symmetric matrix `A` over a commutative ring, every congruent matrix `P A Pᵀ` is symmetric,
and the quadratic form `x ↦ xᵀ A x` satisfies the polarization identities
`(x ± y)ᵀ A (x ± y) = xᵀ A x + yᵀ A y ± 2 xᵀ A y`. If moreover `A` is invertible, translating `x`
by `A y` changes the quadratic form of `A⁻¹` by
`(x + A y)ᵀ A⁻¹ (x + A y) = xᵀ A⁻¹ x + 2 xᵀ y + yᵀ A y`.

For a symmetric integer matrix `A` and an integer vector `m`, the quadratic form
`mᵀ A m = ∑ᵢⱼ mᵢ mⱼ aᵢⱼ` agrees modulo two with `∑ᵢ mᵢ aᵢᵢ`: its off-diagonal part is even
because the summand is symmetric under swapping the indices, and `mᵢ² ≡ mᵢ` modulo two. In
particular `∑ᵢ mᵢ aᵢᵢ` is even whenever `mᵀ A m = 0`, for instance whenever `A m = 0`.

A symmetric idempotent matrix fixes each of its rows, since each row is also a column.

If a symmetric matrix over an ordered ring has nonpositive off-diagonal entries and constant row
sums `d` on a block `O`, the Laplacian identity
`∑_{i, i' ∈ O} A i i' (sᵢ - sᵢ')² = 2 (d ∑ sᵢ² - ∑_{i, i' ∈ O} sᵢ A i i' sᵢ')` bounds the quadratic
form on `O` below by `d ∑ sᵢ²`.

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
function on the unordered pairs `Sym2 n`, so there are `#R ^ (n (n + 1) / 2)` of them. More
generally, for an alternating matrix `Q` the solutions `S` of `S - Sᵀ = Q` are determined in the
same way by their entries on and above the diagonal, in every characteristic.

A symmetric matrix on `ι ⊕ Unit` is the same as a symmetric matrix on `ι` together with a border
column and a corner, the transpose of the column filling the last row.

## Main results

* `Matrix.isSymm_vecMulVec_self`: the outer product `v vᵀ` of a vector with itself is symmetric.
* `Matrix.IsSymm.mul_mul_transpose`: a congruence `P A Pᵀ` of a symmetric matrix is symmetric.
* `Matrix.IsSymm.add_dotProduct_mulVec_add` and `Matrix.IsSymm.sub_dotProduct_mulVec_sub`: the
  polarization identities for a symmetric matrix.
* `Matrix.IsSymm.add_mulVec_dotProduct_inv_mulVec_add_mulVec`: for an invertible symmetric `A`,
  `(x + A y)ᵀ A⁻¹ (x + A y) = xᵀ A⁻¹ x + 2 xᵀ y + yᵀ A y`.
* `Matrix.IsSymm.dotProduct_eq_zero_of_mem_eigenspace`: distinct eigenspaces of a symmetric matrix
  are orthogonal.
* `Matrix.IsSymm.even_sum_mul_diag_iff_even_dotProduct_mulVec`: if `A` is a symmetric integer
  matrix then `∑ᵢ mᵢ aᵢᵢ` is even if and only if `mᵀ A m` is.
* `Matrix.IsSymm.even_sum_mul_diag_of_dotProduct_mulVec_eq_zero`: if `A` is a symmetric integer
  matrix and `mᵀ A m = 0`, then `∑ᵢ mᵢ aᵢᵢ` is even.
* `Matrix.IsSymm.mulVec_row_of_isIdempotentElem`: a symmetric idempotent matrix fixes its rows.
* `Matrix.IsSymm.mul_sum_sq_le`: with nonpositive off-diagonal entries and constant row sums `d`
  on a block `O`, `d ∑_{i ∈ O} sᵢ² ≤ ∑_{i, i' ∈ O} sᵢ A i i' sᵢ'`.
* `Matrix.IsSymm.exists_eq_smul`: a symmetric matrix with entries divisible by `c` is `c • F` for a
  symmetric `F`.
* `Matrix.IsSymm.exists_eq_smul_add_transpose`: a symmetric matrix with entries divisible by `c`
  and diagonal entries divisible by `2 * c` is `c • (D + Dᵀ)`.
* `Matrix.IsSymm.two_dvd_inv_apply_self`: the inverse of an invertible symmetric matrix with even
  diagonal has even diagonal.
* `Matrix.IsSymm.two_dvd_trace_mul`: the trace of the product of two symmetric matrices, the second
  with even diagonal, is even.
* `Matrix.IsSymm.exists_det_sub_smul_eq_mul_det`: perturbing a symmetric matrix with an inverse up
  to the scalar `a` by `(a * r) • E` multiplies its determinant by an element of `1 + 2 r R`.
* `Matrix.natCard_isSymm`: the number of symmetric `n × n` matrices over `R` is
  `Nat.card R ^ (n + 1).choose 2`.
* `Matrix.isSymmSumUnitEquiv`: a symmetric matrix on `ι ⊕ Unit` is a symmetric matrix on `ι`
  bordered by a column, its transpose and a corner.
* `Matrix.subTransposeEqEquiv`: for an alternating `Q`, the solutions of `S - Sᵀ = Q` are
  parametrized by the functions on `Sym2 n`.
* `Matrix.IsSymm.exists_vecMul_eq_diag`: a symmetric matrix over a Boolean ring admits a vector
  `c` with `c ᵥ* G = G.diag`.
-/

public section

namespace Matrix

open Finset

/-- The outer product `v vᵀ` of a vector `v` with itself is symmetric. -/
theorem isSymm_vecMulVec_self {n α : Type*} [CommMagma α] (v : n → α) :
    (vecMulVec v v).IsSymm :=
  transpose_vecMulVec v v

/-- A congruence `P A Pᵀ` of a symmetric matrix `A` is symmetric. -/
theorem IsSymm.mul_mul_transpose {m n R : Type*} [Fintype n] [NonUnitalCommSemiring R]
    {A : Matrix n n R} (hA : A.IsSymm) (P : Matrix m n R) : (P * A * Pᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

/-- Expanding the quadratic form of a symmetric matrix at a sum. -/
theorem IsSymm.add_dotProduct_mulVec_add {ι R : Type*} [Fintype ι] [CommSemiring R]
    {A : Matrix ι ι R} (hA : A.IsSymm) (x y : ι → R) :
    (x + y) ⬝ᵥ A *ᵥ (x + y) = x ⬝ᵥ A *ᵥ x + y ⬝ᵥ A *ᵥ y + 2 * (x ⬝ᵥ A *ᵥ y) := by
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    hA.dotProduct_mulVec_comm (x := y) (y := x)]
  ring

/-- Expanding the quadratic form of a symmetric matrix at a difference. -/
theorem IsSymm.sub_dotProduct_mulVec_sub {ι R : Type*} [Fintype ι] [CommRing R]
    {A : Matrix ι ι R} (hA : A.IsSymm) (x y : ι → R) :
    (x - y) ⬝ᵥ A *ᵥ (x - y) = x ⬝ᵥ A *ᵥ x + y ⬝ᵥ A *ᵥ y - 2 * (x ⬝ᵥ A *ᵥ y) := by
  rw [sub_eq_add_neg, hA.add_dotProduct_mulVec_add, mulVec_neg, neg_dotProduct, dotProduct_neg,
    dotProduct_neg, neg_neg]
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
  rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hu hv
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

/-- The inverse of an invertible symmetric matrix with even diagonal has even diagonal. -/
theorem IsSymm.two_dvd_inv_apply_self {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {U : Matrix n n R} (hU : U.IsSymm) (hdet : IsUnit U.det) (hd : ∀ i, 2 ∣ U i i) (i : n) :
    2 ∣ U⁻¹ i i := by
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
    | h i j =>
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

/-- Every symmetric finite matrix `A` over `ℤ/2ℤ` admits a row-combination vector `c` satisfying
`c ᵥ* A = A.diag`. -/
private theorem IsSymm.exists_vecMul_eq_diag_zmod_two {ι : Type*} [Fintype ι]
    {A : Matrix ι ι (ZMod 2)} (hA : A.IsSymm) :
    ∃ c : ι → ZMod 2, c ᵥ* A = A.diag := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hB : A.toBilin'.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hA
  have hB_flip : LinearMap.flip A.toBilin' = A.toBilin' :=
    LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ hB.eq y x
  have hc_sq : ∀ c : ZMod 2, c * c = c := fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  let φ : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x ↦ A.toBilin' x x
      map_add' := fun x y ↦ by
        have htwo : A.toBilin' x y + A.toBilin' x y = 0 := by
          rw [← two_mul, ← Nat.cast_ofNat (R := ZMod 2), ZMod.natCast_self, zero_mul]
        simp only [map_add, LinearMap.add_apply, hB.eq y x]
        rw [add_assoc (A.toBilin' x x), ← add_assoc (A.toBilin' x y) (A.toBilin' x y), htwo,
          zero_add]
      map_smul' := fun c x ↦ by
        simp [smul_eq_mul, ← mul_assoc, hc_sq c] }
  have hmem : φ ∈ LinearMap.range A.toBilin' := by
    rw [← hB_flip, ← LinearMap.dualAnnihilator_ker_eq_range_flip (B := A.toBilin'),
      Submodule.mem_dualAnnihilator]
    intro u hu
    simp [φ, LinearMap.mem_ker.mp hu]
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, funext fun j ↦ ?_⟩
  have hj := LinearMap.congr_fun hc (Pi.single j 1)
  simpa [φ, vecMul, dotProduct, Matrix.toBilin'_apply', Matrix.mulVec, Pi.single_apply] using hj

/-- For a symmetric finite matrix `G` over a Boolean ring `S`, there exists a vector `c : ι → S`
such that `c ᵥ* G = G.diag`. -/
theorem IsSymm.exists_vecMul_eq_diag {S ι : Type*} [BooleanRing S] [Fintype ι]
    {G : Matrix ι ι S} (hG : G.IsSymm) :
    ∃ c : ι → S, c ᵥ* G = G.diag := by
  classical
  have h2S : ((2 : ℕ) : S) = 0 := by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two, BooleanRing.add_self 1]
  let toS : ZMod 2 →+* S := ZMod.castHom (ringChar.dvd h2S) S
  let X : Finset S := Finset.univ.image fun p : ι × ι ↦ G p.1 p.2
  have hG_mem (i j) : G i j ∈ X := Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  let e : Finset S → S := fun T ↦ (∏ x ∈ T, x) * ∏ x ∈ X \ T, (1 - x)
  obtain ⟨hsum_e, he_mul⟩ := X.booleanRing_partition_unity
  have hsol (T : Finset S) : ∃ c : ι → ZMod 2,
      ∀ j, ∑ i, c i * (if G i j ∈ T then 1 else 0) = if G j j ∈ T then 1 else 0 := by
    let A : Matrix ι ι (ZMod 2) := Matrix.of fun i j ↦ if G i j ∈ T then 1 else 0
    obtain ⟨c, hc⟩ := IsSymm.exists_vecMul_eq_diag_zmod_two (A := A) (by
      ext i j; simp [A, hG.apply i j])
    exact ⟨c, fun j ↦ by simpa [A, vecMul, dotProduct] using congrFun hc j⟩
  choose c hc using hsol
  refine ⟨fun i ↦ ∑ T ∈ X.powerset, toS (c T i) * e T, funext fun j ↦ ?_⟩
  simp only [vecMul, dotProduct, diag_apply]
  calc
    ∑ i, (∑ T ∈ X.powerset, toS (c T i) * e T) * G i j
        = ∑ T ∈ X.powerset, ∑ i, toS (c T i) * (e T * G i j) := by
          simp_rw [Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    _ = ∑ T ∈ X.powerset, (∑ i, toS (c T i) * toS (if G i j ∈ T then 1 else 0)) * e T := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [he_mul T (hG_mem i j)]; simp only [apply_ite toS, map_one, map_zero]; ring
    _ = ∑ T ∈ X.powerset, toS (if G j j ∈ T then 1 else 0) * e T := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [← hc T j, map_sum]; simp_rw [map_mul]
    _ = ∑ T ∈ X.powerset, e T * G j j := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [he_mul T (hG_mem j j)]; simp only [apply_ite toS, map_one, map_zero]; rfl
    _ = G j j := by rw [← Finset.sum_mul, hsum_e, one_mul]

end Matrix
