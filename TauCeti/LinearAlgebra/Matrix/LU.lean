/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import TauCeti.LinearAlgebra.Matrix.LDU
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Triangular.Factor

/-!
# The LU factorization

An *LU factorization* of a square matrix `A` is an equation `A = L * U` with `L` unit lower
triangular and `U` upper triangular. This is the factorization computed by Gaussian elimination
without pivoting. For a matrix indexed by `Fin n`, its *leading principal block* of order `k ≤ n`
is the submatrix on the first `k` rows and columns, and its determinant is the leading principal
minor of order `k`.

The leading block of order `k` of `L * U` is the product of the leading blocks of `L` and `U`, so
the leading minors of `A` are the partial products `u₀₀ ⋯ u_(k−1)(k−1)` of the diagonal of `U`.
Over a field, `A` has exactly one LU factorization if and only if its proper leading minors, of
orders `0, …, n − 1`, are nonzero; `A` itself may be singular. When they are units, row reduction
by a unit lower triangular matrix makes `A` upper triangular, which gives the factorization over
any commutative ring. When they are nonzero, the diagonal entries `u₀₀, …, u_(n−2)(n−2)` are
nonzero, and these are exactly the pivots needed to compare two factorizations column by column.
When a proper leading minor vanishes, some `u_tt` with `t + 1 < n` vanishes, row `t` of `U` then
starts strictly to the right of the diagonal, and moving a multiple of column `t + 1` of `L` into
column `t` (an elementary transvection, undone on `U`) gives a second factorization.

## Main definitions

* `Matrix.leadingBlock A k hk`: the leading principal block of order `k ≤ n` of `A`.
* `Matrix.trailingBlock A k`: the trailing principal block of order `n - k` of `A`.
* `Matrix.IsLU A L U`: `L` is unit lower triangular, `U` is upper triangular and `L * U = A`.

## Main results

* `Matrix.IsLU.map`: a ring homomorphism maps LU factorizations to LU factorizations.
* `Matrix.IsLU.leadingBlock`: the leading blocks of the factors of an LU factorization form an LU
  factorization of the leading block.
* `Matrix.IsLU.det_leadingBlock`: the leading minor of order `k` is the product of the first `k`
  diagonal entries of `U`.
* `Matrix.exists_isLU_of_isUnit_det_leadingBlock`: existence when the proper leading minors are
  units, over a commutative ring.
* `Matrix.IsLU.unique`: uniqueness when the proper leading minors are nonzero, over a
  commutative ring without zero divisors.
* `Matrix.IsLU.exists_ne_of_det_leadingBlock_eq_zero`: a second factorization when a proper
  leading minor vanishes, over an integral domain.
* `Matrix.existsUnique_isLU_iff`: over a field, a square matrix has exactly one LU factorization
  if and only if its proper leading principal minors are nonzero.
* `Matrix.IsLU.right_eq_diagonal_mul_transpose`: for symmetric `A = L * U` with `D` the diagonal
  of `U`, `U = D * Lᵀ`, so `A = L * D * Lᵀ`.
* `Matrix.IsLU.conjTranspose`: for nonsingular `A = L * U` with `D` the diagonal of `U`,
  `Aᴴ = (D⁻¹ * U)ᴴ * (Dᴴ * Lᴴ)` is an LU factorization of `Aᴴ`.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 1996, Theorem 9.1 and
  (9.1), pp. 171–172.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 3rd ed., Johns Hopkins University Press,
  1996, Theorem 3.2.1, p. 97, and §4.1 for the symmetric case `A = L * D * Lᵀ`.
-/

public section

open OrderDual

namespace Matrix

variable {R : Type*}

/-! ### Leading principal blocks -/

section LeadingBlock

variable {α : Type*} {n : ℕ}

/-- The leading principal block of order `k ≤ n` of a square matrix indexed by `Fin n`: the
submatrix on its first `k` rows and columns. Its determinant is the leading principal minor of
order `k`. -/
def leadingBlock (A : Matrix (Fin n) (Fin n) α) (k : ℕ) (hk : k ≤ n) :
    Matrix (Fin k) (Fin k) α :=
  A.submatrix (Fin.castLE hk) (Fin.castLE hk)

/-- The leading principal block of order `k` is the submatrix on the rows and columns
`Fin.castLE hk`. -/
theorem leadingBlock_eq_submatrix (A : Matrix (Fin n) (Fin n) α) (k : ℕ) (hk : k ≤ n) :
    A.leadingBlock k hk = A.submatrix (Fin.castLE hk) (Fin.castLE hk) :=
  (rfl)

@[simp]
theorem leadingBlock_apply (A : Matrix (Fin n) (Fin n) α) (k : ℕ) (hk : k ≤ n) (i j : Fin k) :
    A.leadingBlock k hk i j = A (Fin.castLE hk i) (Fin.castLE hk j) :=
  (rfl)

/-- The leading principal block of order `n` is the whole matrix. -/
@[simp]
theorem leadingBlock_self (A : Matrix (Fin n) (Fin n) α) : A.leadingBlock n le_rfl = A := by
  ext i j
  simp

/-- A leading principal block of a leading principal block is the corresponding leading principal
block of the original matrix. -/
@[simp]
theorem leadingBlock_leadingBlock (A : Matrix (Fin n) (Fin n) α) {k m : ℕ}
    (hk : k ≤ n) (hm : m ≤ k) :
    (A.leadingBlock k hk).leadingBlock m hm = A.leadingBlock m (hm.trans hk) := by
  simp only [leadingBlock_eq_submatrix, submatrix_submatrix, Fin.castLE_comp_castLE]

@[simp]
theorem leadingBlock_transpose (A : Matrix (Fin n) (Fin n) α) (k : ℕ) (hk : k ≤ n) :
    Aᵀ.leadingBlock k hk = (A.leadingBlock k hk)ᵀ :=
  (rfl)

@[simp]
theorem leadingBlock_conjTranspose [Star α] (A : Matrix (Fin n) (Fin n) α) (k : ℕ)
    (hk : k ≤ n) : Aᴴ.leadingBlock k hk = (A.leadingBlock k hk)ᴴ :=
  (rfl)

/-- The leading principal block of the identity matrix is the identity matrix. -/
@[simp]
theorem leadingBlock_one [Zero α] [One α] (k : ℕ) (hk : k ≤ n) :
    (1 : Matrix (Fin n) (Fin n) α).leadingBlock k hk = 1 :=
  submatrix_one _ (Fin.castLE_injective hk)

/-- The leading principal block of an upper triangular matrix is upper triangular. -/
theorem IsUpperTriangular.leadingBlock [Zero α] {A : Matrix (Fin n) (Fin n) α}
    (hA : A.IsUpperTriangular) (k : ℕ) (hk : k ≤ n) : (A.leadingBlock k hk).IsUpperTriangular :=
  hA.submatrix_of_strictMono (Fin.strictMono_castLE hk)

/-- The leading principal block of a lower triangular matrix is lower triangular. -/
theorem IsLowerTriangular.leadingBlock [Zero α] {A : Matrix (Fin n) (Fin n) α}
    (hA : A.IsLowerTriangular) (k : ℕ) (hk : k ≤ n) : (A.leadingBlock k hk).IsLowerTriangular :=
  fun _ _ hij ↦ hA (toDual_lt_toDual.mpr (Fin.strictMono_castLE hk (toDual_lt_toDual.mp hij)))

/-- An index of `Fin n` outside the range of `Fin.castLE hk` lies after every index in it. -/
private theorem castLE_lt_of_notMem_range {k : ℕ} (hk : k ≤ n) {l : Fin n}
    (hl : l ∉ Set.range (Fin.castLE hk)) (i : Fin k) : Fin.castLE hk i < l := by
  rw [Fin.lt_def, Fin.val_castLE]
  by_contra hli
  exact hl ⟨⟨l, by have := i.isLt; omega⟩, Fin.ext (Fin.val_castLE hk _)⟩

/-- The leading principal block of `A * B` is the product of the leading blocks when `A` is
lower triangular: the first `k` rows of `A` vanish outside the first `k` columns. -/
theorem leadingBlock_mul_of_isLowerTriangular [NonUnitalNonAssocSemiring α]
    {A B : Matrix (Fin n) (Fin n) α} (hA : A.IsLowerTriangular) (k : ℕ) (hk : k ≤ n) :
    (A * B).leadingBlock k hk = A.leadingBlock k hk * B.leadingBlock k hk :=
  submatrix_mul_of_injective A B _ _ _ (Fin.castLE_injective hk) fun i _ h ↦
    by_contra fun hl ↦ h (hA (toDual_lt_toDual.mpr (castLE_lt_of_notMem_range hk hl i)))

/-- The leading principal block of `A * B` is the product of the leading blocks when `B` is
upper triangular: the first `k` columns of `B` vanish outside the first `k` rows. -/
theorem leadingBlock_mul_of_isUpperTriangular [NonUnitalNonAssocSemiring α]
    {A B : Matrix (Fin n) (Fin n) α} (hB : B.IsUpperTriangular) (k : ℕ) (hk : k ≤ n) :
    (A * B).leadingBlock k hk = A.leadingBlock k hk * B.leadingBlock k hk :=
  submatrix_mul_of_injective_right A B _ _ _ (Fin.castLE_injective hk) fun _ j h ↦
    -- `IsUpperTriangular` is `BlockTriangular id`, so `hB` takes the comparison of `id`-images
    by_contra fun hl ↦ h (hB (castLE_lt_of_notMem_range hk hl j))

end LeadingBlock

section TrailingBlock

variable {α : Type*} {n : ℕ}

/-- The trailing principal block of order `n - k` of a square matrix indexed by `Fin n`: the
submatrix on its last `n - k` rows and columns. -/
def trailingBlock (A : Matrix (Fin n) (Fin n) α) (k : ℕ) :
    Matrix (Fin (n - k)) (Fin (n - k)) α :=
  A.submatrix (fun i ↦ ⟨k + i, by omega⟩) (fun i ↦ ⟨k + i, by omega⟩)

/-- The defining formula of `trailingBlock`. -/
theorem trailingBlock_def (A : Matrix (Fin n) (Fin n) α) (k : ℕ) :
    A.trailingBlock k = A.submatrix (fun i : Fin (n - k) ↦ ⟨k + i, by omega⟩)
      (fun i : Fin (n - k) ↦ ⟨k + i, by omega⟩) :=
  (rfl)

/-- The entries of the trailing block. -/
@[simp]
theorem trailingBlock_apply (A : Matrix (Fin n) (Fin n) α) (k : ℕ) (i j : Fin (n - k)) :
    A.trailingBlock k i j = A ⟨k + i, by omega⟩ ⟨k + j, by omega⟩ :=
  (rfl)

/-- The trailing block of the transpose is the transpose of the trailing block. -/
@[simp]
theorem trailingBlock_transpose (A : Matrix (Fin n) (Fin n) α) (k : ℕ) :
    Aᵀ.trailingBlock k = (A.trailingBlock k)ᵀ :=
  (rfl)

/-- The trailing block of the conjugate transpose is the conjugate transpose of the trailing
block. -/
@[simp]
theorem trailingBlock_conjTranspose [Star α] (A : Matrix (Fin n) (Fin n) α) (k : ℕ) :
    Aᴴ.trailingBlock k = (A.trailingBlock k)ᴴ :=
  (rfl)

end TrailingBlock

/-! ### LU factorizations -/

section IsLU

variable {m : Type*} [Fintype m] [LT m]

/-- `IsLU A L U` says that `A = L * U` is an *LU factorization* of `A`: `L` is unit lower
triangular and `U` is upper triangular. -/
structure IsLU [Semiring R] (A L U : Matrix m m R) : Prop where
  /-- The left factor is lower triangular. -/
  isLowerTriangular : L.IsLowerTriangular
  /-- The left factor has ones on its diagonal. -/
  left_apply_self : ∀ i, L i i = 1
  /-- The right factor is upper triangular. -/
  isUpperTriangular : U.IsUpperTriangular
  /-- The factors multiply to `A`. -/
  mul_eq : L * U = A

/-- An LU factorization consists of a unit lower triangular `L` and an upper triangular `U` with
`L * U = A`. -/
theorem isLU_iff [Semiring R] {A L U : Matrix m m R} :
    IsLU A L U ↔
      L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ U.IsUpperTriangular ∧ L * U = A :=
  ⟨fun h ↦ ⟨h.isLowerTriangular, h.left_apply_self, h.isUpperTriangular, h.mul_eq⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- The left factor of an LU factorization is block unitriangular for the reversed order of the
indices, the form used by block row reduction. -/
theorem IsLU.blockUnitriangular [Semiring R] [DecidableEq m] {A L U : Matrix m m R}
    (h : IsLU A L U) : L.BlockUnitriangular toDual :=
  blockUnitriangular_iff.mpr ⟨h.isLowerTriangular, fun i j hij ↦ by
    rw [toDual_inj.mp hij, one_apply_eq, h.left_apply_self]⟩

/-- The image of an LU factorization under a ring homomorphism of the entries is an LU
factorization. -/
theorem IsLU.map [Semiring R] {S : Type*} [Semiring S] {A L U : Matrix m m R} (h : IsLU A L U)
    (f : R →+* S) : IsLU (A.map f) (L.map f) (U.map f) where
  isLowerTriangular := h.isLowerTriangular.map f
  left_apply_self i := by rw [map_apply, h.left_apply_self, map_one]
  isUpperTriangular := h.isUpperTriangular.map f
  mul_eq := by rw [← Matrix.map_mul, h.mul_eq]

end IsLU

/-- The leading principal blocks of the factors of an LU factorization of `A` form an LU
factorization of the leading principal block of `A`. -/
theorem IsLU.leadingBlock [Semiring R] {n : ℕ} {A L U : Matrix (Fin n) (Fin n) R}
    (h : IsLU A L U) (k : ℕ) (hk : k ≤ n) :
    IsLU (A.leadingBlock k hk) (L.leadingBlock k hk) (U.leadingBlock k hk) where
  isLowerTriangular := h.isLowerTriangular.leadingBlock k hk
  left_apply_self i := by rw [leadingBlock_apply, h.left_apply_self]
  isUpperTriangular := h.isUpperTriangular.leadingBlock k hk
  mul_eq := by rw [← leadingBlock_mul_of_isUpperTriangular h.isUpperTriangular, h.mul_eq]

section CommRing

variable [CommRing R] {n : ℕ} {A L U L' U' : Matrix (Fin n) (Fin n) R}

/-- **Leading minors of an LU factorization.** For every LU factorization `A = L * U`, the leading
principal minor of order `k` of `A` is the product of the first `k` diagonal entries of `U`. -/
theorem IsLU.det_leadingBlock (h : IsLU A L U) (k : ℕ) (hk : k ≤ n) :
    (A.leadingBlock k hk).det = ∏ i : Fin k, U (Fin.castLE hk i) (Fin.castLE hk i) := by
  rw [← (h.leadingBlock k hk).mul_eq, det_mul,
    det_of_isLowerTriangular _ (h.isLowerTriangular.leadingBlock k hk),
    det_of_isUpperTriangular (h.isUpperTriangular.leadingBlock k hk)]
  simp [h.left_apply_self]

/-- In an LU factorization `A = L * U`, the diagonal entry `U j j` is nonzero when the leading
principal minor of order `j + 1` of `A` is. -/
theorem IsLU.right_apply_self_ne_zero (h : IsLU A L U) (j : Fin n)
    (hj : (A.leadingBlock (j + 1) j.isLt).det ≠ 0) : U j j ≠ 0 := by
  intro hU
  refine hj ?_
  rw [h.det_leadingBlock]
  exact Finset.prod_eq_zero (Finset.mem_univ (Fin.last j)) (by
    rwa [show Fin.castLE j.isLt (Fin.last j) = j from Fin.ext (by simp)])

/-- **Existence of the LU factorization.** A square matrix over a commutative ring whose proper
leading principal minors, of orders `0, …, n − 1`, are units has an LU factorization. -/
theorem exists_isLU_of_isUnit_det_leadingBlock (A : Matrix (Fin n) (Fin n) R)
    (hA : ∀ k (hk : k < n), IsUnit (A.leadingBlock k hk.le).det) :
    ∃ L U, IsLU A L U := by
  -- Row reduction by a lower unitriangular `P` makes `P * A` upper triangular.
  obtain ⟨P, hP, hPA⟩ := exists_blockUnitriangular_mul_blockTriangular (b := id) A fun i ↦ by
    have hi := hA i i.isLt
    rw [leadingBlock_eq_submatrix, det_submatrix_castLE_eq_det_toSquareBlockProp] at hi
    -- `j < i` on `Fin n` is by definition `(j : ℕ) < i`
    exact hi
  refine ⟨P⁻¹, P * A, ⟨hP.inv.blockTriangular, fun i ↦ ?_, hPA, ?_⟩⟩
  · rw [hP.inv.apply_of_eq rfl, one_apply_eq]
  · rw [← Matrix.mul_assoc, nonsing_inv_mul _ hP.isUnit_det, Matrix.one_mul]

/-- **Uniqueness of the LU factorization.** Over a commutative ring without zero divisors, a
square matrix whose proper leading principal minors are nonzero has at most one LU
factorization. The matrix itself may be singular. -/
theorem IsLU.unique [NoZeroDivisors R] (h : IsLU A L U) (h' : IsLU A L' U')
    (hA : ∀ k (hk : k < n), (A.leadingBlock k hk.le).det ≠ 0) : L = L' ∧ U = U' := by
  -- `M = L'⁻¹ * L` is lower unitriangular and `M * U = U'` is upper triangular.
  have hM := h'.blockUnitriangular.inv.mul h.blockUnitriangular
  have hMU : L'⁻¹ * L * U = U' := by
    rw [Matrix.mul_assoc, h.mul_eq, ← h'.mul_eq,
      nonsing_inv_mul_cancel_left _ _ h'.blockUnitriangular.isUnit_det]
  -- So `M` is upper triangular as well, since only the last diagonal entry of `U` may vanish.
  have hup : (L'⁻¹ * L).IsUpperTriangular :=
    (hMU ▸ h'.isUpperTriangular).of_mul_left h.isUpperTriangular fun j hj ↦ by
      obtain ⟨i, hji⟩ := not_isMax_iff.mp hj
      exact h.right_apply_self_ne_zero j (hA (j + 1) (by have := i.isLt; omega))
  have hM1 : L'⁻¹ * L = 1 := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [hM.blockTriangular (toDual_lt_toDual.mpr hij), one_apply_ne hij.ne]
    · exact hM.apply_of_eq rfl
    · rw [hup hij, one_apply_ne hij.ne']
  refine ⟨?_, ?_⟩
  · rw [← mul_nonsing_inv_cancel_left L' L h'.blockUnitriangular.isUnit_det, hM1, Matrix.mul_one]
  · rw [← hMU, hM1, Matrix.one_mul]

/-- If `u_tt = 0` with `t + 1 < n` in an LU factorization, adding column `t + 1` of `L` to column
`t` and subtracting row `t` of `U` from row `t + 1` gives a second LU factorization. -/
private theorem IsLU.exists_ne_of_right_apply_self_eq_zero [Nontrivial R] (h : IsLU A L U)
    {t : Fin n} (ht : (t : ℕ) + 1 < n) (h0 : U t t = 0) :
    ∃ L' U', IsLU A L' U' ∧ L' ≠ L := by
  let q : Fin n := ⟨t + 1, ht⟩
  have htq : t < q := Fin.lt_def.mpr (Nat.lt_succ_self t)
  refine ⟨L * transvection q t 1, transvection q t (-1) * U, ⟨fun a b hab ↦ ?_, fun a ↦ ?_,
    fun a b hab ↦ ?_, ?_⟩, fun heq ↦ ?_⟩
  · -- only column `t` changes, and it gains column `q > t` of `L`
    have hab : a < b := toDual_lt_toDual.mp hab
    by_cases hb : b = t
    · rw [hb] at hab ⊢
      rw [mul_transvection_apply_same, h.isLowerTriangular hab,
        h.isLowerTriangular (hab.trans htq), mul_zero, add_zero]
    · rw [mul_transvection_apply_of_ne (hb := hb), h.isLowerTriangular hab]
  · by_cases ha : a = t
    · rw [ha, mul_transvection_apply_same, h.left_apply_self, h.isLowerTriangular htq, mul_zero,
        add_zero]
    · rw [mul_transvection_apply_of_ne (hb := ha), h.left_apply_self]
  · -- only row `q` changes, and it loses row `t`, which vanishes up to column `t`
    by_cases ha : a = q
    · rw [ha] at hab ⊢
      -- `hab : id b < id q` with `q = t + 1`, so `b ≤ t`
      have hbq : (b : ℕ) < t + 1 := by simpa only [id_eq, Fin.lt_def, q] using hab
      have hbt : b ≤ t := Fin.le_iff_val_le_val.mpr (by omega)
      rw [transvection_mul_apply_same, h.isUpperTriangular hab]
      rcases hbt.lt_or_eq with hbt | rfl
      · rw [h.isUpperTriangular hbt, mul_zero, add_zero]
      · rw [h0, mul_zero, add_zero]
    · rw [transvection_mul_apply_of_ne (ha := ha), h.isUpperTriangular hab]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (transvection q t 1),
      transvection_mul_transvection_same (h := htq.ne'), add_neg_cancel, transvection_zero,
      Matrix.one_mul, h.mul_eq]
  · have hqt := congrFun (congrFun heq q) t
    rw [mul_transvection_apply_same, h.left_apply_self, mul_one, add_eq_left] at hqt
    exact one_ne_zero hqt

/-- **Non-uniqueness at a vanishing leading minor.** Over an integral domain, if a square matrix
has an LU factorization and one of its proper leading principal minors vanishes, it has a second
LU factorization with a different unit lower triangular factor. -/
theorem IsLU.exists_ne_of_det_leadingBlock_eq_zero [IsDomain R] (h : IsLU A L U) {k : ℕ}
    (hk : k < n) (h0 : (A.leadingBlock k hk.le).det = 0) :
    ∃ L' U', IsLU A L' U' ∧ L' ≠ L := by
  rw [h.det_leadingBlock, Finset.prod_eq_zero_iff] at h0
  obtain ⟨t, -, ht⟩ := h0
  have := t.isLt
  exact h.exists_ne_of_right_apply_self_eq_zero (by simp only [Fin.val_castLE]; omega) ht

end CommRing

/-- **The LU factorization of a symmetric matrix.** If `A = L * U` is an LU factorization of a
symmetric matrix over a commutative ring, then `U = D * Lᵀ` for the diagonal matrix `D` with the
diagonal of `U`, so that `A = L * D * Lᵀ`. No leading minor needs to be nonzero. -/
theorem IsLU.right_eq_diagonal_mul_transpose {m : Type*} [Fintype m] [DecidableEq m]
    [LinearOrder m] [CommRing R] {A L U : Matrix m m R} (h : IsLU A L U) (hA : A.IsSymm) :
    U = diagonal U.diag * Lᵀ := by
  have hL := h.blockUnitriangular
  have hLt : IsUnit Lᵀ.det := by
    rw [det_transpose]
    exact hL.isUnit_det
  -- `Y = L⁻¹ * Uᵀ` is lower triangular, and `Y = U * (Lᵀ)⁻¹ = Yᵀ` by the symmetry of `L * U`.
  have hY : L⁻¹ * Uᵀ = U * Lᵀ⁻¹ := by
    calc L⁻¹ * Uᵀ = L⁻¹ * (Uᵀ * Lᵀ) * Lᵀ⁻¹ := by
          rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hLt]
      _ = U * Lᵀ⁻¹ := by
          rw [← transpose_mul, h.mul_eq, hA.eq, ← h.mul_eq,
            nonsing_inv_mul_cancel_left _ _ hL.isUnit_det]
  have hYt : (L⁻¹ * Uᵀ)ᵀ = L⁻¹ * Uᵀ := by
    rw [transpose_mul, transpose_transpose, transpose_nonsing_inv, hY]
  have hlower : (L⁻¹ * Uᵀ).BlockTriangular toDual :=
    hL.inv.blockTriangular.mul h.isUpperTriangular.transpose
  -- So `Y` is diagonal, with the diagonal of `Uᵀ`.
  have hdiag : L⁻¹ * Uᵀ = diagonal U.diag := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [hlower (toDual_lt_toDual.mpr hij), diagonal_apply_ne _ hij.ne]
    · rw [hL.inv.mul_apply_of_eq h.isUpperTriangular.transpose rfl, transpose_apply,
        diagonal_apply_eq, diag_apply]
    · rw [← hYt, transpose_apply, hlower (toDual_lt_toDual.mpr hij),
        diagonal_apply_ne _ hij.ne']
  rw [← hdiag, hY, nonsing_inv_mul_cancel_right _ _ hLt]

section Field

variable {K : Type*} [Field K] {n : ℕ}

/-- **Existence and uniqueness of the LU factorization.** Over a field, a square matrix has
exactly one LU factorization if and only if its proper leading principal minors, of orders
`0, …, n − 1`, are nonzero. The last leading minor, the determinant of the matrix itself, may
vanish. -/
theorem existsUnique_isLU_iff (A : Matrix (Fin n) (Fin n) K) :
    (∃! LU : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K, IsLU A LU.1 LU.2) ↔
      ∀ k (hk : k < n), (A.leadingBlock k hk.le).det ≠ 0 := by
  constructor
  · rintro ⟨⟨L, U⟩, hLU, huniq⟩ k hk h0
    obtain ⟨L', U', hLU', hne⟩ := hLU.exists_ne_of_det_leadingBlock_eq_zero hk h0
    exact hne (congrArg Prod.fst ((huniq (L', U') hLU').trans (huniq (L, U) hLU).symm))
  · intro hA
    obtain ⟨L, U, hLU⟩ :=
      exists_isLU_of_isUnit_det_leadingBlock A fun k hk ↦ (hA k hk).isUnit
    refine ⟨(L, U), hLU, fun LU hLU' ↦ ?_⟩
    obtain ⟨hL, hU⟩ := hLU'.unique hLU hA
    exact Prod.ext hL hU

/-- **The LU factorization of the conjugate transpose.** If `A = L * U` is an LU factorization of a
nonsingular matrix and `D` is the diagonal of `U`, then `Aᴴ = (D⁻¹ * U)ᴴ * (Dᴴ * Lᴴ)` is an LU
factorization of `Aᴴ`. -/
theorem IsLU.conjTranspose [StarRing K] {A L U : Matrix (Fin n) (Fin n) K} (h : IsLU A L U)
    (hA : A.det ≠ 0) :
    IsLU Aᴴ ((diagonal U.diag)⁻¹ * U)ᴴ ((diagonal U.diag)ᴴ * Lᴴ) := by
  have hdiag : ∀ i, U i i ≠ 0 := by
    rw [← leadingBlock_self A, h.det_leadingBlock] at hA
    simp only [Fin.castLE_rfl, id_eq] at hA
    exact fun i ↦ Finset.prod_ne_zero_iff.mp hA i (Finset.mem_univ i)
  have hD : IsUnit (diagonal U.diag).det := by
    rw [det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i
  -- `D⁻¹ * U` is upper triangular, and `D * (D⁻¹ * U) = U` puts ones on its diagonal.
  have hDU : ((diagonal U.diag)⁻¹ * U).IsUpperTriangular := by
    rw [inv_diagonal]
    exact (blockTriangular_diagonal _).mul h.isUpperTriangular
  have hDU1 : ∀ i, ((diagonal U.diag)⁻¹ * U) i i = 1 := by
    intro i
    have hi := congrFun (congrFun (mul_nonsing_inv_cancel_left _ U hD) i) i
    rw [diagonal_mul, diag_apply] at hi
    exact (mul_eq_left₀ (hdiag i)).mp hi
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · rw [conjTranspose_apply, hDU (toDual_lt_toDual.mp hij), star_zero]
  · rw [conjTranspose_apply, hDU1, star_one]
  · have hij : j < i := by simpa only [id_eq] using hij
    rw [← conjTranspose_mul, conjTranspose_apply,
      (h.isLowerTriangular.mul (blockTriangular_diagonal _)) (toDual_lt_toDual.mpr hij),
      star_zero]
  · rw [← conjTranspose_mul, ← conjTranspose_mul, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ U hD, h.mul_eq]

end Field

end Matrix
