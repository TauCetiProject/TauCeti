/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# The QR algorithm as an exact iteration of unitary similarities

The QR algorithm for the eigenvalues of a square matrix `A` starts from `B 0 = A` and, at step
`k`, factors `B k = Q k * R k` with `Q k` unitary and `R k` upper triangular, then multiplies the
factors in the other order, `B (k + 1) = R k * Q k`. The shifted algorithm factors
`B k - s k • 1 = Q k * R k` and sets `B (k + 1) = R k * Q k + s k • 1`. In exact arithmetic every
step is a unitary similarity, `B (k + 1) = (Q k)ᴴ * B k * Q k`, and the accumulated factors

* `P k = Q 0 * Q 1 * ⋯ * Q (k - 1)` (`TauCeti.accumulatedQ`), and
* `U k = R (k - 1) * ⋯ * R 1 * R 0` (`TauCeti.accumulatedR`)

are a QR factorization of a polynomial in `A`:
`(A - s (k - 1) • 1) * ⋯ * (A - s 0 • 1) = P k * U k`, which for zero shifts reads
`A ^ k = P k * U k`. Moreover `B k = (P k)ᴴ * A * P k`. These identities are what links the QR
algorithm to simultaneous iteration and to subspace iteration on the powers of `A`, and they are
the starting point of every convergence proof for it.

The factorizations are arbitrary: the predicates `TauCeti.IsQRIteration` and
`TauCeti.IsShiftedQRIteration` record any sequence of QR factorizations, not the output of a
particular algorithm, and no statement here needs `A` or `A - s k • 1` to be nonsingular.
Unitary matrices are Mathlib's `unitary` over a star semiring, which covers the complex
unitary and the real orthogonal case at once. The similarity identities are proved in any star
monoid, for a chain of conjugations `B (k + 1) = star (Q k) * B k * Q k`; the shifted iteration
needs commutative entries.

## Main definitions

* `TauCeti.accumulatedQ`, `TauCeti.accumulatedR`: the ordered products
  `Q 0 * ⋯ * Q (k - 1)` and `R (k - 1) * ⋯ * R 0` of a sequence in a monoid.
* `TauCeti.IsQRIteration A B Q R`: `B`, `Q`, `R` are the iterates and factors of a QR iteration
  started at `A`.
* `TauCeti.IsShiftedQRIteration A s B Q R`: the same with shifts `s`.

## Main results

* `TauCeti.eq_star_mul_mul_of_succ_eq_star_mul_mul`: in a star monoid, a chain of
  conjugations `B (k + 1) = star (Q k) * B k * Q k` is the conjugation
  `B k = star (P k) * B 0 * P k` by the accumulated product.
* `TauCeti.shiftedQRStep_eq_conjTranspose_mul_mul`: a shifted QR step `R * Q + s • 1` from
  `H - s • 1 = Q * R` with unitary `Q` is the unitary similarity `Qᴴ * H * Q`.
* `TauCeti.shiftedQRStep_eq_mul_mul_inv`: with nonsingular `R`, the shifted step is
  `R * (H - s • 1) * R⁻¹ + s • 1`, without a unitarity assumption.
* `Matrix.IsHermitian.shiftedQRStep`: a shifted QR step with unitary `Q` of a Hermitian matrix is
  Hermitian.
* `TauCeti.IsShiftedQRIteration.eq_conjTranspose_mul_mul`: `B k = (P k)ᴴ * A * P k`.
* `TauCeti.IsShiftedQRIteration.isHermitian`: the iterates of a Hermitian matrix are Hermitian.
* `TauCeti.IsShiftedQRIteration.accumulatedR_sub_smul_one_eq_mul`:
  `(A - s (k - 1) • 1) * ⋯ * (A - s 0 • 1) = P k * U k`.
* `TauCeti.IsQRIteration.pow_eq_accumulatedQ_mul_accumulatedR`: `A ^ k = P k * U k`.
* `TauCeti.isQRIteration_iff_isShiftedQRIteration_zero`: the unshifted iteration is the shifted
  iteration with all shifts `0`.

## References

* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  Theorem (6.6.4.4) and (6.6.5.2)–(6.6.5.3).
* L. N. Trefethen, D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Theorem 28.3.
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997, Lemma 4.3.

The identities of the unshifted iteration, with the same accumulated factors stated over a
monoid, were formalized earlier in lean-NASC (B. J. Braams), module `NASC/EigenvalueMethods.lean`.
-/

public section

namespace TauCeti

open Matrix

/-! ### Accumulated products -/

section Accumulated

variable {M : Type*} [Monoid M]

/-- The left-to-right accumulated product `Q 0 * Q 1 * ⋯ * Q (k - 1)` of a sequence `Q`, equal
to `1` for `k = 0`. For the factors of a QR iteration this is the accumulated unitary factor. -/
def accumulatedQ (Q : ℕ → M) (k : ℕ) : M :=
  ((List.range k).map Q).prod

/-- The right-to-left accumulated product `R (k - 1) * ⋯ * R 1 * R 0` of a sequence `R`, equal
to `1` for `k = 0`. For the factors of a QR iteration this is the accumulated triangular
factor. -/
def accumulatedR (R : ℕ → M) (k : ℕ) : M :=
  ((List.range k).map R).reverse.prod

@[simp]
theorem accumulatedQ_zero (Q : ℕ → M) : accumulatedQ Q 0 = 1 := by
  simp [accumulatedQ]

@[simp]
theorem accumulatedQ_succ (Q : ℕ → M) (k : ℕ) :
    accumulatedQ Q (k + 1) = accumulatedQ Q k * Q k :=
  List.prod_range_succ Q k

@[simp]
theorem accumulatedR_zero (R : ℕ → M) : accumulatedR R 0 = 1 := by
  simp [accumulatedR]

@[simp]
theorem accumulatedR_succ (R : ℕ → M) (k : ℕ) :
    accumulatedR R (k + 1) = R k * accumulatedR R k := by
  simp [accumulatedR, List.range_succ]

/-- The accumulated product of a constant sequence is a power. -/
@[simp]
theorem accumulatedQ_const (a : M) (k : ℕ) : accumulatedQ (fun _ ↦ a) k = a ^ k := by
  simp [accumulatedQ, List.map_const']

/-- The accumulated product of a constant sequence is a power. -/
@[simp]
theorem accumulatedR_const (a : M) (k : ℕ) : accumulatedR (fun _ ↦ a) k = a ^ k := by
  simp [accumulatedR, List.map_const']

/-- A submonoid containing `Q 0, …, Q (k - 1)` contains their accumulated product. -/
theorem accumulatedQ_mem {S : Type*} [SetLike S M] [SubmonoidClass S M] {s : S} {Q : ℕ → M}
    {k : ℕ} (hQ : ∀ j < k, Q j ∈ s) : accumulatedQ Q k ∈ s :=
  list_prod_mem <| by simpa using hQ

/-- A submonoid containing `R 0, …, R (k - 1)` contains their accumulated product. -/
theorem accumulatedR_mem {S : Type*} [SetLike S M] [SubmonoidClass S M] {s : S} {R : ℕ → M}
    {k : ℕ} (hR : ∀ j < k, R j ∈ s) : accumulatedR R k ∈ s :=
  list_prod_mem <| by simpa using hR

/-- If each `B (k + 1) = star (Q k) * B k * Q k` with `Q k` unitary, then the accumulated
product `P k = Q 0 * ⋯ * Q (k - 1)` intertwines `B 0` with `B k`: `B 0 * P k = P k * B k`. -/
theorem mul_accumulatedQ_of_succ_eq_star_mul_mul [StarMul M] {B Q : ℕ → M}
    (hQ : ∀ k, Q k ∈ unitary M) (hB : ∀ k, B (k + 1) = star (Q k) * B k * Q k) (k : ℕ) :
    B 0 * accumulatedQ Q k = accumulatedQ Q k * B k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [accumulatedQ_succ, ← mul_assoc, ih, hB]
    simp [mul_assoc, ← mul_assoc (Q k) (star (Q k)), Unitary.mul_star_self_of_mem (hQ k)]

/-- If each `B (k + 1) = star (Q k) * B k * Q k`, then `B k` is the conjugate
`star (P k) * B 0 * P k` by the accumulated product `P k = Q 0 * ⋯ * Q (k - 1)`. -/
theorem eq_star_mul_mul_of_succ_eq_star_mul_mul [StarMul M] {B Q : ℕ → M}
    (hB : ∀ k, B (k + 1) = star (Q k) * B k * Q k) (k : ℕ) :
    B k = star (accumulatedQ Q k) * B 0 * accumulatedQ Q k := by
  induction k with
  | zero => simp
  | succ k ih => simp [hB k, ih, mul_assoc]

end Accumulated

/-! ### QR iterations -/

variable {n α : Type*} [Fintype n] [DecidableEq n]

section ShiftedFactors

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ι}

section

variable [Semiring α] {Q R : Matrix ι ι α} {w : α}

/-- Off the diagonal, row `n` of a shifted QR step is a multiple of row `n` of `Q` when
row `n` of `R` vanishes off the diagonal. -/
theorem shiftedQRStep_apply_of_diagonal_row (hRn : ∀ j, j ≠ n → R n j = 0) {j : ι} (hj : j ≠ n) :
    (R * Q + w • 1) n j = R n n * Q n j := by
  rw [Matrix.add_apply, Matrix.mul_apply,
    Fintype.sum_eq_single n fun i hi ↦ by rw [hRn i hi, zero_mul]]
  simp [hj.symm]

end

section

variable [CommRing α] {T Q R : Matrix ι ι α} {w : α}

/-- If row `n` is supported on `m` and `n` before and after a shifted QR step and row `n`
of `R` is diagonal, the product of entries `(n, m)` and `(m, j)` factors through `T n m` for
`j` outside that support. -/
theorem shiftedQRStep_apply_mul_of_sparse_row (hTn : ∀ j, j ≠ m → j ≠ n → T n j = 0)
    (hRn : ∀ j, j ≠ n → R n j = 0) (hQR : T - w • 1 = Q * R)
    (hSn : ∀ j, j ≠ m → j ≠ n → (R * Q + w • 1) n j = 0) {j : ι} (hjm : j ≠ m)
    (hjn : j ≠ n) :
    (R * Q + w • 1) n m * (R * Q + w • 1) m j = R n n * (T n m * Q m j) := by
  set S := R * Q + w • 1 with hS
  have hr {i : ι} (hi : i ≠ n) : R n n * Q n i = S n i :=
    (shiftedQRStep_apply_of_diagonal_row hRn hi).symm
  rcases eq_or_ne m n with rfl | hmn
  · rw [mul_left_comm, hr hjn, hSn j hjm hjn, mul_zero, mul_zero]
  have hQS : Q * S = T * Q := by
    rw [hS, Matrix.mul_add, ← Matrix.mul_assoc, ← hQR, Matrix.sub_mul]
    simp
  have h := congr_fun₂ hQS n j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_eq_add (f := fun i ↦ T n i * Q i j) m n hmn
    fun i hi ↦ by rw [hTn i hi.1 hi.2, zero_mul]] at h
  have h' := congrArg (R n n * ·) h
  simp only [Finset.mul_sum] at h'
  rw [Fintype.sum_eq_add m n hmn fun i hi ↦ by
    rw [← mul_assoc, hr hi.2, hSn i hi.1 hi.2, zero_mul], hSn j hjm hjn] at h'
  rw [mul_zero, mul_zero, add_zero, ← mul_assoc, hr hmn, mul_add,
    mul_left_comm (R n n) (T n n), hr hjn, hSn j hjm hjn, mul_zero, add_zero] at h'
  exact h'

end

variable [Ring α] [StarRing α] {T Q R : Matrix ι ι α} {w : α}

/-- Recover the right factor of a shifted QR factorization by multiplying by `Qᴴ`. -/
theorem conjTranspose_mul_sub_smul_one_of_shiftedQR (hQ : Q ∈ unitary (Matrix ι ι α))
    (hQR : T - w • 1 = Q * R) : Qᴴ * (T - w • 1) = R := by
  rw [hQR, ← Matrix.mul_assoc, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hQ,
    Matrix.one_mul]

/-- Compute the right factor entrywise by summing products of entries of `Qᴴ` and `T - w • 1`. -/
theorem sum_star_mul_apply_of_shiftedQR (hQ : Q ∈ unitary (Matrix ι ι α))
    (hQR : T - w • 1 = Q * R) (j : ι) :
    ∑ i, star (Q i n) * (T - w • 1) i j = R n j := by
  simpa only [Matrix.mul_apply, conjTranspose_apply] using
    congr_fun₂ (conjTranspose_mul_sub_smul_one_of_shiftedQR hQ hQR) n j

/-- If row `n` of a Hermitian matrix is supported on `m` and `n`, the diagonal entry `R n n`
of its shifted QR factorization has just two contributions. -/
theorem shiftedQRFactor_apply_diag_of_sparse_row (hmn : m ≠ n) (hT : T.IsHermitian)
    (hTn : ∀ j, j ≠ m → j ≠ n → T n j = 0) (hQ : Q ∈ unitary (Matrix ι ι α))
    (hQR : T - w • 1 = Q * R) :
    R n n = star (Q m n) * star (T n m) + star (Q n n) * (T n n - w) := by
  rw [← sum_star_mul_apply_of_shiftedQR hQ hQR, Fintype.sum_eq_add m n hmn fun i hi ↦ ?_]
  · simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_ne hmn, one_apply_eq, hT.apply,
      smul_eq_mul, mul_zero, mul_one, sub_zero]
  · rw [Matrix.sub_apply, ← hT.apply, hTn i hi.1 hi.2]
    simp [hi.2]

end ShiftedFactors

section Step

variable [CommRing α]

/-- A shifted QR step with nonsingular `R` is a similarity by `R`: if `H - s • 1 = Q * R`,
then `R * Q + s • 1 = R * (H - s • 1) * R⁻¹ + s • 1`. No triangularity or unitarity is needed. -/
theorem shiftedQRStep_eq_mul_mul_inv {H Q R : Matrix n n α} (s : α)
    (hQR : H - s • 1 = Q * R) (hdet : IsUnit R.det) :
    R * Q + s • 1 = R * (H - s • 1) * R⁻¹ + s • 1 := by
  rw [Matrix.mul_assoc, hQR, mul_nonsing_inv_cancel_right _ _ hdet]

variable [StarRing α]

/-- A shifted QR step is a unitary similarity: if `H - s • 1 = Q * R` with `Q` unitary, then
`R * Q + s • 1 = Qᴴ * H * Q`. No triangularity of `R` is needed. -/
theorem shiftedQRStep_eq_conjTranspose_mul_mul {H Q R : Matrix n n α} (s : α)
    (hQ : Q ∈ unitary (Matrix n n α)) (hQR : H - s • 1 = Q * R) :
    R * Q + s • 1 = Qᴴ * H * Q := by
  have hs : Qᴴ * Q = 1 := Unitary.star_mul_self_of_mem hQ
  have hR := (conjTranspose_mul_sub_smul_one_of_shiftedQR hQ hQR).symm
  simp [hR, Matrix.mul_sub, Matrix.sub_mul, hs]

/-- A shifted QR step `R * Q + k • 1` from `H - k • 1 = Q * R` with `Q` unitary is Hermitian
when `H` is. When the step is also upper Hessenberg (for instance by
`Matrix.IsUpperHessenberg.shiftedQRStep` or
`Matrix.IsUnreducedHessenberg.isUpperHessenberg_shiftedQRStep`), it is therefore Hermitian
tridiagonal by `Matrix.IsHermitian.isTridiagonal_of_isUpperHessenberg`. -/
theorem _root_.Matrix.IsHermitian.shiftedQRStep {H Q R : Matrix n n α} (hH : H.IsHermitian)
    (k : α) (hQ : Q ∈ unitary (Matrix n n α)) (hQR : H - k • 1 = Q * R) :
    (R * Q + k • 1).IsHermitian := by
  rw [shiftedQRStep_eq_conjTranspose_mul_mul k hQ hQR]
  exact isHermitian_conjTranspose_mul_mul Q hH

end Step

section Defs

variable [LT n] [Semiring α] [StarRing α]

/-- `IsQRIteration A B Q R`: the matrices `B k` are the iterates and `Q k`, `R k` the factors of
an exact QR iteration started at `A`. That is, `B 0 = A`, and for every `k` the matrix `B k`
factors as `Q k * R k` with `Q k` unitary and `R k` upper triangular, and
`B (k + 1) = R k * Q k`. The factorizations are arbitrary QR factorizations. -/
structure IsQRIteration (A : Matrix n n α) (B Q R : ℕ → Matrix n n α) : Prop where
  /-- The iteration starts at `A`. -/
  zero : B 0 = A
  /-- The orthogonal factors are unitary. -/
  mem_unitary (k : ℕ) : Q k ∈ unitary (Matrix n n α)
  /-- The triangular factors are upper triangular. -/
  isUpperTriangular (k : ℕ) : (R k).IsUpperTriangular
  /-- Each iterate is the product of its factors. -/
  eq_mul (k : ℕ) : B k = Q k * R k
  /-- The next iterate multiplies the factors in the reverse order. -/
  succ (k : ℕ) : B (k + 1) = R k * Q k

end Defs

namespace IsQRIteration

variable [Semiring α] [StarRing α] {A : Matrix n n α} {B Q R : ℕ → Matrix n n α}

/-- One step of a QR iteration is a unitary similarity: `B (k + 1) = (Q k)ᴴ * B k * Q k`. -/
theorem succ_eq_conjTranspose_mul_mul [LT n] (h : IsQRIteration A B Q R) (k : ℕ) :
    B (k + 1) = (Q k)ᴴ * B k * Q k := by
  have hs : (Q k)ᴴ * Q k = 1 := Unitary.star_mul_self_of_mem (h.mem_unitary k)
  rw [h.succ, h.eq_mul, ← Matrix.mul_assoc, hs, Matrix.one_mul]

/-- The accumulated unitary factor `Q 0 * ⋯ * Q (k - 1)` of a QR iteration is unitary. -/
theorem accumulatedQ_mem_unitary [LT n] (h : IsQRIteration A B Q R) (k : ℕ) :
    accumulatedQ Q k ∈ unitary (Matrix n n α) :=
  accumulatedQ_mem fun j _ ↦ h.mem_unitary j

/-- The accumulated triangular factor `R (k - 1) * ⋯ * R 0` of a QR iteration is upper
triangular. -/
theorem isUpperTriangular_accumulatedR [LinearOrder n]
    (h : IsQRIteration A B Q R) (k : ℕ) : (accumulatedR R k).IsUpperTriangular :=
  accumulatedR_mem (s := blockTriangularSubsemiring α id) fun j _ ↦ h.isUpperTriangular j

/-- The accumulated unitary factor intertwines `A` with the iterates of a QR iteration:
`A * P k = P k * B k` for `P k = Q 0 * ⋯ * Q (k - 1)`. -/
theorem mul_accumulatedQ [LT n] (h : IsQRIteration A B Q R) (k : ℕ) :
    A * accumulatedQ Q k = accumulatedQ Q k * B k :=
  h.zero ▸ mul_accumulatedQ_of_succ_eq_star_mul_mul h.mem_unitary h.succ_eq_conjTranspose_mul_mul k

/-- The iterates of a QR iteration are unitarily similar to `A`:
`B k = (P k)ᴴ * A * P k` for `P k = Q 0 * ⋯ * Q (k - 1)`. -/
theorem eq_conjTranspose_mul_mul [LT n] (h : IsQRIteration A B Q R) (k : ℕ) :
    B k = (accumulatedQ Q k)ᴴ * A * accumulatedQ Q k :=
  h.zero ▸ eq_star_mul_mul_of_succ_eq_star_mul_mul h.succ_eq_conjTranspose_mul_mul k

/-- All iterates of a QR iteration started at a Hermitian matrix are Hermitian. -/
theorem isHermitian [LT n] (h : IsQRIteration A B Q R) (hA : A.IsHermitian) (k : ℕ) :
    (B k).IsHermitian := by
  rw [h.eq_conjTranspose_mul_mul]
  exact isHermitian_conjTranspose_mul_mul _ hA

/-- The accumulated factors of a QR iteration are a QR factorization of the powers of `A`:
`A ^ k = P k * U k` for `P k = Q 0 * ⋯ * Q (k - 1)` and `U k = R (k - 1) * ⋯ * R 0`. -/
theorem pow_eq_accumulatedQ_mul_accumulatedR [LT n] (h : IsQRIteration A B Q R) (k : ℕ) :
    A ^ k = accumulatedQ Q k * accumulatedR R k := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ', ih, ← mul_assoc, h.mul_accumulatedQ, h.eq_mul]

end IsQRIteration

section Shifted

variable [LT n] [CommRing α] [StarRing α]

/-- `IsShiftedQRIteration A s B Q R`: the matrices `B k` are the iterates and `Q k`, `R k` the
factors of an exact QR iteration with shifts `s k` started at `A`. That is, `B 0 = A`, and for
every `k` the matrix `B k - s k • 1` factors as `Q k * R k` with `Q k` unitary and `R k` upper
triangular, and `B (k + 1) = R k * Q k + s k • 1`. -/
structure IsShiftedQRIteration (A : Matrix n n α) (s : ℕ → α) (B Q R : ℕ → Matrix n n α) :
    Prop where
  /-- The iteration starts at `A`. -/
  zero : B 0 = A
  /-- The orthogonal factors are unitary. -/
  mem_unitary (k : ℕ) : Q k ∈ unitary (Matrix n n α)
  /-- The triangular factors are upper triangular. -/
  isUpperTriangular (k : ℕ) : (R k).IsUpperTriangular
  /-- Each shifted iterate is the product of its factors. -/
  sub_smul_one_eq_mul (k : ℕ) : B k - s k • 1 = Q k * R k
  /-- The next iterate multiplies the factors in the reverse order and restores the shift. -/
  succ (k : ℕ) : B (k + 1) = R k * Q k + s k • 1

/-- The unshifted QR iteration is the shifted QR iteration with all shifts `0`. -/
theorem isQRIteration_iff_isShiftedQRIteration_zero {A : Matrix n n α}
    {B Q R : ℕ → Matrix n n α} : IsQRIteration A B Q R ↔ IsShiftedQRIteration A 0 B Q R :=
  ⟨fun h ↦ ⟨h.zero, h.mem_unitary, h.isUpperTriangular, by simpa using h.eq_mul,
      by simpa using h.succ⟩,
    fun h ↦ ⟨h.zero, h.mem_unitary, h.isUpperTriangular, by simpa using h.sub_smul_one_eq_mul,
      by simpa using h.succ⟩⟩

/-- A QR iteration is a shifted QR iteration with all shifts `0`. -/
theorem IsQRIteration.isShiftedQRIteration {A : Matrix n n α} {B Q R : ℕ → Matrix n n α}
    (h : IsQRIteration A B Q R) : IsShiftedQRIteration A 0 B Q R :=
  isQRIteration_iff_isShiftedQRIteration_zero.1 h

namespace IsShiftedQRIteration

variable {A : Matrix n n α} {s : ℕ → α} {B Q R : ℕ → Matrix n n α}

/-- One step of a shifted QR iteration is a unitary similarity:
`B (k + 1) = (Q k)ᴴ * B k * Q k`. -/
theorem succ_eq_conjTranspose_mul_mul (h : IsShiftedQRIteration A s B Q R) (k : ℕ) :
    B (k + 1) = (Q k)ᴴ * B k * Q k := by
  rw [h.succ, shiftedQRStep_eq_conjTranspose_mul_mul (s k) (h.mem_unitary k)
    (h.sub_smul_one_eq_mul k)]

/-- The accumulated unitary factor `Q 0 * ⋯ * Q (k - 1)` is unitary. -/
theorem accumulatedQ_mem_unitary (h : IsShiftedQRIteration A s B Q R) (k : ℕ) :
    accumulatedQ Q k ∈ unitary (Matrix n n α) :=
  accumulatedQ_mem fun j _ ↦ h.mem_unitary j

/-- The accumulated unitary factor intertwines `A` with the iterates:
`A * P k = P k * B k` for `P k = Q 0 * ⋯ * Q (k - 1)`. -/
theorem mul_accumulatedQ (h : IsShiftedQRIteration A s B Q R) (k : ℕ) :
    A * accumulatedQ Q k = accumulatedQ Q k * B k :=
  h.zero ▸ mul_accumulatedQ_of_succ_eq_star_mul_mul h.mem_unitary h.succ_eq_conjTranspose_mul_mul k

/-- The iterates of a shifted QR iteration are unitarily similar to `A`:
`B k = (P k)ᴴ * A * P k` for `P k = Q 0 * ⋯ * Q (k - 1)`. -/
theorem eq_conjTranspose_mul_mul (h : IsShiftedQRIteration A s B Q R) (k : ℕ) :
    B k = (accumulatedQ Q k)ᴴ * A * accumulatedQ Q k :=
  h.zero ▸ eq_star_mul_mul_of_succ_eq_star_mul_mul h.succ_eq_conjTranspose_mul_mul k

/-- All iterates of a shifted QR iteration started at a Hermitian matrix are Hermitian. -/
theorem isHermitian (h : IsShiftedQRIteration A s B Q R) (hA : A.IsHermitian) (k : ℕ) :
    (B k).IsHermitian := by
  rw [h.eq_conjTranspose_mul_mul]
  exact isHermitian_conjTranspose_mul_mul _ hA

/-- The accumulated factors of a shifted QR iteration are a QR factorization of the product of
the shifted matrices: `(A - s (k - 1) • 1) * ⋯ * (A - s 0 • 1) = P k * U k` for
`P k = Q 0 * ⋯ * Q (k - 1)` and `U k = R (k - 1) * ⋯ * R 0`. -/
theorem accumulatedR_sub_smul_one_eq_mul (h : IsShiftedQRIteration A s B Q R) (k : ℕ) :
    accumulatedR (fun j ↦ A - s j • 1) k = accumulatedQ Q k * accumulatedR R k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hP : (A - s k • 1) * accumulatedQ Q k = accumulatedQ Q k * (B k - s k • 1) := by
      simp [Matrix.sub_mul, Matrix.mul_sub, h.mul_accumulatedQ]
    rw [accumulatedR_succ, ih, ← mul_assoc, hP, h.sub_smul_one_eq_mul]
    simp [mul_assoc]

end IsShiftedQRIteration

end Shifted

/-- The accumulated triangular factor `R (k - 1) * ⋯ * R 0` of a shifted QR iteration is upper
triangular. -/
theorem IsShiftedQRIteration.isUpperTriangular_accumulatedR [LinearOrder n] [CommRing α]
    [StarRing α] {A : Matrix n n α} {s : ℕ → α} {B Q R : ℕ → Matrix n n α}
    (h : IsShiftedQRIteration A s B Q R) (k : ℕ) : (accumulatedR R k).IsUpperTriangular :=
  accumulatedR_mem (s := blockTriangularSubsemiring α id) fun j _ ↦ h.isUpperTriangular j

end TauCeti
