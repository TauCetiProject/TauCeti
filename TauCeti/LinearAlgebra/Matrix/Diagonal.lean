/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Ring.Int.Units
import TauCeti.Algebra.BigOperators.Finset.Pairs

/-!
# Diagonal matrices: products with matrix units, and commutation

This file records generic identities about diagonal matrices. Multiplying a rectangular matrix
unit on one or both sides by diagonal matrices of the corresponding row and column sizes rescales
its one nonzero entry. And a matrix commuting with a diagonal matrix has no entry away from the
diagonal wherever that diagonal matrix separates two coordinates, so a matrix commuting with a
diagonal matrix of pairwise distinct entries is itself diagonal.

Neither statement needs a unit or an associative multiplication in the entries: the first holds
over a `NonUnitalNonAssocSemiring`, and the second adds commutativity and cancellation by nonzero
elements, which is what forces the off-diagonal entries to vanish. Its converse, that a matrix
vanishing wherever the diagonal matrix separates two coordinates commutes with it, needs only
commutativity. Over any ring in which two is a non-zero-divisor, the matrices commuting with
`diag(1, -1, …, -1)` are described explicitly as well.

For linear maps between based modules, the coordinate matrix is diagonal exactly when each source
basis vector maps to the corresponding scalar multiple of the target basis vector.

The diagonal projection off a finset — entry `0` at the indices in the finset and `1` at the
others — is the diagonal matrix that zeroes the corresponding coordinates.

## Main results

* `Matrix.dvd_diagonal_apply`: a scalar divides the entries of a diagonal matrix
  whose diagonal contains it.
* `Matrix.vecMul_diagonal_vec2`: a row vector times `diag(a, b)` scales its two coordinates by
  `a` and `b`.
* `TauCeti.diagonal_mul_single_mul_diagonal`: multiplying `Eᵢⱼ(c)` on the left and right by
  diagonal matrices rescales its entry by the corresponding diagonal coefficients.
* `TauCeti.diagonal_mul_single`, `TauCeti.single_mul_diagonal`: multiplying `Eᵢⱼ(c)` on one side
  by a diagonal matrix rescales its entry by the diagonal coefficient of its row or column.
* `TauCeti.isUnit_diagonal_iff`: a diagonal matrix over a possibly noncommutative semiring is a
  unit exactly when its diagonal is.
* `TauCeti.isUnit_diagonal_snoc_one_iff`: `diagonal (1, …, 1, x)` is a unit exactly when `x` is.
* `TauCeti.isUnit_diagonal_intCast_units`: the diagonal matrix `diag(s)` of a sign vector
  `s : n → ℤˣ` is a unit over any ring.
* `TauCeti.diagonal_intCast_units_mul_self`: the diagonal sign matrix
  `J = diagonal (fun i ↦ (ε i : R))` satisfies `J * J = 1`.
* `TauCeti.diagonal_vec2_one_mul_mul_diagonal_vec2_one_inv`: conjugating a `2 × 2` matrix by
  `diag(1, c⁻¹)` multiplies its upper right entry by `c⁻¹` and its lower left entry by `c`.
* `Matrix.inv_diagonal_of_ne_zero`: over a field, `(diagonal v)⁻¹ = diagonal v⁻¹` when every
  `v i` is nonzero.
* `TauCeti.apply_eq_zero_of_commute_diagonal`: a matrix commuting with a diagonal matrix has
  vanishing `(i, j)` entry wherever that diagonal matrix separates `i` from `j`.
* `TauCeti.commute_diagonal_of_apply_eq_zero`: conversely, a matrix vanishing wherever a diagonal
  matrix separates `i` from `j` commutes with it, over any commutative semiring;
  `TauCeti.commute_diagonal_iff` combines the two directions.
* `TauCeti.isDiag_of_commute_diagonal`: a matrix commuting with a diagonal matrix of pairwise
  distinct entries is itself diagonal.
* `TauCeti.commute_diagonal_cons_one_neg_one_iff`: when two is a non-zero-divisor, the matrices
  commuting with `diag(1, -1, …, -1)` are those whose row and column `0` vanish off the corner.
* `Module.Basis.toMatrix_eq_diagonal_iff`: a linear map has a specified diagonal matrix in two
  bases exactly when it scales the corresponding basis vectors by the diagonal entries.
* `Matrix.prod_pow_mul_apply_mul`: scaling rows and columns of `M` by `s` multiplies an entry
  monomial `∏ q, M q.1 q.2 ^ n q` by `∏ i, s i ^ ∑ j, (n (i, j) + n (j, i))`.
* `Finset.projectionOff`: the diagonal matrix with entry `0` at the indices of a finset and
  `1` at the others.
-/

public section

namespace Matrix

/-- A scalar divides every entry of a diagonal matrix whose diagonal contains it. -/
@[simp]
theorem dvd_diagonal_apply {ι α : Type*} [DecidableEq ι] [MonoidWithZero α]
    (d : ι → α) (i j : ι) : d j ∣ diagonal d i j := by
  by_cases hij : i = j <;> simp [diagonal, hij]

/-- A row vector times the diagonal matrix `diag(a, b)` has coordinates `v 0 * a` and `v 1 * b`. -/
theorem vecMul_diagonal_vec2 {α : Type*} [NonUnitalNonAssocSemiring α] (v : Fin 2 → α)
    (a b : α) : v ᵥ* diagonal ![a, b] = ![v 0 * a, v 1 * b] := by
  ext i
  fin_cases i <;> simp [vecMul_diagonal]

end Matrix

open Matrix

namespace TauCeti

variable {m n : Type*} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable {A : Type*} [NonUnitalNonAssocSemiring A] {i : m} {j : n}

omit [Fintype n] in
/-- Multiplying a matrix unit on the left by a diagonal matrix rescales its nonzero entry by the
diagonal entry of its row. -/
@[simp]
theorem diagonal_mul_single (v : m → A) (c : A) :
    diagonal v * single i j c = single i j (v i * c) := by
  ext a b
  by_cases h : i = a <;> simp [Matrix.diagonal_mul, Matrix.single_apply, h]

omit [Fintype m] in
/-- Multiplying a matrix unit on the right by a diagonal matrix rescales its nonzero entry by the
diagonal entry of its column. -/
@[simp]
theorem single_mul_diagonal (w : n → A) (c : A) :
    single i j c * diagonal w = single i j (c * w j) := by
  ext a b
  by_cases h : j = b <;> simp [Matrix.mul_diagonal, Matrix.single_apply, h]

/-- Multiplying a matrix unit on the left and right by diagonal matrices rescales its nonzero
entry by the corresponding diagonal entries. -/
theorem diagonal_mul_single_mul_diagonal {v : m → A} {w : n → A} (c : A) :
    diagonal v * single i j c * diagonal w = single i j (v i * c * w j) := by
  rw [diagonal_mul_single, single_mul_diagonal]

/-- A diagonal matrix is a unit exactly when its family of diagonal entries is. Unlike Mathlib's
`Matrix.isUnit_diagonal`, the entries need not commute. -/
theorem isUnit_diagonal_iff {R : Type*} [Semiring R] {v : n → R} :
    IsUnit (diagonal v) ↔ IsUnit v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map (diagonalRingHom n R)⟩
  obtain ⟨M, h₁, h₂⟩ := isUnit_iff_exists.1 h
  refine isUnit_iff_exists.2 ⟨fun i ↦ M i i, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · simpa [diagonal_mul] using congr_fun₂ h₁ i i
  · simpa [mul_diagonal] using congr_fun₂ h₂ i i

/-- `diagonal (1, …, 1, x)` is a unit exactly when `x` is. -/
theorem isUnit_diagonal_snoc_one_iff {R : Type*} [Semiring R] {d : ℕ} (x : R) :
    IsUnit (diagonal (Fin.snoc (α := fun _ ↦ R) (1 : Fin d → R) x)) ↔ IsUnit x := by
  simp [isUnit_diagonal_iff, Pi.isUnit_iff, Fin.forall_fin_succ']

/-- **A diagonal matrix of signs is invertible**: for a sign vector `s : n → ℤˣ`, the diagonal
matrix `diag(s)` over any ring is invertible, as each `s i` is. -/
theorem isUnit_diagonal_intCast_units {R : Type*} [Ring R] (s : n → ℤˣ) :
    IsUnit (diagonal fun i ↦ ((s i : ℤ) : R)) :=
  isUnit_diagonal_iff.2 (Pi.isUnit_iff.2 fun i ↦ (s i).isUnit.map (Int.castRingHom R))

/-- The sign matrix `J = diagonal (fun i ↦ (ε i : R))` for `ε : n → ℤˣ` satisfies `J * J = 1`. -/
theorem diagonal_intCast_units_mul_self {R : Type*} [NonAssocRing R] (ε : n → ℤˣ) :
    diagonal (fun i ↦ (ε i : R)) * diagonal (fun i ↦ (ε i : R)) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  rw [← Int.cast_mul, Int.isUnit_mul_self (ε i).isUnit, Int.cast_one]

/-- Conjugating a `2 × 2` matrix by `diag(1, c⁻¹)` multiplies its upper right entry by `c⁻¹` and
its lower left entry by `c`. -/
theorem diagonal_vec2_one_mul_mul_diagonal_vec2_one_inv {K : Type*} [Semifield K] {c : K}
    (hc : c ≠ 0) (M : Matrix (Fin 2) (Fin 2) K) :
    diagonal ![1, c] * M * diagonal ![1, c⁻¹] = !![M 0 0, M 0 1 * c⁻¹; c * M 1 0, M 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal_mul, mul_diagonal, mul_right_comm _ _ c⁻¹, hc]

section Commute

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {k : Type*} [NonUnitalNonAssocCommSemiring k]

/-- A matrix whose `(i, j)` entry vanishes whenever the diagonal matrix `diagonal t` separates the
coordinates `i` and `j` commutes with `diagonal t`. -/
theorem commute_diagonal_of_apply_eq_zero {t : ι → k} {g : Matrix ι ι k}
    (hg : ∀ i j, t i ≠ t j → g i j = 0) : Commute (Matrix.diagonal t) g := by
  rw [commute_iff_eq]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hij : t i = t j
  · rw [hij, mul_comm]
  · rw [hg i j hij, mul_zero, zero_mul]

variable [IsLeftCancelMulZero k]

/-- A matrix commuting with a diagonal matrix has vanishing `(i, j)` entry whenever the diagonal
matrix separates the coordinates `i` and `j`. -/
theorem apply_eq_zero_of_commute_diagonal {t : ι → k} {g : Matrix ι ι k}
    (hg : Commute (Matrix.diagonal t) g) {i j : ι} (hij : t i ≠ t j) : g i j = 0 := by
  have hentry := congr_fun₂ hg.eq i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at hentry
  -- `hentry : g i j * t i = g i j * t j`; cancelling a nonzero `g i j` would give `t i = t j`.
  exact of_not_not fun h ↦ hij (mul_left_cancel₀ h hentry)

/-- **A matrix commuting with a diagonal matrix of pairwise distinct entries is diagonal.** -/
theorem isDiag_of_commute_diagonal {t : ι → k} (ht : Function.Injective t)
    {g : Matrix ι ι k} (hg : Commute (Matrix.diagonal t) g) : g.IsDiag :=
  fun _ _ hij => apply_eq_zero_of_commute_diagonal hg (ht.ne hij)

/-- A matrix commutes with a diagonal matrix exactly when its `(i, j)` entry vanishes wherever
that diagonal matrix separates the coordinates `i` and `j`. -/
theorem commute_diagonal_iff {t : ι → k} {g : Matrix ι ι k} :
    Commute (Matrix.diagonal t) g ↔ ∀ i j, t i ≠ t j → g i j = 0 :=
  ⟨fun hg _ _ ↦ apply_eq_zero_of_commute_diagonal hg, commute_diagonal_of_apply_eq_zero⟩

end Commute

section CommuteSigns

variable {R : Type*} [Ring R] {m : ℕ}

/-- **The matrices commuting with `diag(1, -1, …, -1)`.** When two is a non-zero-divisor, a square
matrix `A` of size `m + 1` commutes with the diagonal matrix `D` with entries `1, -1, …, -1`
exactly when the entries of its column `0` and of its row `0` vanish off the corner:
`(A D) i j = A i j D j j` and `(D A) i j = D i i A i j`, and `D i i - D j j` is `±2` when exactly
one of `i` and `j` is `0`, and `0` otherwise. -/
theorem commute_diagonal_cons_one_neg_one_iff (h2 : IsRegular (2 : R))
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) R} :
    Commute A (diagonal (Fin.cons 1 fun _ ↦ -1)) ↔
      (∀ i : Fin m, A i.succ 0 = 0) ∧ ∀ j : Fin m, A 0 j.succ = 0 := by
  -- `x = -x` forces `x = 0`, since `2 x = 2 · 0`.
  have hneg (x : R) : x = -x ↔ x = 0 := by
    refine ⟨fun h ↦ h2.left (show 2 * x = 2 * 0 by
      rw [mul_zero, two_mul]
      nth_rewrite 2 [h]
      exact add_neg_cancel x), fun h ↦ by simp [h]⟩
  have hneg' (x : R) : -x = x ↔ x = 0 := eq_comm.trans (hneg x)
  simp only [Commute, SemiconjBy, ← Matrix.ext_iff, mul_diagonal, diagonal_mul,
    Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, mul_one, one_mul, mul_neg, neg_mul,
    true_and, hneg, hneg', implies_true, and_true]
  exact and_comm

end CommuteSigns

end TauCeti

namespace Module.Basis

/-- A linear map has a specified diagonal matrix in two bases exactly when it scales the
corresponding basis vectors by the diagonal entries. -/
@[simp]
theorem toMatrix_eq_diagonal_iff
    {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (b' : Module.Basis ι R N) (f : M →ₗ[R] N) (c : ι → R) :
    LinearMap.toMatrix b b' f = Matrix.diagonal c ↔ ∀ i, f (b i) = c i • b' i := by
  rw [← (Matrix.toLin b b').injective.eq_iff, Matrix.toLin_toMatrix]
  refine ⟨fun h i ↦ ?_, fun hf ↦ b.ext fun i ↦ ?_⟩
  · simp [h, Matrix.toLin_self, Matrix.diagonal_apply]
  · simp [hf, Matrix.toLin_self, Matrix.diagonal_apply]

end Module.Basis

namespace Matrix

/-- Scaling rows and columns of `M` by `s` multiplies an entry monomial `∏ q, M q.1 q.2 ^ n q` by
`∏ i, s i ^ ∑ j, (n (i, j) + n (j, i))`. -/
theorem prod_pow_mul_apply_mul {ι R : Type*} [Fintype ι] [CommMonoid R]
    (M : Matrix ι ι R) (s : ι → R) (n : ι × ι → ℕ) :
    (∏ q : ι × ι, (s q.1 * M q.1 q.2 * s q.2) ^ n q) =
      (∏ i : ι, s i ^ ∑ j : ι, (n (i, j) + n (j, i))) *
        ∏ q : ι × ι, M q.1 q.2 ^ n q := by
  have hterm (q : ι × ι) :
      (s q.1 * M q.1 q.2 * s q.2) ^ n q =
        (s q.1 * s q.2) ^ n q * M q.1 q.2 ^ n q := by
    rw [mul_right_comm, mul_pow]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, ← Finset.univ_product_univ, Finset.prod_product_mul_pow]

/-- Over a field, the inverse of a diagonal matrix with nonzero diagonal entries is the diagonal
matrix of their inverses. Mathlib's `Matrix.inv_diagonal` states it through `Ring.inverse`. -/
theorem inv_diagonal_of_ne_zero {n K : Type*} [Fintype n] [DecidableEq n] [Field K] {v : n → K}
    (hv : ∀ i, v i ≠ 0) : (diagonal v)⁻¹ = diagonal v⁻¹ :=
  inv_eq_left_inv <| by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i ↦ inv_mul_cancel₀ (hv i))

end Matrix

namespace Finset

/-- The diagonal matrix with entry `0` at the indices in `t` and `1` at the
others: multiplying by it zeroes the coordinates in `t`.

Adapted from `New.projectionOff` in `src/Lib/Adelic/Reduction/FiniteVolume.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh), where
the projection is carried by an adelic frame; here it is the plain diagonal
matrix over any type with `0` and `1`. -/
def projectionOff {ι R : Type*} [DecidableEq ι] [Zero R] [One R] (t : Finset ι) :
    Matrix ι ι R :=
  Matrix.diagonal fun i ↦ if i ∈ t then 0 else 1

/-- The projection off `t` is the diagonal matrix with entry `0` at the indices
in `t` and `1` at the others. -/
theorem projectionOff_def {ι R : Type*} [DecidableEq ι] [Zero R] [One R] (t : Finset ι) :
    projectionOff t = Matrix.diagonal (fun i ↦ if i ∈ t then (0 : R) else 1) :=
  (rfl)

@[simp]
theorem projectionOff_apply {ι R : Type*} [DecidableEq ι] [Zero R] [One R]
    (t : Finset ι) (i j : ι) :
    (projectionOff t i j : R) = if i = j then (if i ∈ t then 0 else 1) else 0 := by
  simp [projectionOff, Matrix.diagonal_apply]

end Finset
