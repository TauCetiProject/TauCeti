/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Ring.Int.Units
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.DetailedBalance
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Diagonal matrices: products with matrix units, and commutation

This file records generic identities about diagonal matrices. Multiplying a rectangular matrix
unit on one or both sides by diagonal matrices of the corresponding row and column sizes rescales
its one nonzero entry. And a matrix commuting with a diagonal matrix has no entry away from the
diagonal wherever that diagonal matrix separates two coordinates, so a matrix commuting with a
diagonal matrix of pairwise distinct entries is itself diagonal. More generally, a possibly
rectangular matrix `g` with `g * diagonal t = diagonal t' * g` has `g i j = 0` wherever
`t' i ≠ t j`; and when `g` is square with nonzero determinant, some permutation `e` has
`t' (e j) = t j` for every `j`. Combined with `Matrix.mul_eq_mul_iff_of_inv_mul_mul_eq`, this says
that if `E⁻¹ B E = diagonal t` and `E'⁻¹ B' E' = diagonal t'`, the matrices `P` with `P B = B' P`
are those for which `E'⁻¹ P E` has this vanishing pattern.

The products with matrix units and the vanishing test need no unit or associative multiplication
in the entries: the former hold over a `NonUnitalNonAssocSemiring`, and the vanishing test adds
commutativity and cancellation by nonzero elements, which is what forces the off-diagonal entries
to vanish. Its converse, that a matrix vanishing wherever the diagonal matrices separate two
coordinates semiconjugates them, needs only commutativity. The permutation matching needs a
commutative ring, for the determinant. Over any ring in which two is a non-zero-divisor, the
matrices commuting with `diag(1, -1, …, -1)` are described explicitly as well.

For linear maps between based modules, the coordinate matrix is diagonal exactly when each source
basis vector maps to the corresponding scalar multiple of the target basis vector.

## Main results

* `Matrix.dvd_diagonal_apply`: a scalar divides the entries of a diagonal matrix
  whose diagonal contains it.
* `Matrix.isDiag_fin_two_iff`: a `2 × 2` matrix is diagonal exactly when its two off-diagonal
  entries vanish.
* `Matrix.IsDiag.eq_zero_of_isNilpotent`: over a reduced semiring, a nilpotent diagonal matrix is
  zero.
* `Matrix.vecMul_diagonal_vec2`: a row vector times `diag(a, b)` scales its two coordinates by
  `a` and `b`.
* `Matrix.map_diagonal_mulSingle`: mapping `diag(1, …, a, …, 1)` entrywise by a function preserving
  `0` and `1` produces `diag(1, …, f a, …, 1)`.
* `Matrix.mul_mul_le_mul_diagonal_mul_apply`: an entry of `L * diagonal d * U` is at least each
  term of the sum defining it, for nonnegative factors.
* `Matrix.diagonalMapAlgHom`: diagonal matrices over an `R`-algebra with entries coming from `R`,
  as a homomorphism of algebras; it is injective if the scalars act faithfully.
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
* `TauCeti.isUnit_of_star_mul_map_mul_eq_diagonal`,
  `TauCeti.isHermitian_of_star_mul_map_mul_eq_diagonal`: a matrix `J` over a field with
  `X* J X = diag(s)` over a nontrivial commutative ring is invertible, and hermitian when the map
  commutes with `star`. The hermitian statement is the case `D = diag(s)` of
  `TauCeti.isHermitian_of_star_mul_map_mul_eq` in `TauCeti.LinearAlgebra.Matrix.ConjTranspose`.
* `TauCeti.diagonal_vec2_one_mul_mul_diagonal_vec2_one_inv`: conjugating a `2 × 2` matrix by
  `diag(1, c⁻¹)` multiplies its upper right entry by `c⁻¹` and its lower left entry by `c`.
* `Matrix.range_mulVecLin_mul_diagonal_mul`: for `V` invertible, the image of `U * diagonal d * V`
  is spanned by the columns of `U` scaled by `d`; `U` may be rectangular and singular.
* `Matrix.inv_diagonal_of_ne_zero`: over a field, `(diagonal v)⁻¹ = diagonal v⁻¹` when every
  `v i` is nonzero.
* `Matrix.isUnit_det_diagonal_iff`: the determinant of `diagonal v` is a unit exactly when every
  `v i` is a unit.
* `Matrix.inv_inv_diagonal_mul`: `((diagonal v)⁻¹ * A)⁻¹ = A⁻¹ * diagonal v` when every `v i` is
  a unit.
* `Matrix.isSymm_inv_diagonal_mul`: over a commutative ring, if `A i j * κ j = A j i * κ i` for
  `i ≠ j`, then `(diagonal κ)⁻¹ * A` is symmetric.
* `Matrix.sum_inv_diagonal_mul_transpose_mul`: over a field, row `i` of `D⁻¹ Qᵀ D` for
  `D = diagonal p` sums to `(p ᵥ* Q) i / p i` if `p i = 0` or all entries of `p` are nonzero.
* `TauCeti.apply_eq_zero_of_mul_diagonal_eq_diagonal_mul`,
  `TauCeti.mul_diagonal_eq_diagonal_mul_of_apply_eq_zero`,
  `TauCeti.mul_diagonal_eq_diagonal_mul_iff`: a possibly rectangular `g` satisfies
  `g * diagonal t = diagonal t' * g` exactly when `g i j = 0` wherever `t' i ≠ t j`.
* `TauCeti.exists_perm_apply_eq_of_mul_diagonal_eq_diagonal_mul`: a square `g` with nonzero
  determinant and `g * diagonal t = diagonal t' * g` matches `t` with `t'` by a permutation.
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
* `Matrix.diagonal_ite_one_zero_apply`, `Matrix.diagonal_ite_one_zero_mulVec_single`,
  `Matrix.star_diagonal_ite_one_zero`, `Matrix.diagonal_ite_eq_mul_diagonal_ite_eq`,
  `Matrix.diagonal_ite_one_zero_eq_indicator`, `Matrix.sum_diagonal_ite_eq`, and
  `Matrix.noncommProd_diagonal_ite_one_zero`: basic entry, action, star, orthogonality, indicator
  conversion, resolution-of-identity, and product identities for `0`/`1` diagonal predicate and
  level-set projectors.
-/

public section

namespace Matrix

/-- A scalar divides every entry of a diagonal matrix whose diagonal contains it. -/
@[simp]
theorem dvd_diagonal_apply {ι α : Type*} [DecidableEq ι] [MonoidWithZero α]
    (d : ι → α) (i j : ι) : d j ∣ diagonal d i j := by
  by_cases hij : i = j <;> simp [diagonal, hij]

/-- If row `i` of `L`, the vector `d` and column `j` of `U` are nonnegative, then the entry `(i, j)`
of `L * diagonal d * U` is at least each of the terms `L i k * d k * U k j` whose sum it is. -/
theorem mul_mul_le_mul_diagonal_mul_apply {l m o R : Type*} [Fintype m] [DecidableEq m]
    [Semiring R] [PartialOrder R] [IsOrderedRing R] {L : Matrix l m R} {d : m → R}
    {U : Matrix m o R} {i : l} {j : o} (hL : ∀ k, 0 ≤ L i k) (hd : ∀ k, 0 ≤ d k)
    (hU : ∀ k, 0 ≤ U k j) (k : m) : L i k * d k * U k j ≤ (L * diagonal d * U) i j := by
  rw [Matrix.mul_apply]
  simp only [mul_diagonal]
  exact Finset.single_le_sum (f := fun k ↦ L i k * d k * U k j)
    (fun k _ ↦ mul_nonneg (mul_nonneg (hL k) (hd k)) (hU k)) (Finset.mem_univ k)

/-- A `2 × 2` matrix is diagonal exactly when its two off-diagonal entries vanish. -/
theorem isDiag_fin_two_iff {α : Type*} [Zero α] {A : Matrix (Fin 2) (Fin 2) α} :
    A.IsDiag ↔ A 0 1 = 0 ∧ A 1 0 = 0 := by
  refine ⟨fun h ↦ ⟨h (by decide), h (by decide)⟩, fun h i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- Over a reduced semiring, the only nilpotent diagonal matrix is zero. -/
theorem IsDiag.eq_zero_of_isNilpotent {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    [IsReduced R] {A : Matrix n n R} (hA : A.IsDiag) (h : IsNilpotent A) : A = 0 := by
  rw [← hA.diagonal_diag] at h ⊢
  rw [← diagonalRingHom_apply, IsNilpotent.map_iff diagonal_injective] at h
  rw [h.eq_zero, diagonal_zero']

/-- A row vector times the diagonal matrix `diag(a, b)` has coordinates `v 0 * a` and `v 1 * b`. -/
theorem vecMul_diagonal_vec2 {α : Type*} [NonUnitalNonAssocSemiring α] (v : Fin 2 → α)
    (a b : α) : v ᵥ* diagonal ![a, b] = ![v 0 * a, v 1 * b] := by
  ext i
  fin_cases i <;> simp [vecMul_diagonal]

section

variable {m K : Type*} [Fintype m] [DecidableEq m] [DivisionSemiring K]

/-- Diagonal powers of nonzero entries cancel against the opposite powers. -/
theorem diagonal_zpow_mul_diagonal_zpow_neg (f : m → K) (μ : m → ℤ) (h : ∀ i, f i ≠ 0) :
    diagonal (fun i ↦ f i ^ μ i) * diagonal (fun i ↦ f i ^ (-μ i)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  simpa only [neg_neg] using _root_.zpow_neg_mul_zpow_self (-μ i) (h i)

/-- The same cancellation with the negative powers on the left. -/
theorem diagonal_zpow_neg_mul_diagonal_zpow (f : m → K) (μ : m → ℤ) (h : ∀ i, f i ≠ 0) :
    diagonal (fun i ↦ f i ^ (-μ i)) * diagonal (fun i ↦ f i ^ μ i) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact _root_.zpow_neg_mul_zpow_self _ (h i)

/-- Solve an intertwining identity by right multiplication by the inverse diagonal. -/
theorem eq_diagonal_zpow_mul_mul_diagonal_zpow_neg {μ : m → ℤ}
    {f : m → K} (hf : ∀ i, f i ≠ 0) {H F : Matrix m m K}
    (h : diagonal (fun i ↦ f i ^ μ i) * H = F * diagonal (fun i ↦ f i ^ μ i)) :
    F = diagonal (fun i ↦ f i ^ μ i) * H * diagonal (fun i ↦ f i ^ (-μ i)) := by
  rw [h, Matrix.mul_assoc, diagonal_zpow_mul_diagonal_zpow_neg _ _ hf, Matrix.mul_one]

end

/-- Mapping a matrix `diag(1, …, a, …, 1)` entrywise by a function preserving `0` and `1` produces
`diag(1, …, f a, …, 1)`. -/
theorem map_diagonal_mulSingle {ι α β : Type*} [DecidableEq ι] [Zero α] [One α] [Zero β] [One β]
    {f : α → β} (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) (i : ι) (a : α) :
    (diagonal (Pi.mulSingle i a)).map f = diagonal (Pi.mulSingle i (f a)) := by
  rw [diagonal_map hf₀]
  congr 1
  ext j
  exact Pi.apply_mulSingle (fun _ ↦ f) (fun _ ↦ hf₁) i a j

section DiagonalMap

variable (R A n : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [Fintype n] [DecidableEq n]

/-- Diagonal matrices over an `R`-algebra `A` with entries coming from `R`, as a homomorphism of
`R`-algebras. For `A = R` this is `Matrix.diagonalAlgHom`. -/
def diagonalMapAlgHom : (n → R) →ₐ[R] Matrix n n A :=
  (diagonalAlgHom R).comp ((Algebra.ofId R A).compLeft n)

variable {R n} in
/-- The homomorphism `Matrix.diagonalMapAlgHom` sends `d` to the diagonal matrix with entries
`algebraMap R A (d i)`. -/
@[simp]
theorem diagonalMapAlgHom_apply (d : n → R) :
    diagonalMapAlgHom R A n d = diagonal fun i ↦ algebraMap R A (d i) := by
  simp [diagonalMapAlgHom, Algebra.ofId_apply]

/-- A diagonal matrix with entries `algebraMap R A (d i)` determines `d` if the scalars act
faithfully on `A`. -/
theorem diagonalMapAlgHom_injective [FaithfulSMul R A] :
    Function.Injective (diagonalMapAlgHom R A n) := fun d d' h ↦ by
  rw [diagonalMapAlgHom_apply, diagonalMapAlgHom_apply] at h
  exact funext fun i ↦
    FaithfulSMul.algebraMap_injective R A (congrFun (diagonal_injective h) i)

end DiagonalMap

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

/-- **A matrix pulled back to a sign matrix is invertible.** If `X* J X = diag(s)` over `R` for a
square matrix `J` over a field `K`, a ring homomorphism `f : K → R` to a nontrivial commutative
ring and a sign vector `s`, then `J` is invertible. -/
theorem isUnit_of_star_mul_map_mul_eq_diagonal {K R : Type*} [Field K] [CommRing R] [StarRing R]
    [Nontrivial R] (f : K →+* R) {J : Matrix m m K} {X : Matrix m m R} (s : m → ℤˣ)
    (h : star X * J.map f * X = diagonal fun i ↦ ((s i : ℤ) : R)) : IsUnit J := by
  have hu := isUnit_diagonal_intCast_units (R := R) s
  rw [← h, isUnit_iff_isUnit_det, det_mul, det_mul] at hu
  exact (Matrix.isUnit_map_iff f J).1
    ((isUnit_iff_isUnit_det _).2 (IsUnit.mul_iff.1 (IsUnit.mul_iff.1 hu).1).2)

/-- **A matrix pulled back to a sign matrix is hermitian.** If `X* J X = diag(s)` over `R` for a
square matrix `J` over a star field `K`, a ring homomorphism `f : K → R` to a nontrivial
commutative star ring that commutes with `star`, and a sign vector `s`, then `J` is hermitian. -/
theorem isHermitian_of_star_mul_map_mul_eq_diagonal {K R : Type*} [Field K] [StarRing K]
    [CommRing R] [StarRing R] [Nontrivial R] (f : K →+* R) (hf : ∀ k, f (star k) = star (f k))
    {J : Matrix m m K} {X : Matrix m m R} (s : m → ℤˣ)
    (h : star X * J.map f * X = diagonal fun i ↦ ((s i : ℤ) : R)) : J.IsHermitian :=
  isHermitian_of_star_mul_map_mul_eq f hf
    (isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ star_intCast _))
    (isUnit_diagonal_intCast_units s) h

/-- Conjugating a `2 × 2` matrix by `diag(1, c⁻¹)` multiplies its upper right entry by `c⁻¹` and
its lower left entry by `c`. -/
theorem diagonal_vec2_one_mul_mul_diagonal_vec2_one_inv {K : Type*} [Semifield K] {c : K}
    (hc : c ≠ 0) (M : Matrix (Fin 2) (Fin 2) K) :
    diagonal ![1, c] * M * diagonal ![1, c⁻¹] = !![M 0 0, M 0 1 * c⁻¹; c * M 1 0, M 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal_mul, mul_diagonal, mul_right_comm _ _ c⁻¹, hc]

section Commute

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {k : Type*} [NonUnitalNonAssocCommSemiring k]

/-- A matrix `g` whose `(i, j)` entry vanishes whenever `t' i ≠ t j` satisfies
`g * diagonal t = diagonal t' * g`. The matrix `g` may be rectangular. -/
theorem mul_diagonal_eq_diagonal_mul_of_apply_eq_zero {t : ι → k} {t' : κ → k}
    {g : Matrix κ ι k} (hg : ∀ i j, t' i ≠ t j → g i j = 0) :
    g * diagonal t = diagonal t' * g := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : t' i = t j
  · rw [hij, mul_comm]
  · rw [hg i j hij, mul_zero, zero_mul]

/-- A matrix whose `(i, j)` entry vanishes whenever the diagonal matrix `diagonal t` separates the
coordinates `i` and `j` commutes with `diagonal t`. -/
theorem commute_diagonal_of_apply_eq_zero {t : ι → k} {g : Matrix ι ι k}
    (hg : ∀ i j, t i ≠ t j → g i j = 0) : Commute (Matrix.diagonal t) g :=
  (mul_diagonal_eq_diagonal_mul_of_apply_eq_zero hg).symm

variable [IsLeftCancelMulZero k]

/-- If `g * diagonal t = diagonal t' * g`, then the `(i, j)` entry of `g` vanishes whenever
`t' i ≠ t j`. The matrix `g` may be rectangular. -/
theorem apply_eq_zero_of_mul_diagonal_eq_diagonal_mul {t : ι → k} {t' : κ → k}
    {g : Matrix κ ι k} (hg : g * diagonal t = diagonal t' * g) {i : κ} {j : ι}
    (hij : t' i ≠ t j) : g i j = 0 := by
  have hentry := congr_fun₂ hg i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (t' i)] at hentry
  -- `hentry : g i j * t j = g i j * t' i`; cancelling a nonzero `g i j` would give `t j = t' i`.
  exact of_not_not fun h ↦ hij (mul_left_cancel₀ h hentry).symm

/-- A matrix `g` satisfies `g * diagonal t = diagonal t' * g` exactly when its `(i, j)` entry
vanishes wherever `t' i ≠ t j`. The matrix `g` may be rectangular. -/
theorem mul_diagonal_eq_diagonal_mul_iff {t : ι → k} {t' : κ → k} {g : Matrix κ ι k} :
    g * diagonal t = diagonal t' * g ↔ ∀ i j, t' i ≠ t j → g i j = 0 :=
  ⟨fun hg _ _ ↦ apply_eq_zero_of_mul_diagonal_eq_diagonal_mul hg,
    mul_diagonal_eq_diagonal_mul_of_apply_eq_zero⟩

/-- A matrix commuting with a diagonal matrix has vanishing `(i, j)` entry whenever the diagonal
matrix separates the coordinates `i` and `j`. -/
theorem apply_eq_zero_of_commute_diagonal {t : ι → k} {g : Matrix ι ι k}
    (hg : Commute (Matrix.diagonal t) g) {i j : ι} (hij : t i ≠ t j) : g i j = 0 :=
  apply_eq_zero_of_mul_diagonal_eq_diagonal_mul hg.eq.symm hij

/-- **A matrix commuting with a diagonal matrix of pairwise distinct entries is diagonal.** -/
theorem isDiag_of_commute_diagonal {t : ι → k} (ht : Function.Injective t)
    {g : Matrix ι ι k} (hg : Commute (Matrix.diagonal t) g) : g.IsDiag :=
  fun _ _ hij => apply_eq_zero_of_commute_diagonal hg (ht.ne hij)

/-- A matrix commutes with a diagonal matrix exactly when its `(i, j)` entry vanishes wherever
that diagonal matrix separates the coordinates `i` and `j`. -/
theorem commute_diagonal_iff {t : ι → k} {g : Matrix ι ι k} :
    Commute (Matrix.diagonal t) g ↔ ∀ i j, t i ≠ t j → g i j = 0 :=
  (commute_iff_eq _ _).trans (eq_comm.trans mul_diagonal_eq_diagonal_mul_iff)

/-- **Matching diagonal entries.** If a square matrix `g` with nonzero determinant satisfies
`g * diagonal t = diagonal t' * g`, then `t` and `t'` agree up to a permutation: some permutation
`e` has `t' (e j) = t j` for every `j`. -/
theorem exists_perm_apply_eq_of_mul_diagonal_eq_diagonal_mul {R : Type*} [CommRing R]
    [IsLeftCancelMulZero R] {t t' : ι → R} {g : Matrix ι ι R} (hdet : g.det ≠ 0)
    (hg : g * diagonal t = diagonal t' * g) : ∃ e : Equiv.Perm ι, ∀ j, t' (e j) = t j := by
  obtain ⟨e, he⟩ := Matrix.exists_perm_forall_ne_zero_of_det_ne_zero hdet
  exact ⟨e, fun j ↦ of_not_not fun h ↦ he j (apply_eq_zero_of_mul_diagonal_eq_diagonal_mul hg h)⟩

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

/-- If the columns of `b` are eigenvectors of an invertible matrix, its inverse is diagonal
in that basis with reciprocal diagonal entries. -/
theorem toMatrix_mulVecLin_inv_eq_diagonal {K ι κ : Type*} [Semifield K] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (b : Module.Basis κ K (ι → K))
    {s : (Matrix ι ι K)ˣ} {d : κ → K}
    (he : ∀ i, (s : Matrix ι ι K) *ᵥ b i = d i • b i) :
    LinearMap.toMatrix b b (↑s⁻¹ : Matrix ι ι K).mulVecLin = Matrix.diagonal d⁻¹ := by
  rw [b.toMatrix_eq_diagonal_iff]
  intro i
  rw [Matrix.mulVecLin_apply, Pi.inv_apply]
  have h : d i • ((↑s⁻¹ : Matrix ι ι K) *ᵥ b i) = b i := by
    rw [← Matrix.mulVec_smul, ← he i, Matrix.GeneralLinearGroup.inv_mulVec_mulVec]
  have hd := Matrix.GeneralLinearGroup.ne_zero_of_mulVec_eq_smul (b.ne_zero i) (he i)
  exact ((inv_smul_eq_iff₀ hd).mpr h.symm).symm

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

/-- The determinant of a diagonal matrix is a unit exactly when every diagonal entry is a unit. -/
theorem isUnit_det_diagonal_iff {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {v : n → R} : IsUnit (diagonal v).det ↔ ∀ i, IsUnit (v i) := by
  rw [← isUnit_iff_isUnit_det, isUnit_diagonal, Pi.isUnit_iff]

/-- For any square matrix `A` and diagonal matrix `diagonal v` whose diagonal entries are units,
`((diagonal v)⁻¹ * A)⁻¹ = A⁻¹ * diagonal v`. -/
theorem inv_inv_diagonal_mul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {v : n → R} (hv : ∀ i, IsUnit (v i)) (A : Matrix n n R) :
    ((diagonal v)⁻¹ * A)⁻¹ = A⁻¹ * diagonal v := by
  rw [mul_inv_rev, nonsing_inv_nonsing_inv _ (isUnit_det_diagonal_iff.2 hv)]

/-- Over a commutative ring, if `A i j * κ j = A j i * κ i` for all `i ≠ j`, then
`(diagonal κ)⁻¹ * A` is symmetric (when `κ` is not a unit, `(diagonal κ)⁻¹ = 0`). -/
theorem isSymm_inv_diagonal_mul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} {κ : n → R} (hsymm : ∀ i j, i ≠ j → A i j * κ j = A j i * κ i) :
    ((diagonal κ)⁻¹ * A).IsSymm := by
  rw [inv_diagonal]
  by_cases hκ : IsUnit κ
  · rw [Ring.inverse_of_isUnit hκ]
    refine hasDetailedBalance_iff_isSymm_diagonal_mul.1 <| hasDetailedBalance_iff.2 fun i j ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · rw [hκ.val_inv_apply i, hκ.val_inv_apply j]
      exact (Units.inv_mul_eq_inv_mul_iff (A i j) (A j i) (hκ.apply i).unit (hκ.apply j).unit).2
        (by rw [IsUnit.unit_spec, IsUnit.unit_spec]; exact hsymm i j hij)
  · rw [Ring.inverse_non_unit _ hκ, Pi.zero_def, diagonal_zero, zero_mul]
    exact isSymm_zero

/-- For `D = diagonal p` with all diagonal entries nonzero, row `i` of `D⁻¹ Qᵀ D` sums to
`(p ᵥ* Q) i / p i`. If `p i = 0`, both sides vanish regardless of the other entries. -/
theorem sum_inv_diagonal_mul_transpose_mul {S R : Type*} [Fintype S] [DecidableEq S] [Field R]
    (Q : Matrix S S R) {p : S → R} (i : S) (hp : p i ≠ 0 → ∀ j, p j ≠ 0) :
    ∑ j, ((diagonal p)⁻¹ * Qᵀ * diagonal p) i j = (p ᵥ* Q) i / p i := by
  by_cases hi : p i = 0
  · have h : ¬ IsUnit (diagonal p).det := fun hu ↦
      (isUnit_det_diagonal_iff.mp hu i).ne_zero hi
    simp [nonsing_inv_apply_not_isUnit _ h, hi]
  rw [inv_diagonal_of_ne_zero (hp hi), Matrix.mul_assoc]
  simp only [diagonal_mul, mul_diagonal, transpose_apply, Pi.inv_apply, ← Finset.mul_sum,
    vecMul_apply_eq_sum, div_eq_inv_mul, mul_comm (Q _ _)]

/-- For invertible `V`, the image of `U * diagonal d * V` is spanned by the columns of `U`
scaled by the entries of `d`. The matrix `U` may be rectangular and singular.
Adapted from Tau Ceti PR #50400 by sqrt-of-2, which carried out this range calculation inline
for the relative Smith factorization. -/
theorem range_mulVecLin_mul_diagonal_mul {R m n : Type*} [CommSemiring R] [Fintype n]
    [DecidableEq n] (U : Matrix m n R) (V : GL n R) (d : n → R) :
    (U * diagonal d * (V : Matrix n n R)).mulVecLin.range =
      Submodule.span R (Set.range fun j ↦ d j • U.col j) := by
  have hV : Function.Surjective (V : Matrix n n R).mulVec := fun w ↦
    ⟨(↑V⁻¹ : Matrix n n R) *ᵥ w, by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
  rw [mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hV),
    range_mulVecLin]
  congr 2
  funext j i
  simp only [col_apply, mul_diagonal, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Entry formula for the diagonal `0`/`1` projector defined by a decidable predicate `p`. -/
theorem diagonal_ite_one_zero_apply {m R : Type*} [Zero R] [One R] [DecidableEq m]
    (p : m → Prop) [DecidablePred p] (x y : m) :
    (diagonal fun z => if p z then (1 : R) else 0) x y = if x = y ∧ p x then 1 else 0 := by
  by_cases hxy : x = y <;> simp [hxy]

/-- Action of a diagonal `0`/`1` projector on a standard basis vector `Pi.single z 1`. -/
theorem diagonal_ite_one_zero_mulVec_single {m R : Type*} [Fintype m] [NonAssocSemiring R]
    [DecidableEq m] (p : m → Prop) [DecidablePred p] (z : m) :
    (diagonal fun x => if p x then (1 : R) else 0) *ᵥ Pi.single z 1 =
      if p z then Pi.single z 1 else 0 := by
  rw [diagonal_mulVec_single, mul_one]
  split_ifs <;> simp

/-- Every diagonal `0`/`1` projector is self-adjoint. -/
theorem star_diagonal_ite_one_zero {m R : Type*} [NonAssocSemiring R] [StarRing R]
    [DecidableEq m] (p : m → Prop) [DecidablePred p] :
    star (diagonal fun z => if p z then (1 : R) else 0) =
      diagonal fun z => if p z then 1 else 0 := by
  rw [star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1; ext z
  by_cases hz : p z <;> simp [hz]

/-- Orthogonality and idempotence of diagonal level-set projectors of a function `f : m → α`. -/
theorem diagonal_ite_eq_mul_diagonal_ite_eq {m α R : Type*} [Fintype m] [NonAssocSemiring R]
    [DecidableEq m] [DecidableEq α] (f : m → α) (h k : α) :
    (diagonal fun z => if f z = h then (1 : R) else 0) *
      (diagonal fun z => if f z = k then (1 : R) else 0) =
      if h = k then diagonal fun z => if f z = h then 1 else 0 else 0 := by
  split_ifs with hk
  · subst hk
    rw [diagonal_mul_diagonal]
    congr 1; ext x
    by_cases h1 : f x = h <;> simp [h1]
  · ext x y
    simp only [diagonal_mul_diagonal, diagonal_apply]
    split_ifs <;> simp_all

/-- A diagonal `0`/`1` projector defined by a decidable predicate `p` equals the indicator
diagonal of `{z | p z}`. -/
theorem diagonal_ite_one_zero_eq_indicator {m R : Type*} [Zero R] [One R] [DecidableEq m]
    (p : m → Prop) [DecidablePred p] :
    (diagonal fun z => if p z then (1 : R) else 0) =
      diagonal ({z | p z}.indicator (1 : m → R)) := by
  congr 1; ext z
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]

/-- The diagonal level-set projectors of a function `f : m → α` into a finite type resolve the
identity. -/
@[simp]
theorem sum_diagonal_ite_eq {m α R : Type*} [AddCommMonoid R] [One R] [DecidableEq m] [Fintype α]
    [DecidableEq α] (f : m → α) :
    ∑ h : α, (diagonal fun z => if f z = h then (1 : R) else 0) = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply, one_apply_ne hxy, hxy]

/-- The unordered product over a finset `s` of diagonal `0`/`1` projectors for predicates `p i`
equals the diagonal `0`/`1` projector for `∀ i ∈ s, p i`. -/
theorem noncommProd_diagonal_ite_one_zero {ι m R : Type*} [Fintype m] [DecidableEq m]
    [Semiring R] (s : Finset ι) (p : ι → m → Prop) [∀ i, DecidablePred (p i)] (comm) :
    s.noncommProd (fun i => diagonal fun z => if p i z then (1 : R) else 0) comm =
      diagonal fun z => if ∀ i ∈ s, p i z then 1 else 0 := by
  induction s using Finset.cons_induction with
  | empty =>
    simp [← diagonal_one]
  | cons a s ha ih =>
    rw [Finset.noncommProd_cons, ih, diagonal_mul_diagonal]
    congr 1; ext z
    by_cases ha' : p a z <;> by_cases hs' : ∀ i ∈ s, p i z <;> simp [ha', hs']

end Matrix
