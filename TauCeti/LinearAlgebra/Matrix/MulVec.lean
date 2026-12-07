/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Algebra.Algebra.Basic
import TauCeti.Algebra.Group.Hom.Defs
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Matrix-vector multiplication

Multiplying a vector by a matrix twice is multiplying it by the square of the matrix, so a
square-zero matrix annihilates every vector in two steps. This is the form in which the nilpotence
of a root operator reaches the vector it acts on.

Over an ordered semiring, multiplication by an entrywise nonnegative matrix is monotone and
preserves nonnegativity, a dot product with a vector of entries at least `1` bounds each
coordinate of a nonnegative vector, and a matrix whose row `i` is strictly positive sends a nonzero
nonnegative vector to one whose coordinate `i` is strictly positive.

When row `i` of a matrix vanishes off the diagonal, coordinate `i` of a product with a vector only
sees coordinate `i` of that vector. In particular such a matrix maps the coordinate hyperplane
`{v | v i = 0}` into itself.

Subtracting a matrix from a constant diagonal matrix turns its eigenvector equation into a
homogeneous linear system, with no multiplicative identity needed. An eigenvector of a matrix is an
eigenvector of each of its powers, with the eigenvalue in any monoid of scalars whose action
commutes with multiplication of the entries. So when `X ^ m` is a scalar matrix `c • 1`, every
eigenvalue `ν` of `X` satisfies `ν ^ m = c`. If `A B = ζ • (B A)`, then `B` maps eigenvectors of
`A` to eigenvectors, multiplying the eigenvalue by `ζ`.

For a matrix `Q` and a multiplicative map `σ`, the pairing `(σ ∘ x) ⬝ᵥ (Q *ᵥ y)` scales by
`σ c * c` along a line. When `σ` is also additive, such as a ring endomorphism, this pairing is
the `σ`-sesquilinear form of `Q`.

Casting the entries of an integer matrix and of an integer vector into a ring commutes with both
matrix-vector and vector-matrix multiplication.

A matrix invariant under row and column reindexing sends vectors invariant under the column
permutation to vectors invariant under the row map.

A right null vector whose last coordinate is a unit lets the submatrix omitting the last column
reproduce every product `A *ᵥ x`.

A `2 × 2` matrix acts linearly on pairs `K × K` by `Matrix.toLinProd` via
`LinearEquiv.finTwoArrow`.

## Main definitions

* `Matrix.toLinProd`: the linear action of a `2 × 2` matrix on `K × K`.

## Main results

* `Matrix.mulVec_mulVec_eq_zero_of_sq_eq_zero`: a square-zero matrix annihilates every
  vector in two multiplications.
* `Matrix.forall_mem_of_mulVec_eq_smul`: recover coordinates in a subsemiring using a scaled
  left inverse with entries in that subsemiring.
* `Matrix.mulVec_apply_eq_mul_of_forall_ne_eq_zero`: if row `i` of `A` vanishes off the diagonal,
  then `(A *ᵥ v) i = A i i * v i`.
* `Matrix.mulVec_comp_of_submatrix_eq`: multiplying an `e₂`-invariant vector by an
  `(e₁, e₂)`-invariant matrix yields an `e₁`-invariant vector.
* `Matrix.diagonal_const_sub_mulVec_eq_zero_iff`: `(a - A) v = 0` for a constant diagonal `a`
  is the eigenvector equation `A v = a • v`.
* `Matrix.pow_mulVec_eq_pow_smul`: if `A v = μ • v`, then `A ^ k v = μ ^ k • v`.
* `Matrix.mulVec_pow_mulVec_of_mul_eq_smul_mul`: if `A B = ζ • (B A)` and `A v = μ • v`, then
  `A (B ^ m v) = (μ ζ ^ m) • B ^ m v`.
* `Matrix.pow_eq_of_pow_eq_smul_one_of_mulVec_eq_smul`: if `X ^ m = c • 1` and `X v = ν • v`
  with `v ≠ 0`, then `ν ^ m = c`.
* `Matrix.mulVec_mono` and `Matrix.mulVec_nonneg`: multiplication by an entrywise nonnegative
  matrix is monotone and preserves nonnegativity.
* `Matrix.le_dotProduct_of_one_le`: a coordinate of a nonnegative vector is at most its dot
  product with a vector whose entries are at least `1`.
* `Matrix.mulVec_pos`: if row `i` of `A` is strictly positive, then `A` sends a nonzero
  nonnegative vector to one whose coordinate `i` is strictly positive.
* `Matrix.submatrix_id_castSucc_mulVec_eq_of_mulVec_eq_zero`: a right null vector with unit last
  coordinate lets the submatrix omitting the last column reproduce `A *ᵥ x`.
* `Matrix.comp_smul_dotProduct_mulVec_smul`: `h(c v, c v) = σ c * c * h(v, v)`.
* `Matrix.forall_mem_sup_span_singleton_mulVec_eq_self`: if `A` fixes `S` and `x`, then `A` fixes
  `S ⊔ (R ∙ x)`.
* `Matrix.map_intCast_mulVec` and `Matrix.map_intCast_vecMul`: casting integer entries commutes
  with matrix-vector and vector-matrix multiplication.
* `Matrix.toLinProd_apply`: explicit coordinate formula for `Matrix.toLinProd M q`.
* `Matrix.toLinProd_finTwoArrowEquiv`: transport of `Matrix.toLinProd` along
  `finTwoArrowEquiv`.
-/

public section

open scoped Matrix

namespace Matrix

variable {m n : Type*} [Fintype n]

/-- A square-zero matrix annihilates every vector in two multiplications. -/
theorem mulVec_mulVec_eq_zero_of_sq_eq_zero [DecidableEq n] {R : Type*} [Semiring R]
    {M : Matrix n n R} (hM : M ^ 2 = 0) (v : n → R) : M *ᵥ M *ᵥ v = 0 := by
  rw [mulVec_mulVec, ← sq, hM, zero_mulVec]

/-- Recover coordinates in `S` using `B * A = h • 1`: if `h` is left cancellable and commutes
with the entries of `B`, then `A *ᵥ x = h • y` and membership of the entries of `B` and `y` in `S`
imply that the entries of `x` lie in `S`. The scalar need not be a unit in `S`.

This generalizes `New.Data.mem_embValRing_of_dualPairing_eq_dualHook_mul` in
[lsernau/grh-lean, `New/Determinant/AuxiliaryForms/SpanningForms.lean`][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/SpanningForms.lean#L463
-/
theorem forall_mem_of_mulVec_eq_smul {R : Type*} [Fintype m] [DecidableEq n] [Semiring R]
    (B : Matrix n m R) {A : Matrix m n R} {h : R} (hBA : B * A = h • 1) (hh : IsLeftRegular h)
    (hcomm : ∀ i j, Commute (B i j) h) {S : Subsemiring R} (hB : ∀ i j, B i j ∈ S)
    {x : n → R} {y : m → R} (hxy : A *ᵥ x = h • y) (hy : ∀ j, y j ∈ S) :
    ∀ i, x i ∈ S := by
  have hsmul : B *ᵥ (h • y) = h • (B *ᵥ y) := by
    funext i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, (hcomm i j).eq, mul_assoc]
  have heq := congrArg (fun v ↦ B *ᵥ v) hxy
  simp only [mulVec_mulVec, hBA, smul_mulVec, one_mulVec, hsmul] at heq
  intro i
  have hi : x i = (B *ᵥ y) i := hh (congrFun heq i)
  rw [hi, mulVec]
  exact TauCeti.dotProduct_mem (hB i) hy

section NonUnitalNonAssocSemiring

variable {R : Type*} [NonUnitalNonAssocSemiring R]

/-- If row `i` of `A` vanishes off the diagonal, then coordinate `i` of `A *ᵥ v` is
`A i i * v i`. -/
theorem mulVec_apply_eq_mul_of_forall_ne_eq_zero {A : Matrix n n R} {i : n}
    (h : ∀ j ≠ i, A i j = 0) (v : n → R) : (A *ᵥ v) i = A i i * v i := by
  simp only [mulVec, dotProduct]
  exact Fintype.sum_eq_single i fun j hj ↦ by rw [h j hj, zero_mul]

/-- Multiplying an `e₂`-invariant vector by an `(e₁, e₂)`-invariant matrix yields an `e₁`-invariant
vector. -/
theorem mulVec_comp_of_submatrix_eq {M : Matrix m n R} {e₁ : m → m} {e₂ : n ≃ n}
    (hM : M.submatrix e₁ e₂ = M) {v : n → R} (hv : v ∘ e₂ = v) :
    (M *ᵥ v) ∘ e₁ = M *ᵥ v := by
  conv_rhs => rw [← hM, ← hv]
  rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

end NonUnitalNonAssocSemiring

section NonUnitalNonAssocRing

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- The homogeneous system `(a - A) v = 0` for a constant diagonal `a` is the eigenvector
equation `A v = a • v`. Unlike `Matrix.diagonal_const_mulVec`, no multiplicative identity is
needed. -/
theorem diagonal_const_sub_mulVec_eq_zero_iff [DecidableEq n] (A : Matrix n n R) (a : R)
    (v : n → R) : (diagonal (fun _ => a) - A) *ᵥ v = 0 ↔ A *ᵥ v = a • v := by
  have h : (diagonal fun _ => a) *ᵥ v = a • v := by
    ext
    simp [mulVec_diagonal]
  rw [sub_mulVec, h, sub_eq_zero, eq_comm]

end NonUnitalNonAssocRing

/-- An eigenvector of a square matrix is an eigenvector of each of its powers, for the
corresponding power of the eigenvalue. The eigenvalue may lie in any monoid `S` whose action
commutes with multiplication in `R`, so `R` need not be commutative. -/
theorem pow_mulVec_eq_pow_smul [DecidableEq n] {R S : Type*} [Semiring R] [Monoid S]
    [DistribMulAction S R] [SMulCommClass S R R] {A : Matrix n n R} {v : n → R} {μ : S}
    (h : A *ᵥ v = μ • v) (k : ℕ) : (A ^ k) *ᵥ v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, ← pow_succ']

/-- **Twisted commutation shifts eigenvalues.** If `A B = ζ • (B A)` and `v` is an eigenvector of
`A` with eigenvalue `μ`, then `B ^ m v` is an eigenvector of `A` with eigenvalue `μ ζ ^ m`. -/
theorem mulVec_pow_mulVec_of_mul_eq_smul_mul [DecidableEq n] {R : Type*} [CommSemiring R]
    {A B : Matrix n n R} {ζ μ : R} (h : A * B = ζ • (B * A)) {v : n → R} (hv : A *ᵥ v = μ • v)
    (m : ℕ) : A *ᵥ (B ^ m *ᵥ v) = (μ * ζ ^ m) • (B ^ m *ᵥ v) := by
  rw [mulVec_mulVec, TauCeti.mul_pow_of_mul_eq_smul_mul h m, smul_mulVec, ← mulVec_mulVec, hv,
    mulVec_smul, smul_smul, mul_comm]

/-- If a power `X ^ m` of a square matrix is the scalar matrix `c • 1`, every eigenvalue `ν` of
`X` satisfies `ν ^ m = c`. -/
theorem pow_eq_of_pow_eq_smul_one_of_mulVec_eq_smul {R : Type*} [CommRing R] [NoZeroDivisors R]
    [DecidableEq n] {X : Matrix n n R} {m : ℕ} {c ν : R} {x : n → R} (hX : X ^ m = c • 1)
    (hx : X *ᵥ x = ν • x) (hx0 : x ≠ 0) : ν ^ m = c := by
  have h := pow_mulVec_eq_pow_smul hx m
  rw [hX, smul_mulVec, one_mulVec] at h
  exact smul_left_injective R hx0 h.symm

/-- For a multiplicative map `σ`, the pairing `h(x, y) = (σ ∘ x) ⬝ᵥ (Q *ᵥ y)` scales by `σ c * c`
along a line: `h(c v, c v) = σ c * c * h(v, v)`. When `σ` is also additive, such as a ring
endomorphism, `h` is the `σ`-sesquilinear form of `Q`. The left multiplications of `R` must
commute (`SMulCommClass R R R`), but `R` need not be commutative or unital. -/
theorem comp_smul_dotProduct_mulVec_smul {R F : Type*} [NonUnitalSemiring R]
    [SMulCommClass R R R] [FunLike F R R] [MulHomClass F R R] (Q : Matrix n n R) (σ : F) (c : R)
    (v : n → R) : (σ ∘ (c • v)) ⬝ᵥ (Q *ᵥ (c • v)) = σ c * c * ((σ ∘ v) ⬝ᵥ (Q *ᵥ v)) := by
  rw [TauCeti.map_comp_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, mul_assoc]

/-- If `A` fixes every vector of `S` and fixes `x`, then `A` fixes every vector of
`S ⊔ (R ∙ x)`. -/
theorem forall_mem_sup_span_singleton_mulVec_eq_self {R : Type*} [CommSemiring R]
    {S : Submodule R (n → R)} {A : Matrix n n R} {x : n → R} (hS : ∀ s ∈ S, A *ᵥ s = s)
    (hx : A *ᵥ x = x) : ∀ s ∈ S ⊔ (R ∙ x), A *ᵥ s = s :=
  S.forall_mem_sup_span_singleton hS hx fun _ _ _ h₁ h₂ ↦ by simp [mulVec_add, mulVec_smul, h₁, h₂]

section IntCast

variable {R : Type*} [NonAssocRing R]

/-- Casting an integer matrix and an integer vector entrywise commutes with matrix-vector
multiplication. -/
theorem map_intCast_mulVec (A : Matrix m n ℤ) (v : n → ℤ) :
    A.map (Int.cast : ℤ → R) *ᵥ (fun j => (v j : R)) = fun i => ((A *ᵥ v) i : R) :=
  -- `RingHom.map_mulVec` for `Int.castRingHom R`, whose coercion is `Int.cast`.
  funext fun i => ((Int.castRingHom R).map_mulVec A v i).symm

omit [Fintype n] in
/-- Casting an integer vector and an integer matrix entrywise commutes with vector-matrix
multiplication. -/
theorem map_intCast_vecMul [Fintype m] (v : m → ℤ) (A : Matrix m n ℤ) :
    (fun i => (v i : R)) ᵥ* A.map (Int.cast : ℤ → R) = fun j => ((v ᵥ* A) j : R) :=
  -- `RingHom.map_vecMul` for `Int.castRingHom R`, whose coercion is `Int.cast`.
  funext fun j => ((Int.castRingHom R).map_vecMul A v j).symm

end IntCast

section OrderedSemiring

variable {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] {A : Matrix m n R}
  {x y : n → R}

/-- Multiplication by an entrywise nonnegative matrix is monotone. -/
theorem mulVec_mono (hA : ∀ i j, 0 ≤ A i j) (hxy : x ≤ y) : A *ᵥ x ≤ A *ᵥ y := fun i =>
  dotProduct_le_dotProduct_of_nonneg_left hxy (hA i)

/-- An entrywise nonnegative matrix sends nonnegative vectors to nonnegative vectors. -/
theorem mulVec_nonneg (hA : ∀ i j, 0 ≤ A i j) (hx : 0 ≤ x) : 0 ≤ A *ᵥ x := fun i =>
  dotProduct_nonneg_of_nonneg (hA i) hx

/-- A coordinate of a nonnegative vector `x` is at most its dot product with a vector `w` whose
entries are at least `1`. -/
theorem le_dotProduct_of_one_le {w : n → R} (hw : ∀ k, 1 ≤ w k) (hx : 0 ≤ x) (j : n) :
    x j ≤ w ⬝ᵥ x :=
  (le_mul_of_one_le_left (hx j) (hw j)).trans <|
    Finset.single_le_sum (f := fun k => w k * x k)
      (fun k _ => mul_nonneg (zero_le_one.trans (hw k)) (hx k)) (Finset.mem_univ j)

end OrderedSemiring

section StrictOrderedSemiring

variable {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] {A : Matrix m n R}
  {y : n → R}

/-- If row `i` of `A` is strictly positive, then for a nonzero nonnegative vector `y` the
coordinate `i` of `A *ᵥ y` is strictly positive. -/
theorem mulVec_pos {i : m} (hA : ∀ j, 0 < A i j) (hy : 0 ≤ y) (hy0 : y ≠ 0) :
    0 < (A *ᵥ y) i := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy0
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hA k).le (hy k))
    ⟨j, Finset.mem_univ j, mul_pos (hA j) ((hy j).lt_of_ne' hj)⟩

end StrictOrderedSemiring

section Ring

variable {n : ℕ} {R : Type*} [Ring R]

/-- If `A *ᵥ u = 0` and `u (Fin.last n)` is a unit, then the submatrix of `A` omitting its last
column sends `fun i => x i.castSucc - u i.castSucc * (u (last))⁻¹ * x (last)` to `A *ᵥ x`. -/
theorem submatrix_id_castSucc_mulVec_eq_of_mulVec_eq_zero {m : Type*}
    (A : Matrix m (Fin (n + 1)) R) {u : Fin (n + 1) → R} (hu : A *ᵥ u = 0)
    (huunit : IsUnit (u (Fin.last n))) (x : Fin (n + 1) → R) :
    (A.submatrix id Fin.castSucc) *ᵥ (fun i => x i.castSucc -
      u i.castSucc * ((huunit.unit⁻¹ : Rˣ) : R) * x (Fin.last n)) = A *ᵥ x := by
  have hcol (i : m) : A i (Fin.last n) =
      -(∑ j : Fin n, A i j.castSucc * u j.castSucc) * ((huunit.unit⁻¹ : Rˣ) : R) := by
    have h := congrFun hu i
    simp only [mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_castSucc] at h
    calc A i (Fin.last n) = A i (Fin.last n) * u (Fin.last n) * ((huunit.unit⁻¹ : Rˣ) : R) := by
          rw [mul_assoc, huunit.mul_val_inv, mul_one]
      _ = _ := by rw [eq_neg_of_add_eq_zero_right h]
  ext i
  simp only [mulVec, dotProduct, submatrix_apply, id_eq, Fin.sum_univ_castSucc, hcol, mul_sub,
    Finset.sum_sub_distrib, neg_mul, ← sub_eq_add_neg]
  congr 1
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by simp only [mul_assoc]

end Ring

section ToLinProd

/-- The linear action of a `2 × 2` matrix `M` on `K × K`, defined by conjugating
`Matrix.toLin' M` along `LinearEquiv.finTwoArrow`. -/
def toLinProd {K : Type*} [CommSemiring K] (M : Matrix (Fin 2) (Fin 2) K) :
    K × K →ₗ[K] K × K :=
  (LinearEquiv.finTwoArrow K K).conj (Matrix.toLin' M)

/-- Applying `toLinProd M` to a pair `q : K × K` computes the `2 × 2` matrix-vector product
coordinatewise. -/
@[simp]
theorem toLinProd_apply {K : Type*} [CommSemiring K] (M : Matrix (Fin 2) (Fin 2) K)
    (q : K × K) :
    toLinProd M q = (M 0 0 * q.1 + M 0 1 * q.2, M 1 0 * q.1 + M 1 1 * q.2) := by
  simp [toLinProd, LinearEquiv.conj_apply_apply, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

/-- Applying `toLinProd M` commutes with `finTwoArrowEquiv K` and `M.mulVec`. -/
theorem toLinProd_finTwoArrowEquiv {K : Type*} [CommSemiring K]
    (M : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K) :
    toLinProd M (finTwoArrowEquiv K v) = finTwoArrowEquiv K (M *ᵥ v) := by
  have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
  simp [toLinProd, LinearEquiv.conj_apply_apply, hv]

end ToLinProd

end Matrix
