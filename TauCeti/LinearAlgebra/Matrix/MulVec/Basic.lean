/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Span.Basic
public import TauCeti.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Algebra.Basic
import TauCeti.Algebra.BigOperators.Finset.Erase
import TauCeti.Algebra.Group.Hom.Defs
import TauCeti.Data.Matrix.DotProduct
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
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
homogeneous linear system, with no multiplicative identity needed. The coordinate differences
`(W *ᵥ x + b) i - (W *ᵥ x + b) j` of an affine map are themselves an affine map of `x`, with the
row differences `W i - W j` as its matrix.

If a map multiplies the error with respect to a point `z` by a matrix `A`, its `k`-th iterate
multiplies that error by `A ^ k`; this is the error propagation of an affine iteration.

An eigenvector of a matrix is an eigenvector of each of its powers, with the eigenvalue in any
monoid of scalars whose action commutes with multiplication of the entries. So when `X ^ m` is a
scalar matrix `c • 1`, every eigenvalue `ν` of `X` satisfies `ν ^ m = c`. If `A B = ζ • (B A)`,
then `B` maps eigenvectors of `A` to eigenvectors, multiplying the eigenvalue by `ζ`.

For a matrix `Q` and a multiplicative map `σ`, the pairing `(σ ∘ x) ⬝ᵥ (Q *ᵥ y)` scales by
`σ c * c` along a line. When `σ` is also additive, such as a ring endomorphism, this pairing is
the `σ`-sesquilinear form of `Q`.

Since `1 - Aᵏ = (1 - A) (1 + A + ⋯ + Aᵏ⁻¹)`, the image of `1 - Aᵏ` lies in the image of `1 - A`, so
every power of `A` acts trivially on the quotient `Rⁿ / (1 - A) Rⁿ`.

Casting the entries of an integer matrix and of an integer vector into a ring commutes with both
matrix-vector and vector-matrix multiplication. Consequently, by Cramer's rule, if an integer
square matrix `B` has determinant `±1`, the solution of `B z = v` for an integer vector `v` over
any commutative ring is the integer vector `B⁻¹ v`. The powers of the linear map of the cast of an
integer matrix `A` act on cast integer vectors through the powers of `A`, and when `det A = ±1`
the linear maps of the casts of `A` and of `A⁻¹` compose to the identity.

A matrix invariant under row and column reindexing sends vectors invariant under the column
permutation to vectors invariant under the row map. A matrix whose entries are those of another
with rows and columns reindexed by equivalences multiplies the reindexed vectors as the other one
does.

A right null vector whose last coordinate is a unit lets the submatrix omitting the last column
reproduce every product `A *ᵥ x`.

Deleting an index `i₀` from a null vector `δ` of a square matrix `C` gives a vector that the
principal submatrix on the other indices sends to minus the column at `i₀` scaled by `δ i₀`; when
`δ` is a null vector on both sides, its norm for that submatrix is `C i₀ i₀ * δ i₀ ^ 2`.

A `2 × 2` matrix acts linearly on pairs `K × K` by `Matrix.toLinProd` via
`LinearEquiv.finTwoArrow`. Over a commutative ring without zero divisors, a `2 × 2` matrix fixing
two vectors whose determinant is nonzero is the identity.

When `C = ρ * M.map g` for a ring homomorphism `g`, any right kernel vector `a` of `M` transports
to a right kernel vector `g ∘ a` of `C` (`Matrix.mulVec_comp_eq_zero_of_eq_mul_map`).

An entrywise ring isomorphism `σ : R₁ ≃+* R₂` intertwines `M.mulVecLin` with
`(M.map σ).mulVecLin` via `LinearEquiv.piCongrRightₛₗ` (`Matrix.piCongrRightₛₗ_mulVecLin`).

## Main definitions

* `Matrix.toLinProd`: the linear action of a `2 × 2` matrix on `K × K`.

## Main results

* `Matrix.mulVec_mulVec_eq_zero_of_sq_eq_zero`: a square-zero matrix annihilates every
  vector in two multiplications.
* `Matrix.forall_mem_of_mulVec_eq_smul`: recover coordinates in an additive and multiplicative
  subset using a scaled left inverse with entries in that subset.
* `Matrix.mul_mem_of_mul_eq_smul_of_mulVec_mem`: if `B * A = h • 1` and the entries of `B` and
  `A *ᵥ x` lie in `S`, so do those of `h • x`.
* `Matrix.mulVec_apply_eq_mul_of_forall_ne_eq_zero`: if row `i` of `A` vanishes off the diagonal,
  then `(A *ᵥ v) i = A i i * v i`.
* `Matrix.mulVec_apply_eq_mul_of_eq_zero_of_lt`: if row `j` of `M` vanishes before `b` and `v`
  vanishes after `b`, then `(M *ᵥ v) j = M j b * v b`.
* `Matrix.image_diagonal_mulVec_univ_pi`: a diagonal matrix scales each factor of a product set
  by the corresponding diagonal entry.
* `Matrix.submatrix_mulVec_apply`: reindexing the rows of `A` by `e` reindexes the entries of
  `A *ᵥ v` by `e`.
* `Matrix.fun_mulVec_apply_eq_sum`: coordinate `i` of `A *ᵥ v x`, as a function of `x`, is
  `∑ j, A i j • fun x ↦ v x j`.
* `Matrix.mulVec_snoc_zero`: `A *ᵥ Fin.snoc v 0` is the product of `v` with the submatrix of `A`
  omitting its last column.
* `Matrix.mulVec_comp_of_submatrix_eq`: multiplying an `e₂`-invariant vector by an
  `(e₁, e₂)`-invariant matrix yields an `e₁`-invariant vector.
* `Matrix.mulVec_comp_equiv_symm_of_apply_eq`: if `N (e₁ i) (e₂ j) = M i j`, then
  `N *ᵥ (v ∘ e₂.symm) = (M *ᵥ v) ∘ e₁.symm`.
* `Matrix.diagonal_const_sub_mulVec_eq_zero_iff`: `(a - A) v = 0` for a constant diagonal `a`
  is the eigenvector equation `A v = a • v`.
* `Matrix.of_sub_mulVec_add_sub`: the coordinate differences `(W *ᵥ x + b) i - (W *ᵥ x + b) j`
  are computed by the affine map with the rows `W i - W j` and the offsets `b i - b j`.
* `Matrix.pow_mulVec_eq_pow_smul`: if `A v = μ • v`, then `A ^ k v = μ ^ k • v`.
* `Matrix.iterate_sub_eq_pow_mulVec`: if `f y - z = A (y - z)` for all `y`, then
  `f^[k] x - z = A ^ k (x - z)`.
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
* `Matrix.submatrix_mulVec_comp_of_mulVec_eq_zero`: if `C *ᵥ δ = 0` and `f` is an injection onto
  the indices other than `i₀`, then `C.submatrix f f *ᵥ (δ ∘ f) = -(C (f ·) i₀ * δ i₀)`.
* `Matrix.comp_dotProduct_submatrix_mulVec_comp_of_mulVec_eq_zero`: if moreover `δ ᵥ* C = 0`, the
  restriction `δ ∘ f` has norm `C i₀ i₀ * δ i₀ ^ 2` for that principal submatrix.
* `Matrix.submatrix_id_castSucc_mulVec_eq_of_mulVec_eq_zero`: a right null vector with unit last
  coordinate lets the submatrix omitting the last column reproduce `A *ᵥ x`.
* `Matrix.comp_smul_dotProduct_mulVec_smul`: `h(c v, c v) = σ c * c * h(v, v)`.
* `Matrix.forall_mem_sup_span_singleton_mulVec_eq_self`: if `A` fixes `S` and `x`, then `A` fixes
  `S ⊔ (R ∙ x)`.
* `Matrix.map_mulVecLin_pi_le_pi_iff`: `A` maps the vectors with coordinates in an ideal `I` on
  `s` into those with coordinates in `I` on `t` exactly when `A_{ab} ∈ I` for `a ∈ t`, `b ∉ s`.
* `Matrix.range_mulVecLin_one_sub_pow_le`: `(1 - Aᵏ) Rⁿ ⊆ (1 - A) Rⁿ`.
* `Matrix.mk_pow_mulVec_quotient_range_one_sub` and `Matrix.mk_mulVec_quotient_range_one_sub`:
  the powers of `A` act trivially on `Rⁿ / (1 - A) Rⁿ`.
* `Matrix.map_intCast_mulVec` and `Matrix.map_intCast_vecMul`: casting integer entries commutes
  with matrix-vector and vector-matrix multiplication.
* `Matrix.map_intCast_mulVec_eq_intCast_iff`: Cramer's rule for an integer square matrix with
  unit determinant and an integer right-hand side.
* `Matrix.pow_mulVecLin_map_intCast_apply`: the `k`-th power of the linear map of the cast of an
  integer matrix `A` sends the cast of an integer vector `v` to the cast of `Aᵏ v`.
* `Matrix.mulVecLin_map_intCast_mul_mulVecLin_map_intCast_nonsing_inv`: for `det A = ±1`, the
  linear maps of the casts of `A` and `A⁻¹` compose to the identity.
* `Matrix.toLinProd_apply`: explicit coordinate formula for `Matrix.toLinProd M q`.
* `Matrix.toLinProd_finTwoArrowEquiv`: transport of `Matrix.toLinProd` along
  `finTwoArrowEquiv`.
* `Matrix.eq_one_of_mulVec_eq_self_fin_two`: a `2 × 2` matrix fixing `![b, c]` and `![d, e]`
  with `b * e - c * d ≠ 0` is the identity.
* `Matrix.mulVec_comp_eq_zero_of_eq_mul_map`: if `C = ρ * M.map g` and `M *ᵥ a = 0`, then
  `C *ᵥ (g ∘ a) = 0`.
* `Matrix.mulVec_algebraMap_smul`: mapping `a • x` into an `R`-algebra scales `M *ᵥ x` by
  `algebraMap R F a`.
* `Matrix.map_mul_map_algebraMap_mulVec`: a matrix with entries in `K` moves from the matrix side
  of `(A * g).map φ *ᵥ x` to the vector.

## Provenance

`Matrix.mulVec_comp_eq_zero_of_eq_mul_map` is adapted from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file `src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean`
(`New.Lift.Chart.map_mulVec_comp_eq_zero_of_eq_mul_smul`), generalized to arbitrary semirings and
rectangular matrices.

`Matrix.mulVec_apply_eq_mul_of_eq_zero_of_lt` is
`New.mulVec_apply_eq_mul_of_eq_zero_of_lt` in `src/New/Spanning/Unfolding/SquareExpansion.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean.
-/

public section

open scoped Matrix Pointwise

namespace Matrix

variable {m n : Type*} [Fintype n]

/-- A column of ones on a nonempty row type acts injectively on vectors. -/
theorem mulVec_injective_const_one {R : Type*} [NonAssocSemiring R] [Nonempty m]
    [Subsingleton n] : Function.Injective (Matrix.of fun (_ : m) (_ : n) ↦ (1 : R)).mulVec := by
  intro v w h
  ext j
  let : Unique n := ⟨⟨j⟩, fun _ ↦ Subsingleton.elim _ _⟩
  simpa [mulVec, dotProduct, Subsingleton.elim j default] using congrFun h (Classical.arbitrary m)

/-- The rank-one matrix `(eᵢ - eⱼ)(eᵢ - eⱼ)ᵀ` sends `z` to `(zᵢ - zⱼ)(eᵢ - eⱼ)`. -/
theorem vecMulVec_single_sub_single_mulVec {R : Type*} [CommRing R] [DecidableEq n]
    (i j : n) (z : n → R) :
    vecMulVec (Pi.single i 1 - Pi.single j 1) (Pi.single i 1 - Pi.single j 1) *ᵥ z =
      (z i - z j) • (Pi.single i 1 - Pi.single j 1 : n → R) := by
  rw [vecMulVec_mulVec, sub_dotProduct, single_one_dotProduct, single_one_dotProduct]
  exact funext fun k ↦ mul_comm _ _

/-- A square-zero matrix annihilates every vector in two multiplications. -/
theorem mulVec_mulVec_eq_zero_of_sq_eq_zero [DecidableEq n] {R : Type*} [Semiring R]
    {M : Matrix n n R} (hM : M ^ 2 = 0) (v : n → R) : M *ᵥ M *ᵥ v = 0 := by
  rw [mulVec_mulVec, ← sq, hM, zero_mulVec]

/-- Recover coordinates in `S` using `B * A = h • 1`: if `h` is left cancellable and commutes
with the entries of `B`, then `A *ᵥ x = h • y` and membership of the entries of `B` and `y` in `S`
imply that the entries of `x` lie in `S`. This applies in particular to subsemirings, with no
assumption that the scalar is a unit in the subsemiring.

This generalizes `New.Data.mem_embValRing_of_dualPairing_eq_dualHook_mul` in
[lsernau/grh-lean, `New/Determinant/AuxiliaryForms/SpanningForms.lean`][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/SpanningForms.lean#L463
-/
theorem forall_mem_of_mulVec_eq_smul {R : Type*} [Fintype m] [DecidableEq n] [Semiring R]
    (B : Matrix n m R) {A : Matrix m n R} {h : R} (hBA : B * A = h • 1) (hh : IsLeftRegular h)
    (hcomm : ∀ i j, Commute (B i j) h) {σ : Type*} [SetLike σ R] [AddSubmonoidClass σ R]
    [MulMemClass σ R] {S : σ} (hB : ∀ i j, B i j ∈ S) {x : n → R} {y : m → R}
    (hxy : A *ᵥ x = h • y) (hy : ∀ j, y j ∈ S) :
    ∀ i, x i ∈ S := by
  have hsmul : B *ᵥ (h • y) = h • (B *ᵥ y) := by
    funext i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, (hcomm i j).eq, mul_assoc]
  have heq := congrArg (fun v ↦ B *ᵥ v) hxy
  rw [mulVec_mulVec_eq_smul_of_mul_eq_smul hBA, hsmul] at heq
  intro i
  have hi : x i = (B *ᵥ y) i := hh (congrFun heq i)
  rw [hi]
  exact mulVec_apply_mem hB hy i

/-- Let `B * A = h • 1`. If the entries of `B` and of `A *ᵥ x` lie in `S`, then so do the entries
of `h • x`, since `h • x = B *ᵥ (A *ᵥ x)`. For a uniformizer `h`, this says that `h x` is integral
when `A x` is, for an integral `A` dividing `h`. -/
theorem mul_mem_of_mul_eq_smul_of_mulVec_mem {R : Type*} [Fintype m] [DecidableEq n] [Semiring R]
    (B : Matrix n m R) {A : Matrix m n R} {h : R} (hBA : B * A = h • 1) {σ : Type*} [SetLike σ R]
    [AddSubmonoidClass σ R] [MulMemClass σ R] {S : σ} (hB : ∀ i j, B i j ∈ S) {x : n → R}
    (hx : ∀ j, (A *ᵥ x) j ∈ S) (i : n) : h * x i ∈ S := by
  have h₁ := congrFun (mulVec_mulVec_eq_smul_of_mul_eq_smul hBA x) i
  rw [Pi.smul_apply, smul_eq_mul] at h₁
  exact h₁ ▸ mulVec_apply_mem hB hx i

section NonUnitalNonAssocSemiring

variable {R : Type*} [NonUnitalNonAssocSemiring R]

/-- If row `i` of `A` vanishes off the diagonal, then coordinate `i` of `A *ᵥ v` is
`A i i * v i`. -/
theorem mulVec_apply_eq_mul_of_forall_ne_eq_zero {A : Matrix n n R} {i : n}
    (h : ∀ j ≠ i, A i j = 0) (v : n → R) : (A *ᵥ v) i = A i i * v i := by
  simp only [mulVec, dotProduct]
  exact Fintype.sum_eq_single i fun j hj ↦ by rw [h j hj, zero_mul]

/-- If row `j` of `M` vanishes before `b` and `v` vanishes after `b`, then only `M j b * v b`
contributes to coordinate `j` of `M *ᵥ v`. -/
theorem mulVec_apply_eq_mul_of_eq_zero_of_lt [LinearOrder n] {M : Matrix m n R} {v : n → R}
    {j : m} {b : n} (hM : ∀ a < b, M j a = 0) (hv : ∀ a, b < a → v a = 0) :
    (M *ᵥ v) j = M j b * v b := by
  simp only [mulVec, dotProduct]
  refine Fintype.sum_eq_single b fun a ha ↦ ?_
  obtain h | h := ha.lt_or_gt
  · rw [hM a h, zero_mul]
  · rw [hv a h, mul_zero]

/-- Multiplying an `e₂`-invariant vector by an `(e₁, e₂)`-invariant matrix yields an `e₁`-invariant
vector. -/
theorem mulVec_comp_of_submatrix_eq {M : Matrix m n R} {e₁ : m → m} {e₂ : n ≃ n}
    (hM : M.submatrix e₁ e₂ = M) {v : n → R} (hv : v ∘ e₂ = v) :
    (M *ᵥ v) ∘ e₁ = M *ᵥ v := by
  conv_rhs => rw [← hM, ← hv]
  rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

/-- **Multiplication along a reindexing.** If `N (e₁ i) (e₂ j) = M i j` for equivalences `e₁` of the
rows and `e₂` of the columns, then multiplying the reindexed vector `v ∘ e₂.symm` by `N` reindexes
the product `M *ᵥ v` by `e₁`. -/
theorem mulVec_comp_equiv_symm_of_apply_eq {m' n' : Type*} [Fintype n'] {M : Matrix m n R}
    {N : Matrix m' n' R} (e₁ : m ≃ m') (e₂ : n ≃ n') (h : ∀ i j, N (e₁ i) (e₂ j) = M i j)
    (v : n → R) : N *ᵥ (v ∘ e₂.symm) = (M *ᵥ v) ∘ e₁.symm := by
  rw [Equiv.eq_comp_symm, ← submatrix_mulVec_equiv, show N.submatrix e₁ e₂ = M from Matrix.ext h]

/-- Reindexing the rows of a matrix by `e` reindexes the entries of its product with a vector. -/
theorem submatrix_mulVec_apply {l o p : Type*} [Fintype p] (A : Matrix m o R) (e : l → m)
    (f : p → o) (v : p → R) (i : l) :
    (A.submatrix e f *ᵥ v) i = (A.submatrix id f *ᵥ v) (e i) :=
  (rfl)

/-- **Row expansion of a family of products.** For a family of vectors `v x`, coordinate `i` of
`A *ᵥ v x`, as a function of `x`, is the combination of the coordinate functions of `v` by row `i`
of `A`. -/
theorem fun_mulVec_apply_eq_sum {α : Type*} (A : Matrix m n R) (v : α → n → R) (i : m) :
    (fun x ↦ (A *ᵥ v x) i) = ∑ j, A i j • fun x ↦ v x j := by
  funext x
  simp only [mulVec_apply_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The image of a Cartesian product under a diagonal matrix is the product of the scaled sets. -/
theorem image_diagonal_mulVec_univ_pi [DecidableEq n] (d : n → R) (s : n → Set R) :
    (diagonal d).mulVec '' Set.univ.pi s = Set.univ.pi fun i ↦ d i • s i := by
  have hdiag : (diagonal d).mulVec = Pi.map fun i (y : R) ↦ d i • y :=
    funext fun _ ↦ funext fun _ ↦ mulVec_diagonal ..
  rw [hdiag, Set.piMap_image_univ_pi]
  simp only [Set.image_smul]

/-- Extending a vector by a last coordinate `0` drops the last column from the product. -/
theorem mulVec_snoc_zero {k : ℕ} (A : Matrix m (Fin (k + 1)) R) (v : Fin k → R) :
    A *ᵥ Fin.snoc v 0 = A.submatrix id Fin.castSucc *ᵥ v := by
  ext i
  simp [mulVec, dotProduct, Fin.sum_univ_castSucc]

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

/-- The affine map with the rows `W i - W j` and the offsets `b i - b j` computes the coordinate
differences `(W *ᵥ x + b) i - (W *ᵥ x + b) j` of the affine map `x ↦ W *ᵥ x + b`. -/
theorem of_sub_mulVec_add_sub (W : Matrix m n R) (b : m → R) (x : n → R) (i : m) :
    (of fun j => W i - W j) *ᵥ x + (fun j => b i - b j) =
      fun j => (W *ᵥ x + b) i - (W *ᵥ x + b) j := by
  ext j
  simp only [Pi.add_apply, mulVec, of_apply, sub_dotProduct]
  abel

/-- **The restriction of a null vector to the complement of one index**: if `C *ᵥ δ = 0`, then for
an injection `f` onto the indices other than `i₀`, the principal submatrix of `C` along `f` sends
the restriction `δ ∘ f` to minus the column of `C` at `i₀` scaled by `δ i₀`. This is row `f j` of
`C *ᵥ δ = 0` with the term at `i₀` moved to the other side. -/
theorem submatrix_mulVec_comp_of_mulVec_eq_zero {o : Type*} [Fintype o] {C : Matrix n n R}
    {δ : n → R} (hδ : C *ᵥ δ = 0) {i₀ : n} {f : o → n} (hf : Function.Injective f)
    (hrange : Set.range f = {i₀}ᶜ) :
    C.submatrix f f *ᵥ (δ ∘ f) = fun j ↦ -(C (f j) i₀ * δ i₀) := by
  classical
  funext j
  have h := congrFun hδ (f j)
  rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Pi.zero_apply] at h
  simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
  rw [hf.sum_comp_eq_sum_erase hrange (fun i ↦ C (f j) i * δ i)]
  exact eq_neg_of_add_eq_zero_right h

end NonUnitalNonAssocRing

/-- **The norm of the restriction of a two-sided null vector to the complement of one index**: if
`C *ᵥ δ = 0` and `δ ᵥ* C = 0`, then for an injection `f` onto the indices other than `i₀`, the
restriction `δ ∘ f` has norm `C i₀ i₀ * δ i₀ ^ 2` for the principal submatrix of `C` along `f`. -/
theorem comp_dotProduct_submatrix_mulVec_comp_of_mulVec_eq_zero {R o : Type*} [CommRing R]
    [Fintype o] {C : Matrix n n R} {δ : n → R} (hδ : C *ᵥ δ = 0) (hδ' : δ ᵥ* C = 0) {i₀ : n}
    {f : o → n} (hf : Function.Injective f) (hrange : Set.range f = {i₀}ᶜ) :
    (δ ∘ f) ⬝ᵥ C.submatrix f f *ᵥ (δ ∘ f) = C i₀ i₀ * δ i₀ ^ 2 := by
  classical
  rw [submatrix_mulVec_comp_of_mulVec_eq_zero hδ hf hrange, dotProduct]
  simp only [Function.comp_apply]
  rw [hf.sum_comp_eq_sum_erase hrange (fun i ↦ δ i * -(C i i₀ * δ i₀))]
  -- Entry `i₀` of `δ ᵥ* C = 0`, with the term at `i₀` split off.
  have h := congrFun hδ' i₀
  rw [vecMul, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Pi.zero_apply] at h
  simp_rw [mul_neg, ← mul_assoc, Finset.sum_neg_distrib, ← Finset.sum_mul]
  linear_combination (-δ i₀) * h

/-- An eigenvector of a square matrix is an eigenvector of each of its powers, for the
corresponding power of the eigenvalue. The eigenvalue may lie in any monoid `S` whose action
commutes with multiplication in `R`, so `R` need not be commutative. -/
theorem pow_mulVec_eq_pow_smul [DecidableEq n] {R S : Type*} [Semiring R] [Monoid S]
    [DistribMulAction S R] [SMulCommClass S R R] {A : Matrix n n R} {v : n → R} {μ : S}
    (h : A *ᵥ v = μ • v) (k : ℕ) : (A ^ k) *ᵥ v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, ← pow_succ']

/-- The iterates of `v ↦ A *ᵥ v` are multiplication by the powers of `A`. -/
@[simp]
theorem mulVec_iterate [DecidableEq n] {R : Type*} [Semiring R] (A : Matrix n n R) (k : ℕ) :
    (A *ᵥ ·)^[k] = (A ^ k *ᵥ ·) := by
  induction k with
  | zero => funext v; simp
  | succ k ih => funext v; rw [Function.iterate_succ_apply', ih, mulVec_mulVec, pow_succ']

/-- Pointwise form of `Matrix.mulVec_iterate`. -/
theorem mulVec_iterate_apply [DecidableEq n] {R : Type*} [Semiring R] (A : Matrix n n R) (k : ℕ)
    (v : n → R) : (A *ᵥ ·)^[k] v = A ^ k *ᵥ v := by
  rw [mulVec_iterate]

/-- If a map `f` multiplies the error with respect to a point `z` by `A`, that is
`f y - z = A *ᵥ (y - z)` for every `y`, then its `k`-th iterate multiplies the error by `A ^ k`.
This is the error propagation of a stationary affine iteration with fixed point `z`. -/
theorem iterate_sub_eq_pow_mulVec [DecidableEq n] {R : Type*} [Ring R] {f : (n → R) → n → R}
    {z : n → R} {A : Matrix n n R} (h : ∀ y, f y - z = A *ᵥ (y - z)) (k : ℕ) (x : n → R) :
    f^[k] x - z = A ^ k *ᵥ (x - z) :=
  (Function.Semiconj.iterate_right (f := (· - z)) h k x).trans (mulVec_iterate_apply _ _ _)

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

section QuotientRangeOneSub

variable [DecidableEq n] {R : Type*} [CommRing R]

/-- Since `1 - Aᵏ = (1 - A) (1 + A + ⋯ + Aᵏ⁻¹)`, the submodule `(1 - Aᵏ) Rⁿ` lies in
`(1 - A) Rⁿ`. -/
theorem range_mulVecLin_one_sub_pow_le (A : Matrix n n R) (k : ℕ) :
    LinearMap.range (1 - A ^ k).mulVecLin ≤ LinearMap.range (1 - A).mulVecLin := by
  rw [← mul_neg_geom_sum, mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

/-- The powers of `A` act trivially on `Rⁿ / (1 - A) Rⁿ`: `Aʲ v - v ∈ (1 - A) Rⁿ`. -/
@[simp]
theorem mk_pow_mulVec_quotient_range_one_sub (A : Matrix n n R) (j : ℕ) (v : n → R) :
    (QuotientAddGroup.mk (A ^ j *ᵥ v) :
        (n → R) ⧸ (LinearMap.range (1 - A).mulVecLin).toAddSubgroup) = QuotientAddGroup.mk v := by
  rw [QuotientAddGroup.eq, neg_add_eq_sub, Submodule.mem_toAddSubgroup]
  -- `v - Aʲ v = (1 - Aʲ) v` lies in `(1 - Aʲ) Rⁿ ⊆ (1 - A) Rⁿ`.
  refine range_mulVecLin_one_sub_pow_le A j ⟨v, ?_⟩
  rw [mulVecLin_apply, sub_mulVec, one_mulVec]

/-- `A` acts trivially on `Rⁿ / (1 - A) Rⁿ`: `A v - v ∈ (1 - A) Rⁿ`. -/
@[simp]
theorem mk_mulVec_quotient_range_one_sub (A : Matrix n n R) (v : n → R) :
    (QuotientAddGroup.mk (A *ᵥ v) :
        (n → R) ⧸ (LinearMap.range (1 - A).mulVecLin).toAddSubgroup) = QuotientAddGroup.mk v := by
  simpa using mk_pow_mulVec_quotient_range_one_sub A 1 v

end QuotientRangeOneSub

section IntCast

variable {R : Type*} [NonAssocRing R]

/-- Casting an integer matrix and an integer vector entrywise commutes with matrix-vector
multiplication. -/
theorem map_intCast_mulVec (A : Matrix m n ℤ) (v : n → ℤ) :
    A.map (Int.cast : ℤ → R) *ᵥ (fun j => (v j : R)) = fun i => ((A *ᵥ v) i : R) :=
  -- `RingHom.map_mulVec` for `Int.castRingHom R`, whose coercion is `Int.cast`.
  funext fun i => ((Int.castRingHom R).map_mulVec A v i).symm

/-- Casting an integer matrix entrywise commutes with matrix-vector multiplication on vectors
`fun j ↦ v j * p` with integer `v`: the result is `fun i ↦ (A v) i * p`. -/
theorem map_intCast_mulVec_mul_const {R : Type*} [Ring R] (A : Matrix m n ℤ) (v : n → ℤ) (p : R) :
    A.map (Int.cast : ℤ → R) *ᵥ (fun j => (v j : R) * p) = fun i => ((A *ᵥ v) i : R) * p := by
  funext i
  simp only [mulVec, dotProduct, map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]

/-- **Cramer's rule for unimodular integer matrices.** If an integer square matrix `B` has unit
determinant and `v` is an integer vector, then over any commutative ring the solution of
`B z = v` is the integer vector `B⁻¹ v`. -/
theorem map_intCast_mulVec_eq_intCast_iff [DecidableEq n] {K : Type*} [CommRing K]
    {B : Matrix n n ℤ} (hB : IsUnit B.det) {v : n → ℤ} {z : n → K} :
    B.map (Int.cast : ℤ → K) *ᵥ z = (fun i => (v i : K)) ↔ z = fun j => ((B⁻¹ *ᵥ v) j : K) := by
  have hBK : IsUnit (B.map (Int.cast : ℤ → K)) := by
    rw [isUnit_iff_isUnit_det, ← Int.cast_det]
    exact hB.map (Int.castRingHom K)
  have hz : B.map (Int.cast : ℤ → K) *ᵥ (fun j => ((B⁻¹ *ᵥ v) j : K)) = fun i => (v i : K) := by
    rw [map_intCast_mulVec, mulVec_mulVec, mul_nonsing_inv _ hB, one_mulVec]
  rw [← hz, (mulVec_injective_of_isUnit hBK).eq_iff]

omit [Fintype n] in
/-- Casting an integer vector and an integer matrix entrywise commutes with vector-matrix
multiplication. -/
theorem map_intCast_vecMul [Fintype m] (v : m → ℤ) (A : Matrix m n ℤ) :
    (fun i => (v i : R)) ᵥ* A.map (Int.cast : ℤ → R) = fun j => ((v ᵥ* A) j : R) :=
  -- `RingHom.map_vecMul` for `Int.castRingHom R`, whose coercion is `Int.cast`.
  funext fun j => ((Int.castRingHom R).map_vecMul A v j).symm

/-- The powers of the linear map of the entrywise cast of an integer matrix `A` act on cast integer
vectors through the powers of `A`. -/
theorem pow_mulVecLin_map_intCast_apply [DecidableEq n] {K : Type*} [CommRing K]
    (A : Matrix n n ℤ) (k : ℕ) (v : n → ℤ) :
    ((A.map (Int.cast : ℤ → K)).mulVecLin ^ k) (fun j => (v j : K)) =
      fun i => ((A ^ k *ᵥ v) i : K) := by
  rw [← mulVecLin_pow, mulVecLin_apply, ← Int.coe_castRingHom, ← RingHom.mapMatrix_apply,
    ← map_pow, RingHom.mapMatrix_apply, Int.coe_castRingHom, map_intCast_mulVec]

/-- For `det A = ±1`, the linear maps of the entrywise casts of an integer matrix `A` and of its
inverse compose to the identity. -/
theorem mulVecLin_map_intCast_mul_mulVecLin_map_intCast_nonsing_inv [DecidableEq n] {K : Type*}
    [CommRing K] {A : Matrix n n ℤ} (hA : IsUnit A.det) :
    (A.map (Int.cast : ℤ → K)).mulVecLin * (A⁻¹.map (Int.cast : ℤ → K)).mulVecLin = 1 := by
  rw [Module.End.mul_eq_comp, ← mulVecLin_mul, ← Int.coe_castRingHom, ← Matrix.map_mul,
    A.mul_nonsing_inv hA, Matrix.map_one _ (map_zero _) (map_one _), mulVecLin_one,
    Module.End.one_eq_id]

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
    0 < (A *ᵥ y) i :=
  TauCeti.dotProduct_pos hA hy hy0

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
  simp [toLinProd, LinearEquiv.conj_apply_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Applying `toLinProd M` commutes with `finTwoArrowEquiv K` and `M.mulVec`. -/
theorem toLinProd_finTwoArrowEquiv {K : Type*} [CommSemiring K]
    (M : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K) :
    toLinProd M (finTwoArrowEquiv K v) = finTwoArrowEquiv K (M *ᵥ v) := by
  have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
  simp [toLinProd, LinearEquiv.conj_apply_apply, hv]

end ToLinProd

/-- Over a commutative ring without zero divisors, a `2 × 2` matrix fixing two vectors `![b, c]`
and `![d, e]` with `b * e - c * d ≠ 0` is the identity. -/
theorem eq_one_of_mulVec_eq_self_fin_two {R : Type*} [CommRing R] [NoZeroDivisors R]
    {N : Matrix (Fin 2) (Fin 2) R} {b c d e : R}
    (h₁ : N *ᵥ ![b, c] = ![b, c]) (h₂ : N *ᵥ ![d, e] = ![d, e]) (hdet : b * e - c * d ≠ 0) :
    N = 1 := by
  have e₁ := congrFun h₁ 0
  have e₂ := congrFun h₁ 1
  have e₃ := congrFun h₂ 0
  have e₄ := congrFun h₂ 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, cons_val_zero, cons_val_one]
    at e₁ e₂ e₃ e₄
  have h₀₀ : N 0 0 = 1 := mul_right_cancel₀ hdet (by linear_combination e * e₁ - c * e₃)
  have h₀₁ : N 0 1 = 0 := mul_right_cancel₀ hdet (by linear_combination b * e₃ - d * e₁)
  have h₁₀ : N 1 0 = 0 := mul_right_cancel₀ hdet (by linear_combination e * e₂ - c * e₄)
  have h₁₁ : N 1 1 = 1 := mul_right_cancel₀ hdet (by linear_combination b * e₄ - d * e₂)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₀₀, h₀₁, h₁₀, h₁₁]

/-- If `C = ρ * M.map g` for a ring homomorphism `g : R →+* S` and `M *ᵥ a = 0`, then
`C *ᵥ (g ∘ a) = 0`. -/
theorem mulVec_comp_eq_zero_of_eq_mul_map {l R S : Type*} [Fintype m] [Semiring R] [Semiring S]
    {g : R →+* S} {M : Matrix m n R} {ρ : Matrix l m S} {C : Matrix l n S} {a : n → R}
    (hC : C = ρ * M.map g) (ha : M *ᵥ a = 0) :
    C *ᵥ (g ∘ a) = 0 := by
  have hma : M.map g *ᵥ (g ∘ a) = 0 :=
    funext fun i ↦ by simp [← g.map_mulVec, ha]
  rw [hC, ← mulVec_mulVec, hma, mulVec_zero]

section Algebra

variable {R F : Type*} [CommSemiring R] [CommSemiring F] [Algebra R F]

/-- Mapping a vector over `R` into an `R`-algebra `F` commutes with scaling by `a : R`, which then
scales every matrix–vector product by `algebraMap R F a`. -/
theorem mulVec_algebraMap_smul (M : Matrix m n F) (a : R) (x : n → R) :
    (M *ᵥ fun j ↦ algebraMap R F ((a • x) j)) =
      algebraMap R F a • (M *ᵥ fun j ↦ algebraMap R F (x j)) := by
  rw [← mulVec_smul]
  congr 1
  funext j
  simp

/-- Moving a matrix `g` with entries in `K` across a ring homomorphism `φ : S →+* F` compatible with
`K → S` and `K → L → F`: the image under `φ` of `A * g` acts on `x` as the image of `A` acts on
`g x`. -/
theorem map_mul_map_algebraMap_mulVec {K L S l : Type*} [CommSemiring K] [CommSemiring L]
    [Semiring S] [Algebra K L] [Algebra K S] [Algebra L F] [Fintype m] (φ : S →+* F)
    (hφ : ∀ c : K, φ (algebraMap K S c) = algebraMap L F (algebraMap K L c))
    (A : Matrix l n S) (g : Matrix n m K) (x : m → L) :
    ((A * g.map (algebraMap K S)).map φ *ᵥ fun j ↦ algebraMap L F (x j)) =
      A.map φ *ᵥ fun j ↦ algebraMap L F ((g.map (algebraMap K L) *ᵥ x) j) := by
  have hg : (g.map (algebraMap K S)).map φ = (g.map (algebraMap K L)).map (algebraMap L F) := by
    ext i j
    simp [hφ]
  rw [Matrix.map_mul, hg, ← mulVec_mulVec]
  congr 1
  funext j
  exact (RingHom.map_mulVec (algebraMap L F) _ x j).symm

end Algebra


section PiCongrRight

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- The entrywise `σ`-semilinear equivalence `LinearEquiv.piCongrRightₛₗ` intertwines
`M.mulVecLin` and `(M.map σ).mulVecLin`. -/
theorem piCongrRightₛₗ_mulVecLin {R₁ R₂ m n : Type*} [CommSemiring R₁] [CommSemiring R₂]
    [Fintype n] (σ : R₁ ≃+* R₂) (M : Matrix m n R₁) (x : n → R₁) :
    LinearEquiv.piCongrRightₛₗ (fun _ : m ↦ σ.toSemilinearEquiv) (M.mulVecLin x) =
      (M.map σ).mulVecLin (LinearEquiv.piCongrRightₛₗ (fun _ : n ↦ σ.toSemilinearEquiv) x) := by
  funext i
  simp [Matrix.mulVec, dotProduct]

end PiCongrRight

/-- A matrix `A : Matrix m n R` maps `L_s(I) ⊆ Rⁿ` into `L_t(I) ⊆ Rᵐ` exactly when `A_{ab} ∈ I`
for `a ∈ t` and `b ∉ s`, where `L_s(I)` is the module of vectors whose coordinates in `s` lie in
`I`. -/
theorem map_mulVecLin_pi_le_pi_iff {R : Type*} [CommSemiring R] (A : Matrix m n R) {s : Set n}
    {t : Set m} {I : Ideal R} :
    (Submodule.pi s fun _ ↦ (I : Submodule R R)).map A.mulVecLin ≤
        Submodule.pi t (fun _ ↦ (I : Submodule R R)) ↔
      ∀ a ∈ t, ∀ b ∉ s, A a b ∈ I := by
  classical
  rw [Submodule.map_le_iff_le_comap]
  constructor
  · -- The basis vector `e_b` (`b ∉ s`) lies in `L_s(I)`; `A e_b` is the column `b` of `A`.
    intro h a ha b hb
    have hmem : (Pi.single b 1 : n → R) ∈ Submodule.pi s (fun _ ↦ (I : Submodule R R)) :=
      Submodule.mem_pi.mpr fun c hc ↦ by
        rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hc hb)]
        exact zero_mem _
    simpa using Submodule.mem_pi.mp (h hmem) a ha
  · -- `(A v)_a = ∑_b A_{ab} v_b`: `v_b ∈ I` for `b ∈ s`, and `A_{ab} ∈ I` for `a ∈ t`, `b ∉ s`.
    intro h v hv
    refine Submodule.mem_pi.mpr fun a ha ↦ ?_
    simp only [mulVecLin_apply, mulVec, dotProduct]
    refine Submodule.sum_mem I fun b _ ↦ ?_
    by_cases hb : b ∈ s
    · exact I.mul_mem_left _ (Submodule.mem_pi.mp hv b hb)
    · exact I.mul_mem_right _ (h a ha b hb)

end Matrix
