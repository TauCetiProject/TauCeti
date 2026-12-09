/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.Group.Pi.Lemmas
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.Data.Int.SumSquares

/-!
# Dot products

A family of `n` linear forms on `K ^ n`, written as coefficient vectors `l i` so that the `i`-th
form sends `x` to `l i ⬝ᵥ x`, is linearly independent exactly when the square matrix with rows
`l i` is invertible. Its kernel is then trivial, so the forms cannot all vanish at a nonzero point.

Relabelling the indices of a square matrix `M` along `e : I ≃ J` is an isometry of the pairing
`(u, v) ↦ u ⬝ᵥ M *ᵥ v`, and the sesquilinear form of a compression `Aᴴ * M * A` is that of `M`
pulled back along `A`; for `M = 1` this is the form of the Gram matrix `Aᴴ * A`. Hence the form
of `B - Gᴴ * A * G` is the form of `B` minus that of `A` pulled back along a rectangular `G`; for
`B = A` its value at `x` is the decrement of the form of `A` from `x` to `G *ᵥ x`.

When `A` scales `x` to a multiple of `x'` and `Aᵀ` scales `y'` to a multiple of `y`, the scalars
transform the dot products `x' ⬝ᵥ y'` and `x ⬝ᵥ y` into each other. For the character-lattice
matrix of a special isogeny acting on roots and coroots, this is the rule by which the Cartan
integers transform (R. Steinberg, *Endomorphisms of Linear Algebraic Groups*, §11).

Over a ring, the bilinear form of a matrix with its diagonal removed is the sum over
ordered off-diagonal index pairs.

For a matrix `J`, a vector orthogonal under `(u, v) ↦ u ⬝ᵥ J *ᵥ v`, or under the sesquilinear
`(u, v) ↦ star u ⬝ᵥ J *ᵥ v`, to every element of a set is orthogonal to its span. For a
self-adjoint unit `ρ`, the difference of two values of the sesquilinear form is `ρ` times a sum of
two values at the differences divided by `ρ`. A self-map preserving the sesquilinear form of an
invertible matrix is multiplication by an invertible matrix, hence surjective.

Over an ordered field, if the form of a symmetric matrix `M` is nonpositive at `z` and
`(M *ᵥ z) u < 0`, then a small push of `z` at the coordinate `u` makes the form negative.

Coordinate scaling by `s` changes a weighted pairing into the ordinary dot product when
`w z * s z ^ 2 = 1`. A family orthonormal for a weighted pairing satisfies the corresponding
sum-of-squares identity for every linear combination.

## Main results

* `Matrix.apply_last_eq_of_dotProduct_eq_zero`: if `w ⬝ᵥ v = 0` and the last coordinate of `w` is
  a unit, then the last coordinate of `v` is determined by its other coordinates.
* `Module.Dual.apply_prod_eq_dotProduct_add_mul`: a linear functional on `(ι → R) × R` is
  `(v, t) ↦ v ⬝ᵥ u + t * s`.
* `LinearIndependent.exists_dotProduct_ne_zero`: `n` linearly independent forms on `K ^ n` do not
  all vanish at a nonzero point.
* `Matrix.comp_equiv_symm_dotProduct_reindex_mulVec`: relabelling the indices is an isometry.
* `Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec`: the sesquilinear form of a compression
  `Aᴴ * M * A` is that of `M` pulled back along `A`.
* `Matrix.star_dotProduct_sub_conjTranspose_mul_mul_mulVec`: the sesquilinear form of
  `B - Gᴴ * A * G` is that of `B` minus that of `A` pulled back along `G`.
* `Matrix.star_mulVec_dotProduct_mulVec_of_conjTranspose_mul_eq`: if `Sᴴ * G = G * T`, then
  `star (S *ᵥ ξ) ⬝ᵥ (G *ᵥ η) = star ξ ⬝ᵥ (G *ᵥ (T *ᵥ η))`.
* `Matrix.dotProduct_transpose_mul_mul_mulVec`: the quadratic expression of a framed matrix
  `Pᵀ * N * P` at `x` is that of `N` at `P *ᵥ x`.
* `Matrix.star_dotProduct_conjTranspose_mul_mulVec`: the sesquilinear form of `Aᴴ * A` is the
  standard form pulled back along `A`.
* `Matrix.star_smul_dotProduct_smul`: `(c x)* (c y) = c c* (x* y)`.
* `Matrix.star_dotProduct_mulVec_self_mem_skewAdjoint`: `x* S x` is skew-adjoint for a
  skew-hermitian `S`.
* `Matrix.star_dotProduct_add_conjTranspose_mulVec`: the form of `A + Aᴴ` at `v` is
  `v* A v + star (v* A v)`.
* `TauCeti.dotProduct_mem`: a dot product of vectors with coordinates in a subsemiring lies in it.
* `Matrix.dotProduct_self_nonneg`: over an ordered ring `v ⬝ᵥ v` is nonnegative.
* `Matrix.dotProduct_mem_neg_one_zero_one_of_dotProduct_self_eq_two`: over an ordered ring, two
  vectors of squared length two with integral dot product, neither equal nor opposite, have dot
  product `-1`, `0` or `1`.
* `TauCeti.mem_signedCoordinateVectors_iff_dotProduct_self_eq_one`: the integral vectors of norm
  one are the signed
  coordinate vectors `±eₐ` (`TauCeti.signedCoordinateVectors`); there are `2 |ι|` of them and
  they sum to zero.
* `TauCeti.mul_dotProduct_eq_of_mulVec_eq_smul`: if `A *ᵥ x = a • x'` and `Aᵀ *ᵥ y' = b • y`,
  then `a * (x' ⬝ᵥ y') = b * (x ⬝ᵥ y)`.
* `TauCeti.exists_dotProduct_self_eq_one_dotProduct_eq_zero`: over a field in which `2 ≠ 0`,
  every unit vector of `K³` has an orthogonal unit vector.
* `Matrix.dotProduct_mulVec_eq_zero_of_mem_span`,
  `Matrix.star_dotProduct_mulVec_eq_zero_of_mem_span`: orthogonality to a set extends to its span.
* `Matrix.star_dotProduct_mulVec_sub_eq`: with `D₁ = (u - u') / ρ` and `D₂ = (v - v') / ρ` for a
  self-adjoint unit `ρ`, `⟨u, v⟩ - ⟨u', v'⟩ = ρ (⟨D₁, v⟩ + ⟨u', D₂⟩)`.
* `Matrix.IsSymm.exists_pos_dotProduct_mulVec_add_single_neg`: a nonpositive symmetric form at
  `z` becomes negative after a small push of `z` at a coordinate where `M *ᵥ z` is negative.
* `Matrix.surjective_of_isometry`: a self-map of `n → R` preserving the sesquilinear form of an
  invertible matrix is surjective.
* `Matrix.sum_mulVec_dotProduct`: `(∑ⱼ Aⱼ wⱼ) ⬝ᵥ u = ∑ⱼ wⱼ ⬝ᵥ Aⱼᵀ u` for a family of rectangular
  matrices `Aⱼ`.
-/

public section

open Matrix

/-- Scaling both arguments of the sesquilinear form `(x, y) ↦ star x ⬝ᵥ y` by `c` multiplies it
by `c * star c`. -/
theorem Matrix.star_smul_dotProduct_smul {n R : Type*} [Fintype n] [NonUnitalCommSemiring R]
    [StarMul R] (c : R) (x y : n → R) :
    star (c • x) ⬝ᵥ (c • y) = c * star c * (star x ⬝ᵥ y) := by
  simp only [dotProduct, Finset.mul_sum, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
  exact Finset.sum_congr rfl fun i _ ↦ by ac_rfl

/-- The zero-diagonal part of a matrix bilinear form is its sum over ordered off-diagonal pairs. -/
theorem Matrix.dotProduct_mulVec_sub_diagonal_eq_sum_offDiag {n 𝕜 : Type*}
    [Fintype n] [DecidableEq n] [Ring 𝕜] (A : Matrix n n 𝕜) (u v : n → 𝕜) :
    u ⬝ᵥ (A - diagonal A.diag) *ᵥ v =
      ∑ p ∈ (Finset.univ : Finset n).offDiag, u p.1 * A p.1 p.2 * v p.2 := by
  let f (p : n × n) := u p.1 * (A - diagonal A.diag) p.1 p.2 * v p.2
  have he : u ⬝ᵥ (A - diagonal A.diag) *ᵥ v =
      ∑ p ∈ (Finset.univ : Finset n) ×ˢ (Finset.univ : Finset n), f p := by
    rw [dot_mulVec_eq_sum_sum, Finset.sum_comm, Finset.sum_product]
  rw [he, ← Finset.sum_offDiag_eq_sum_product _ fun a _ ↦ by simp [f]]
  exact Finset.sum_congr rfl fun _ hp ↦ by
    simp only [f, Matrix.sub_apply, diagonal_apply_ne _ (Finset.mem_offDiag.mp hp).2.2, sub_zero]


/-- `n` linearly independent linear forms on `K ^ n` do not all vanish at a nonzero point. -/
theorem LinearIndependent.exists_dotProduct_ne_zero {K ι : Type*} [Field K] [Fintype ι]
    {l : ι → ι → K} (hl : LinearIndependent K l) {x : ι → K} (hx : x ≠ 0) :
    ∃ i, l i ⬝ᵥ x ≠ 0 := by
  classical
  have hinj : Function.Injective (Matrix.of l).mulVec := mulVec_injective_iff_isUnit.mpr <|
    (linearIndependent_row_iff_isUnit (A := Matrix.of l)).mp hl
  by_contra! h
  exact hx <| hinj <| by ext i; simpa [mulVec] using h i

/-- **Relabelling the vertices is an isometry**: for a relabelling `e : I ≃ J` of the indices of a
square matrix `M`, the vectors `u ∘ e.symm` and `v ∘ e.symm` pair under `M.reindex e e` as `u`
and `v` do under `M`. -/
theorem Matrix.comp_equiv_symm_dotProduct_reindex_mulVec {I J α : Type*} [Fintype I] [Fintype J]
    [NonUnitalNonAssocSemiring α] (e : I ≃ J) (M : Matrix I I α) (u v : I → α) :
    u ∘ e.symm ⬝ᵥ M.reindex e e *ᵥ (v ∘ e.symm) = u ⬝ᵥ M *ᵥ v := by
  simp [submatrix_mulVec_equiv, Function.comp_assoc]

/-- An entry of `Aᴴ * M * B` pairs the corresponding columns of `A` and `B` through `M`. -/
theorem Matrix.conjTranspose_mul_mul_apply {k l m n R : Type*} [Fintype k] [Fintype l]
    [NonUnitalSemiring R] [Star R] (A : Matrix k m R) (M : Matrix k l R) (B : Matrix l n R)
    (i : m) (j : n) : (Aᴴ * M * B) i j = star (A.col i) ⬝ᵥ (M *ᵥ B.col j) := by
  rw [Matrix.mul_assoc]
  calc
    (Aᴴ * (M * B)) i j = (Aᴴ i) ⬝ᵥ (M * B).col j := Matrix.mul_apply'
    _ = star (A.col i) ⬝ᵥ (M *ᵥ B.col j) := by
      rw [Matrix.col_mul_eq_mulVec_col]
      rfl

/-- The sesquilinear form of a compression `Aᴴ * M * A` is the form of `M` pulled back along `A`:
`star x ⬝ᵥ (Aᴴ * M * A) *ᵥ y = star (A *ᵥ x) ⬝ᵥ M *ᵥ (A *ᵥ y)`. -/
theorem Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec {k l α : Type*} [Fintype k]
    [Fintype l] [NonUnitalSemiring α] [StarRing α] (A : Matrix k l α) (M : Matrix k k α)
    (x y : l → α) : star x ⬝ᵥ (Aᴴ * M * A) *ᵥ y = star (A *ᵥ x) ⬝ᵥ M *ᵥ (A *ᵥ y) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, star_mulVec, dotProduct_mulVec]

/-- The sesquilinear form of `B - Gᴴ * A * G` is the form of `B` minus the form of `A` pulled back
along `G`. For `B = A` and `x = y`, it is the decrement of the form of `A` from `x` to `G *ᵥ x`. -/
theorem Matrix.star_dotProduct_sub_conjTranspose_mul_mul_mulVec {k l R : Type*} [Fintype k]
    [Fintype l] [NonUnitalRing R] [StarRing R] (A : Matrix k k R) (B : Matrix l l R)
    (G : Matrix k l R) (x y : l → R) :
    star x ⬝ᵥ (B - Gᴴ * A * G) *ᵥ y = star x ⬝ᵥ B *ᵥ y - star (G *ᵥ x) ⬝ᵥ A *ᵥ (G *ᵥ y) := by
  rw [sub_mulVec, dotProduct_sub, star_dotProduct_conjTranspose_mul_mul_mulVec]

/-- If `Sᴴ * G = G * T`, then `T` is the right adjoint of `S` for the sesquilinear form of `G`:
`star (S *ᵥ ξ) ⬝ᵥ (G *ᵥ η) = star ξ ⬝ᵥ (G *ᵥ (T *ᵥ η))`. -/
theorem Matrix.star_mulVec_dotProduct_mulVec_of_conjTranspose_mul_eq {n α : Type*} [Fintype n]
    [NonUnitalSemiring α] [StarRing α] {S G T : Matrix n n α} (h : Sᴴ * G = G * T)
    (ξ η : n → α) : star (S *ᵥ ξ) ⬝ᵥ (G *ᵥ η) = star ξ ⬝ᵥ (G *ᵥ (T *ᵥ η)) := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, h, mulVec_mulVec, dotProduct_mulVec]

/-- The quadratic expression of a framed matrix `Pᵀ N P` at `x` is that of `N` at `P x`. -/
theorem Matrix.dotProduct_transpose_mul_mul_mulVec {ι κ S : Type*} [CommSemiring S] [Fintype ι]
    [Fintype κ] (N : Matrix ι ι S) (P : Matrix ι κ S) (x : κ → S) :
    x ⬝ᵥ ((Pᵀ * N * P) *ᵥ x) = (P *ᵥ x) ⬝ᵥ (N *ᵥ (P *ᵥ x)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- The sesquilinear form of a Gram matrix `Aᴴ * A` is the form of the identity pulled back along
`A`: `star x ⬝ᵥ (Aᴴ * A) *ᵥ y = star (A *ᵥ x) ⬝ᵥ A *ᵥ y`. -/
theorem Matrix.star_dotProduct_conjTranspose_mul_mulVec {k l α : Type*} [Fintype k]
    [Fintype l] [NonUnitalSemiring α] [StarRing α] (A : Matrix k l α) (x y : l → α) :
    star x ⬝ᵥ (Aᴴ * A) *ᵥ y = star (A *ᵥ x) ⬝ᵥ A *ᵥ y := by
  rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

/-- The value `x* S x` of the sesquilinear form of a skew-hermitian matrix `S` on the diagonal
is skew-adjoint. -/
theorem Matrix.star_dotProduct_mulVec_self_mem_skewAdjoint {n α : Type*} [Fintype n] [Ring α]
    [StarRing α] {S : Matrix n n α} (hS : S ∈ skewAdjoint (Matrix n n α)) (x : n → α) :
    star x ⬝ᵥ S *ᵥ x ∈ skewAdjoint α := by
  rw [skewAdjoint.mem_iff, ← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec,
    ← star_eq_conjTranspose, skewAdjoint.mem_iff.1 hS, neg_mulVec, dotProduct_neg]

/-- The sesquilinear form of `A + Aᴴ` is the form of `A` plus its star:
`star v ⬝ᵥ (A + Aᴴ) *ᵥ v = star v ⬝ᵥ A *ᵥ v + star (star v ⬝ᵥ A *ᵥ v)`. Over `ℂ` this is
`2 Re (v* A v)`. -/
theorem Matrix.star_dotProduct_add_conjTranspose_mulVec {n α : Type*} [Fintype n]
    [NonUnitalSemiring α] [StarRing α] (A : Matrix n n α) (v : n → α) :
    star v ⬝ᵥ (A + Aᴴ) *ᵥ v = star v ⬝ᵥ A *ᵥ v + star (star v ⬝ᵥ A *ᵥ v) := by
  rw [add_mulVec, dotProduct_add, mulVec_conjTranspose, dotProduct_star, ← dotProduct_mulVec,
    star_star]

/-- A dot product of vectors whose coordinates lie in a set closed under addition and
multiplication, such as a subsemiring, lies in it. -/
theorem TauCeti.dotProduct_mem {n α S : Type*} [Fintype n] [Mul α] [AddCommMonoid α] [SetLike S α]
    [AddSubmonoidClass S α] [MulMemClass S α] {s : S} {v w : n → α} (hv : ∀ i, v i ∈ s)
    (hw : ∀ i, w i ∈ s) : v ⬝ᵥ w ∈ s :=
  sum_mem fun i _ ↦ mul_mem (hv i) (hw i)

/-- Over an ordered ring the dot product `v ⬝ᵥ v`, a sum of squares, is nonnegative. -/
@[simp]
theorem Matrix.dotProduct_self_nonneg {n R : Type*} [Fintype n] [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] (v : n → R) : 0 ≤ v ⬝ᵥ v :=
  Fintype.sum_nonneg fun i ↦ mul_self_nonneg (v i)

/-- **Cauchy–Schwarz** for the dot product over an ordered commutative semiring:
`(u ⬝ᵥ v)² ≤ (u ⬝ᵥ u) (v ⬝ᵥ v)`. -/
theorem Matrix.dotProduct_sq_le_dotProduct_self_mul_dotProduct_self {n R : Type*} [Fintype n]
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R] (u v : n → R) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- If `u ⬝ᵥ u ≤ Λ² (v ⬝ᵥ v)` with `Λ ≥ 0`, then `|v ⬝ᵥ u| ≤ Λ (v ⬝ᵥ v)`. -/
theorem Matrix.abs_dotProduct_le_mul_dotProduct_self_of_dotProduct_self_le {n R : Type*}
    [Fintype n] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {u v : n → R} {Λ : R}
    (hΛ : 0 ≤ Λ) (huv : u ⬝ᵥ u ≤ Λ ^ 2 * (v ⬝ᵥ v)) : |v ⬝ᵥ u| ≤ Λ * (v ⬝ᵥ v) := by
  have hv := dotProduct_self_nonneg v
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hΛ hv)
  calc (v ⬝ᵥ u) ^ 2 ≤ (v ⬝ᵥ v) * (u ⬝ᵥ u) :=
        dotProduct_sq_le_dotProduct_self_mul_dotProduct_self v u
    _ ≤ (v ⬝ᵥ v) * (Λ ^ 2 * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left huv hv
    _ = (Λ * (v ⬝ᵥ v)) ^ 2 := by ring

/-- A matrix whose entries are bounded by `M` in absolute value satisfies
`|B ξ|² ≤ #m #n M² |ξ|²`. -/
theorem Matrix.dotProduct_self_mulVec_le_of_abs_le {m n R : Type*} [Fintype m] [Fintype n]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {M : R} {B : Matrix m n R}
    (hB : ∀ p q, |B p q| ≤ M) (ξ : n → R) :
    (B *ᵥ ξ) ⬝ᵥ (B *ᵥ ξ) ≤ Fintype.card m * Fintype.card n * M ^ 2 * (ξ ⬝ᵥ ξ) := by
  have hrow (p : m) : (B *ᵥ ξ) p * (B *ᵥ ξ) p ≤ Fintype.card n * M ^ 2 * (ξ ⬝ᵥ ξ) := by
    have hsq : B p ⬝ᵥ B p ≤ Fintype.card n * M ^ 2 := by
      calc B p ⬝ᵥ B p ≤ ∑ _q : n, M ^ 2 := Finset.sum_le_sum fun q _ ↦ by
            rw [← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hB p q) 2
        _ = Fintype.card n * M ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (B *ᵥ ξ) p * (B *ᵥ ξ) p = (B p ⬝ᵥ ξ) ^ 2 := by rw [mulVec_apply, row_apply', sq]
      _ ≤ (B p ⬝ᵥ B p) * (ξ ⬝ᵥ ξ) := dotProduct_sq_le_dotProduct_self_mul_dotProduct_self _ _
      _ ≤ Fintype.card n * M ^ 2 * (ξ ⬝ᵥ ξ) :=
        mul_le_mul_of_nonneg_right hsq (dotProduct_self_nonneg ξ)
  calc (B *ᵥ ξ) ⬝ᵥ (B *ᵥ ξ) = ∑ p, (B *ᵥ ξ) p * (B *ᵥ ξ) p := by rw [dotProduct]
    _ ≤ ∑ _p : m, Fintype.card n * M ^ 2 * (ξ ⬝ᵥ ξ) := Finset.sum_le_sum fun p _ ↦ hrow p
    _ = Fintype.card m * Fintype.card n * M ^ 2 * (ξ ⬝ᵥ ξ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- **Two vectors of squared length two with integral dot product, neither equal nor opposite,
have dot product `-1`, `0` or `1`.** This is the analogue of `Matrix.PosDef.dotProduct_mulVec_cases`
for the standard dot product over an ordered ring, where `(v ∓ w) ⬝ᵥ (v ∓ w) = 4 ∓ 2 (v ⬝ᵥ w)` is
positive, so the integer `v ⬝ᵥ w` lies strictly between `-2` and `2`. -/
theorem Matrix.dotProduct_mem_neg_one_zero_one_of_dotProduct_self_eq_two {I R : Type*} [Fintype I]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {v w : I → R} (hv : v ⬝ᵥ v = 2)
    (hw : w ⬝ᵥ w = 2) (hvw : ∃ z : ℤ, v ⬝ᵥ w = z) (hne : v ≠ w) (hneg : v ≠ -w) :
    v ⬝ᵥ w ∈ ({-1, 0, 1} : Set R) := by
  obtain ⟨z, hz⟩ := hvw
  have hsub : 0 < (v - w) ⬝ᵥ (v - w) := (dotProduct_self_nonneg _).lt_of_ne'
    (dotProduct_self_eq_zero.not.mpr (sub_ne_zero.mpr hne))
  have hadd : 0 < (v + w) ⬝ᵥ (v + w) := (dotProduct_self_nonneg _).lt_of_ne'
    (dotProduct_self_eq_zero.not.mpr fun h ↦ hneg (eq_neg_of_add_eq_zero_left h))
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm w v, hv, hw, hz] at hsub
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm w v, hv, hw, hz] at hadd
  have hlt : z < 2 := by exact_mod_cast (by linarith : (z : R) < 2)
  have hgt : -2 < z := by exact_mod_cast (by linarith : (-2 : R) < z)
  rw [hz]
  obtain rfl | rfl | rfl : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  all_goals simp

namespace TauCeti

open Finset

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The `2 |ι|` **signed coordinate vectors** `±eₐ` of `ι → ℤ`: the integral vectors of norm one
(`TauCeti.mem_signedCoordinateVectors_iff_dotProduct_self_eq_one`). -/
def signedCoordinateVectors : Finset (ι → ℤ) :=
  univ.image (Pi.single · 1) ∪ univ.image (-Pi.single · 1)

variable {ι}

/-- A vector is a signed coordinate vector exactly when it is `eₐ` or `-eₐ`. -/
theorem mem_signedCoordinateVectors {v : ι → ℤ} :
    v ∈ signedCoordinateVectors ι ↔ ∃ a, v = Pi.single a 1 ∨ v = -Pi.single a 1 := by
  simp only [signedCoordinateVectors, mem_union, mem_image, mem_univ, true_and]
  exact ⟨fun h ↦ h.elim (fun ⟨a, ha⟩ ↦ ⟨a, .inl ha.symm⟩) fun ⟨a, ha⟩ ↦ ⟨a, .inr ha.symm⟩,
    fun ⟨a, ha⟩ ↦ ha.imp (fun h ↦ ⟨a, h.symm⟩) fun h ↦ ⟨a, h.symm⟩⟩

/-- **The signed coordinate vectors are the integral vectors of norm one.** -/
theorem mem_signedCoordinateVectors_iff_dotProduct_self_eq_one {v : ι → ℤ} :
    v ∈ signedCoordinateVectors ι ↔ v ⬝ᵥ v = 1 := by
  rw [mem_signedCoordinateVectors, ← sum_sq_eq_one_iff, dotProduct]
  simp only [sq]

/-- The zero vector is not a signed coordinate vector. -/
@[simp]
theorem zero_notMem_signedCoordinateVectors : (0 : ι → ℤ) ∉ signedCoordinateVectors ι := by
  rw [mem_signedCoordinateVectors_iff_dotProduct_self_eq_one, dotProduct_zero]
  exact zero_ne_one

/-- The coordinate vectors `eₐ` and the negated coordinate vectors `-e_b`, the two halves of the
signed coordinate vectors, are disjoint. -/
private theorem disjoint_image_single_image_neg_single :
    Disjoint (univ.image (Pi.single · 1) : Finset (ι → ℤ)) (univ.image (-Pi.single · 1)) := by
  simp only [disjoint_left, mem_image, mem_univ, true_and]
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  exact single_ne_neg_single (by decide) a b hb.symm

/-- There are `2 |ι|` signed coordinate vectors. -/
@[simp]
theorem card_signedCoordinateVectors : #(signedCoordinateVectors ι) = 2 * Fintype.card ι := by
  rw [signedCoordinateVectors, card_union_of_disjoint disjoint_image_single_image_neg_single]
  simp [card_image_of_injective _ (Pi.single_left_injective one_ne_zero),
    card_image_of_injective _ (neg_single_left_injective (one_ne_zero (α := ℤ))), two_mul]

/-- The signed coordinate vectors sum to zero. -/
@[simp]
theorem sum_signedCoordinateVectors : ∑ v ∈ signedCoordinateVectors ι, v = 0 := by
  rw [signedCoordinateVectors, sum_union disjoint_image_single_image_neg_single,
    sum_image (Pi.single_left_injective one_ne_zero).injOn,
    sum_image (neg_single_left_injective one_ne_zero).injOn]
  simp

end TauCeti

/-- **Scaling by a matrix and by its transpose transforms the dot product.** If `A` sends `x` to
`a • x'` and `Aᵀ` sends `y'` to `b • y`, then `a * (x' ⬝ᵥ y') = b * (x ⬝ᵥ y)`. For the
character-lattice matrix of a special isogeny, with `x = α_i`, `x' = α_{σ i}`, `y' = α_{σ j}^∨`,
`y = α_j^∨`, `a = ℓ i` and `b = ℓ j`, this is the rule
`ℓ i ⟨α_{σ i}, α_{σ j}^∨⟩ = ℓ j ⟨α_i, α_j^∨⟩` by which the Cartan integers transform. -/
theorem TauCeti.mul_dotProduct_eq_of_mulVec_eq_smul {m n R : Type*} [Fintype m] [Fintype n]
    [NonUnitalCommSemiring R] {A : Matrix m n R} {x y : n → R} {x' y' : m → R} {a b : R}
    (hx : A *ᵥ x = a • x') (hy : Aᵀ *ᵥ y' = b • y) :
    a * (x' ⬝ᵥ y') = b * (x ⬝ᵥ y) := by
  have key := dotProduct_transpose_mulVec A x y'
  rwa [hx, hy, dotProduct_comm x, dotProduct_comm y', smul_dotProduct, smul_dotProduct,
    dotProduct_comm y, eq_comm] at key

/-- If `w ⬝ᵥ v = 0` and `w (Fin.last n)` is a unit, then `v (Fin.last n)` is
`-(w (last))⁻¹ * ∑ i, w i.castSucc * v i.castSucc`. -/
theorem Matrix.apply_last_eq_of_dotProduct_eq_zero {n : ℕ} {R : Type*} [Ring R]
    {w v : Fin (n + 1) → R} (hv : w ⬝ᵥ v = 0)
    (hwunit : IsUnit (w (Fin.last n))) :
    v (Fin.last n) =
      -((hwunit.unit⁻¹ : Rˣ) : R) * ∑ i : Fin n, w i.castSucc * v i.castSucc := by
  simp only [dotProduct, Fin.sum_univ_castSucc] at hv
  calc v (Fin.last n) =
      ((hwunit.unit⁻¹ : Rˣ) : R) * (w (Fin.last n) * v (Fin.last n)) := by
        rw [← mul_assoc, hwunit.val_inv_mul, one_mul]
    _ = _ := by rw [eq_neg_of_add_eq_zero_right hv, mul_neg, neg_mul]

/-- Over a field in which `2 ≠ 0`, **every unit vector of the three-dimensional space has an
orthogonal unit vector**: the reflection exchanging a suitable standard basis vector `eᵢ` with `p`
carries another standard basis vector to one. -/
theorem TauCeti.exists_dotProduct_self_eq_one_dotProduct_eq_zero {K : Type*} [Field K]
    [NeZero (2 : K)] {p : Fin 3 → K} (hp : p ⬝ᵥ p = 1) : ∃ u, u ⬝ᵥ u = 1 ∧ p ⬝ᵥ u = 0 := by
  -- Some coordinate satisfies `p i ≠ 1`, as otherwise `p ⬝ᵥ p = 3`.
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 1 := by
    by_contra! h
    rw [dotProduct, Fin.sum_univ_three, h 0, h 1, h 2] at hp
    exact two_ne_zero (by linear_combination hp : (2 : K) = 0)
  obtain ⟨j, hj⟩ := exists_ne i
  have hi' : 1 - p i ≠ 0 := sub_ne_zero.mpr hi.symm
  -- The reflection exchanging `eᵢ` and `p` sends `eⱼ` to a unit vector orthogonal to `p`.
  refine ⟨Pi.single j 1 + (p j / (1 - p i)) • (Pi.single i 1 - p), ?_, ?_⟩
  · simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_sub,
      sub_dotProduct]
    simp only [single_one_dotProduct, dotProduct_single_one, Pi.single_eq_same,
      Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj.symm, hp, smul_eq_mul]
    field_simp
    ring
  · simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, dotProduct_single_one, hp,
      smul_eq_mul]
    field_simp
    ring

/-- A linear functional on `(ι → R) × R` is `(v, t) ↦ v ⬝ᵥ u + t * s`, where `u k` is its value at
`(Pi.single k 1, 0)` and `s` its value at `(0, 1)`. -/
theorem Module.Dual.apply_prod_eq_dotProduct_add_mul {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (f : Module.Dual R ((ι → R) × R)) (v : ι → R) (t : R) :
    f (v, t) = v ⬝ᵥ (fun k => f (Pi.single k 1, 0)) + t * f (0, 1) := by
  have hsplit : (v, t) = (v, 0) + t • ((0 : ι → R), (1 : R)) := by ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul]
  congr 1
  have := LinearMap.pi_apply_eq_sum_univ (f.comp (LinearMap.inl R (ι → R) R)) v
  simp only [LinearMap.comp_apply, LinearMap.inl_apply] at this
  rw [this, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul]
  congr 3
  ext l
  simp [Pi.single_apply, eq_comm]

/-- **Orthogonality extends to the span, on the right**: if `w ⬝ᵥ J *ᵥ v = 0` for every `v ∈ s`,
then `w ⬝ᵥ J *ᵥ u = 0` for every `u` in the span of `s`. -/
theorem Matrix.dotProduct_mulVec_eq_zero_of_mem_span {m n R : Type*} [Fintype m]
    [Fintype n] [CommSemiring R] {J : Matrix m n R} {s : Set (n → R)} {w : m → R} {u : n → R}
    (h : ∀ v ∈ s, w ⬝ᵥ J *ᵥ v = 0) (hu : u ∈ Submodule.span R s) : w ⬝ᵥ J *ᵥ u = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => simp [mulVec_add, dotProduct_add, hx, hy]
  | smul c x _ hx => simp [mulVec_smul, dotProduct_smul, hx]

/-- **Orthogonality extends to the span, on the left**: if `star v ⬝ᵥ J *ᵥ w = 0` for every
`v ∈ s`, then `star u ⬝ᵥ J *ᵥ w = 0` for every `u` in the span of `s`. -/
theorem Matrix.star_dotProduct_mulVec_eq_zero_of_mem_span {m n R : Type*} [Fintype m]
    [Fintype n] [CommSemiring R] [StarRing R] {J : Matrix m n R} {s : Set (m → R)} {w : n → R}
    {u : m → R}
    (h : ∀ v ∈ s, star v ⬝ᵥ J *ᵥ w = 0) (hu : u ∈ Submodule.span R s) :
    star u ⬝ᵥ J *ᵥ w = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => simp [add_dotProduct, hx, hy]
  | smul c x _ hx => simp [star_smul, smul_dotProduct, hx]

/-- If `w` is orthogonal to every element of `s`, then the form `star u ⬝ᵥ J *ᵥ w` takes the same
value at any two vectors `u` and `u'` that differ by an element of the span of `s`. -/
theorem Matrix.star_dotProduct_mulVec_eq_of_sub_mem_span {m n R : Type*} [Fintype m] [Fintype n]
    [CommRing R] [StarRing R] {J : Matrix m n R} {s : Set (m → R)} {w : n → R} {u u' : m → R}
    (h : ∀ v ∈ s, star v ⬝ᵥ J *ᵥ w = 0) (hu : u - u' ∈ Submodule.span R s) :
    star u ⬝ᵥ J *ᵥ w = star u' ⬝ᵥ J *ᵥ w := by
  have h0 := star_dotProduct_mulVec_eq_zero_of_mem_span h hu
  rwa [star_sub, sub_dotProduct, sub_eq_zero] at h0

/-- **The difference of two values of the form at nearby vectors**: for a self-adjoint unit `ρ`,
with `D₁ = (u - u') / ρ` and `D₂ = (v - v') / ρ`, `⟨u, v⟩ - ⟨u', v'⟩ = ρ (⟨D₁, v⟩ + ⟨u', D₂⟩)`,
where `⟨u, v⟩ = star u ⬝ᵥ J *ᵥ v`. -/
theorem Matrix.star_dotProduct_mulVec_sub_eq {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]
    [StarRing R] {J : Matrix m n R} {ρ : Rˣ} (hρ : IsSelfAdjoint (ρ : R)) (u u' : m → R)
    (v v' : n → R) :
    star u ⬝ᵥ J *ᵥ v - star u' ⬝ᵥ J *ᵥ v' =
      ρ * (star (((ρ⁻¹ : Rˣ) : R) • (u - u')) ⬝ᵥ J *ᵥ v +
        star u' ⬝ᵥ J *ᵥ (((ρ⁻¹ : Rˣ) : R) • (v - v'))) := by
  have hρ' := (hρ.of_mul_eq_one (Units.mul_inv ρ)).star_eq
  have h1 : (ρ : R) * ((ρ⁻¹ : Rˣ) : R) = 1 := Units.mul_inv ρ
  simp only [star_smul, hρ', star_sub, mulVec_smul, mulVec_sub, smul_dotProduct, dotProduct_smul,
    sub_dotProduct, dotProduct_sub, smul_eq_mul]
  linear_combination (-(star u ⬝ᵥ J *ᵥ v - star u' ⬝ᵥ J *ᵥ v')) * h1

/-- **A small push at a coordinate makes a nonpositive form negative.** If the form of a
symmetric matrix `M` over an ordered field is nonpositive at `z` and `(M *ᵥ z) u < 0`, then it is
negative at `z + ε • Pi.single u 1` for some `ε > 0`: the push changes the form by
`2 ε (M *ᵥ z) u + ε ^ 2 M u u`, which is negative for small `ε`. -/
theorem Matrix.IsSymm.exists_pos_dotProduct_mulVec_add_single_neg {n R : Type*} [Fintype n]
    [DecidableEq n] [Field R] [LinearOrder R] [IsStrictOrderedRing R] {M : Matrix n n R}
    (hM : M.IsSymm) {z : n → R} (hz : z ⬝ᵥ M *ᵥ z ≤ 0) {u : n} (hu : (M *ᵥ z) u < 0) :
    ∃ ε > (0 : R), (z + ε • Pi.single u 1) ⬝ᵥ M *ᵥ (z + ε • Pi.single u 1) < 0 := by
  have hform (ε : R) : (z + ε • Pi.single u 1) ⬝ᵥ M *ᵥ (z + ε • Pi.single u 1) =
      z ⬝ᵥ M *ᵥ z + 2 * ε * (M *ᵥ z) u + ε ^ 2 * (Pi.single u 1 ⬝ᵥ M *ᵥ Pi.single u 1) := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    rw [hM.dotProduct_mulVec_comm (x := z) (y := Pi.single u 1), single_one_dotProduct u (M *ᵥ z)]
    ring
  set r := (M *ᵥ z) u
  set b := Pi.single u (1 : R) ⬝ᵥ M *ᵥ Pi.single u 1
  set ε := -r / (|b| + 1)
  have hε : 0 < ε := div_pos (neg_pos.mpr hu) (by positivity)
  have hεb : ε * |b| ≤ -r := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg b, neg_pos.mpr hu]
  refine ⟨ε, hε, ?_⟩
  rw [hform]
  have : ε ^ 2 * b ≤ ε * (-r) := by
    calc ε ^ 2 * b ≤ ε ^ 2 * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) (sq_nonneg ε)
      _ = ε * (ε * |b|) := by ring
      _ ≤ ε * (-r) := mul_le_mul_of_nonneg_left hεb hε.le
  nlinarith

/-- **A map preserving a nondegenerate sesquilinear form is surjective**: if `J` is invertible
and `T : (n → R) → (n → R)` satisfies `star (T u) ⬝ᵥ J *ᵥ T v = star u ⬝ᵥ J *ᵥ v` for all `u v`,
then `T` is surjective (it is multiplication by an invertible matrix). -/
theorem Matrix.surjective_of_isometry {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [StarRing R] {J : Matrix n n R} (hJ : IsUnit J.det) {T : (n → R) → (n → R)}
    (hiso : ∀ u v, star (T u) ⬝ᵥ J *ᵥ T v = star u ⬝ᵥ J *ᵥ v) : Function.Surjective T := by
  let M : Matrix n n R := of fun i j ↦ T (Pi.single j 1) i
  have hM : ∀ v, (Mᴴ * J) *ᵥ T v = J *ᵥ v := fun v ↦ by
    ext i; rw [← mulVec_mulVec]
    simpa [M, dotProduct, mulVec, Pi.single_apply, apply_ite star] using hiso (Pi.single i 1) v
  have hMJM : Mᴴ * J * M = J := by
    ext i j; rw [Matrix.mul_apply]
    simpa [M, mulVec, dotProduct, Pi.single_apply] using congrFun (hM (Pi.single j 1)) i
  have hdetM : IsUnit M.det ∧ IsUnit Mᴴ.det := by
    have h1 : Mᴴ.det * M.det = 1 := hJ.mul_left_cancel <| by
      simpa [det_mul, mul_assoc, mul_left_comm, mul_comm] using congrArg det hMJM
    exact ⟨isUnit_iff_exists_inv'.mpr ⟨Mᴴ.det, h1⟩, isUnit_iff_exists_inv.mpr ⟨M.det, h1⟩⟩
  have hMJ : IsUnit (Mᴴ * J).det := by rw [det_mul]; exact hdetM.2.mul hJ
  have hT : ∀ v, T v = M *ᵥ v := fun v ↦ by
    have h : (Mᴴ * J) *ᵥ T v = (Mᴴ * J) *ᵥ (M *ᵥ v) := by rw [hM, mulVec_mulVec, hMJM]
    simpa [mulVec_mulVec, nonsing_inv_mul _ hMJ, nonsing_inv_mul_cancel_left _ _ hMJ] using
      congrArg ((Mᴴ * J)⁻¹ *ᵥ ·) h
  intro ζ; exact ⟨M⁻¹ *ᵥ ζ, by rw [hT, mulVec_mulVec, mul_nonsing_inv _ hdetM.1, one_mulVec]⟩

/-- Pairing a sum `∑ⱼ Aⱼ wⱼ` of images under a family of rectangular matrices `Aⱼ` with a vector
`u` gives the sum of the pairings `wⱼ ⬝ᵥ Aⱼᵀ u`. -/
theorem Matrix.sum_mulVec_dotProduct {ι n R : Type*} [Fintype ι] [Fintype n] {m : ι → Type*}
    [∀ j, Fintype (m j)] [CommSemiring R] (A : ∀ j, Matrix n (m j) R) (w : ∀ j, m j → R)
    (u : n → R) : (∑ j, A j *ᵥ w j) ⬝ᵥ u = ∑ j, w j ⬝ᵥ ((A j)ᵀ *ᵥ u) := by
  rw [sum_dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [dotProduct_comm, dotProduct_transpose_mulVec]

namespace TauCeti

/-- Coordinate scaling with `w z * s z ^ 2 = 1` turns the weighted pairing of the scaled
vectors into the ordinary pairing of the original vectors. -/
theorem sum_weight_mul_mul_of_mul_sq_eq_one {n R : Type*} [Fintype n] [CommSemiring R]
    {w s : n → R} (hs : ∀ z, w z * s z ^ 2 = 1) (u v : n → R) :
    ∑ z, w z * (s z * u z) * (s z * v z) = ∑ z, u z * v z := by
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  calc
    w z * (s z * u z) * (s z * v z) = (w z * s z ^ 2) * (u z * v z) := by ring
    _ = u z * v z := by rw [hs, one_mul]

/-- The weighted sum of squares of a linear combination of weighted orthonormal vectors
is the sum of squares of its coefficients. Completeness and positivity are not required. -/
theorem sum_weight_mul_sq_eq_sum_sq {n ι R : Type*} [Fintype n] [Fintype ι] [DecidableEq ι]
    [CommSemiring R] {w : n → R} {ψ : ι → n → R}
    (hψ : ∀ j l, ∑ z, w z * ψ j z * ψ l z = if j = l then 1 else 0) (c : ι → R) :
    ∑ z, w z * (∑ j, c j * ψ j z) ^ 2 = ∑ j, c j ^ 2 := by
  calc
    _ = ∑ z, ∑ j, ∑ l, c j * c l * (w z * ψ j z * ψ l z) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ j, ∑ l, c j * c l * ∑ z, w z * ψ j z * ψ l z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = ∑ j, c j ^ 2 := by simp [hψ, sq]

end TauCeti
