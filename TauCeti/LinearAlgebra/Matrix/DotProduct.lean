/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Star.Rat
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Group.Pi.Lemmas
import TauCeti.Data.Int.SumSquares
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# Dot products

This file collects sesquilinear, linear-algebraic, and order-theoretic results for the matrix dot
product `v ⬝ᵥ w` beyond the elementary algebraic identities and inequalities in
`TauCeti.Data.Matrix.DotProduct`.

The sesquilinear forms of framed matrices `Aᴴ * M * B` and `Aᴴ * B` pull back along the outer
factors. Hence the form of `B - Gᴴ * A * G` is the form of `B` minus that of `A` pulled back along a
rectangular `G`; for `B = A` its value at `x` is the decrement of the form of `A` from `x` to `G *ᵥ
x`. In particular, for a scaled tight frame, `c • (Aᴴ * diagonal m * A) = 1`, the standard form is
the weighted sum of the row-wise forms. When `A` scales `x` to a multiple of `x'` and `Aᵀ` scales
`y'` to a multiple of `y`, the scalars transform the dot products `x' ⬝ᵥ y'` and `x ⬝ᵥ y` into each
other; for the character-lattice matrix of a special isogeny acting on roots and coroots, this is
the rule by which the Cartan integers transform (R. Steinberg, *Endomorphisms of Linear Algebraic
Groups*, §11).

For a self-adjoint unit `ρ`, the difference of two values of the sesquilinear form
`(u, v) ↦ star u ⬝ᵥ J *ᵥ v` is `ρ` times a sum of two values at the differences divided by `ρ`. A
self-map preserving the sesquilinear form of an invertible matrix is multiplication by an
invertible matrix, hence bijective.

A linearly independent family of linear forms `l : ι → ι → K` over a commutative semiring,
indexed by the same finite type `ι` as the coordinates, cannot all vanish at a nonzero point.
Orthogonality to a set under `w ⬝ᵥ ·`, `w ⬝ᵥ J *ᵥ ·`, or `star · ⬝ᵥ w` extends to its span. In
particular, if the pairing `(u, v) ↦ star u ⬝ᵥ J *ᵥ v` of a rectangular matrix vanishes on two
sets, then for a ring homomorphism `f` commuting with `star` the pairing of `J.map f` vanishes on
the spans of their images. Over a
field in which `2 ≠ 0`, every unit vector in a space of dimension at least two has an orthogonal
unit vector.

Over a strictly linearly ordered commutative ring, `u ⬝ᵥ u ≤ Λ² (v ⬝ᵥ v)` with `0 ≤ Λ` gives
`|v ⬝ᵥ u| ≤ Λ (v ⬝ᵥ v)`, and two vectors of squared length two with integral dot product, neither
equal nor opposite, have dot product `-1`, `0`, or `1`. Over a linearly ordered field, if the form
of a symmetric matrix `M` is nonpositive at `z` and `(M *ᵥ z) u < 0`, then a small push of `z` at
the coordinate `u` makes the form negative. Lower bounds `λ |ξ|² ≤ ξ ⬝ᵥ A *ᵥ ξ`,
`|b *ᵥ ξ|² ≤ K² |ξ|²` and `-γ |v|² ≤ v ⬝ᵥ c *ᵥ v` give, for every `ε > 0`, the lower bound
`(λ - ε) |ξ|² - (K²/(4ε) + γ) |v|²` on `ξ ⬝ᵥ A *ᵥ ξ + v ⬝ᵥ b *ᵥ ξ + v ⬝ᵥ c *ᵥ v`, by Young's
inequality on the cross term.

## Main results

* `TauCeti.dotProduct_mem`: a dot product of vectors with coordinates in a subsemiring lies in it.
* `TauCeti.mul_dotProduct_eq_of_mulVec_eq_smul`: if `A *ᵥ x = a • x'` and `Aᵀ *ᵥ y' = b • y`,
  then `a * (x' ⬝ᵥ y') = b * (x ⬝ᵥ y)`.
* `Matrix.dotProduct_smul_transpose_mul_self_mulVec`: the quadratic form of `a • (Xᵀ * X)`
  is `a` times the sum of squares of the entries of `X *ᵥ v`.
* `Matrix.star_smul_dotProduct_smul`: `(c x)* (c y) = c c* (x* y)`.
* `Matrix.star_smul_add_smul_dotProduct_mulVec_smul_add_smul`: the four-term expansion of the
  sesquilinear form `⟨u, v⟩ = star u ⬝ᵥ K *ᵥ v` at `u = a • x + b • y`, `v = a' • x' + b' • y'`.
* `Matrix.conjTranspose_mul_mul_apply`: an entry of `Aᴴ * M * B` pairs columns of `A` and `B`
  through `M`.
* `Matrix.conjTranspose_mul_mul_eq_iff_of_unique`: for a single column `X`, the Gram equation
  `Xᴴ * G * X = B` is the equation `star v ⬝ᵥ G *ᵥ v = b` on the column `v` and entry `b`.
* `Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec`: the sesquilinear form of `Aᴴ * M * B`
  pulls back to `M` along `A` and `B`.
* `Matrix.star_dotProduct_submatrix_mulVec`: the form of a principal submatrix along an injection
  is the form on the extensions by zero.
* `Matrix.star_dotProduct_eq_sum_of_smul_conjTranspose_mul_diagonal_mul_eq_one`: if
  `c • (Aᴴ * diagonal m * A) = 1` (a scaled tight frame), the standard form is the weighted sum of
  the row-wise forms.
* `Matrix.star_dotProduct_sub_conjTranspose_mul_mul_mulVec`: the sesquilinear form of
  `B - Gᴴ * A * G` is that of `B` minus that of `A` pulled back along `G`.
* `Matrix.star_dotProduct_conjTranspose_mul_mulVec`: the sesquilinear form of `Aᴴ * B` pulls back
  the standard form along `A` and `B`.
* `Matrix.star_mulVec_dotProduct`: moving a matrix across `⟨x, y⟩ = star x ⬝ᵥ y` replaces it
  by its conjugate transpose.
* `Matrix.IsHermitian.star_pow_mulVec_dotProduct_pow_mulVec`: for Hermitian `M`,
  `⟨M^i x, M^j y⟩ = ⟨x, M^(i+j) y⟩`.
* `Matrix.star_dotProduct_inv_mul_conjTranspose_mulVec`: the form `u* (C Cᴴ)⁻¹ v` is the
  standard inner product of `C⁻¹ u` and `C⁻¹ v`, for every square `C`.
* `Matrix.star_mulVec_dotProduct_mulVec_of_conjTranspose_mul_eq`: if `Sᴴ * G₁ = G₂ * T`, then
  `star (S *ᵥ ξ) ⬝ᵥ (G₁ *ᵥ η) = star ξ ⬝ᵥ (G₂ *ᵥ (T *ᵥ η))`.
* `Matrix.IsHermitian.star_dotProduct_mulVec_eq_mul_conjTranspose_of_mul_eq_smul_one`: if `G₂` is
  Hermitian, `G₂ * C = Tᴴ * G₁`, and `T * C = c • 1`, then
  `star (C *ᵥ y) ⬝ᵥ G₂ *ᵥ (C *ᵥ y) = c * (star y ⬝ᵥ G₁ᴴ *ᵥ y)`.
* `Matrix.star_dotProduct_mulVec_self_mem_skewAdjoint`: `x* S x` is skew-adjoint for a
  skew-hermitian `S`.
* `Matrix.star_dotProduct_add_conjTranspose_mulVec`: the form of `A + Aᴴ` at `v` is
  `v* A v + star (v* A v)`.
* `Matrix.star_dotProduct_mulVec_star`: `star (y ψ x*) = x ψᴴ y*`.
* `Matrix.dotProduct_add_zsmul_conjTranspose_mulVec_star_self`: the form of `ψ + z • ψᴴ` at
  `x` is `a + z • star a` for `a = x ψ x*`.
* `Matrix.star_dotProduct_mulVec_sub_eq`: with `D₁ = (u - u') / ρ` and `D₂ = (v - v') / ρ` for a
  self-adjoint unit `ρ`, `⟨u, v⟩ - ⟨u', v'⟩ = ρ (⟨D₁, v⟩ + ⟨u', D₂⟩)`.
* `Matrix.bijective_of_isometry`: a self-map of `n → R` preserving the sesquilinear form of an
  invertible matrix is bijective.
* `Matrix.isUnit_of_anisotropic`: a matrix with no nonzero isotropic vector is invertible.
* `Matrix.apply_last_eq_of_dotProduct_eq_zero`: if `w ⬝ᵥ v = 0` and the last coordinate of `w` is
  a unit, then the last coordinate of `v` is determined by its other coordinates.
* `Module.Dual.apply_prod_eq_dotProduct_add_mul`: a linear functional on `(ι → R) × R` is
  `(v, t) ↦ v ⬝ᵥ u + t * s`.
* `LinearIndependent.exists_dotProduct_ne_zero`: a linearly independent family of forms
  `l : ι → ι → K` over a commutative semiring, indexed by the same finite type `ι` as the
  coordinates, does not all vanish at any nonzero point.
* `Matrix.dotProduct_eq_zero_of_mem_span`, `Matrix.dotProduct_mulVec_eq_zero_of_mem_span`,
  `Matrix.star_dotProduct_eq_zero_of_mem_span`, `Matrix.star_dotProduct_eq_of_sub_mem_span`:
  orthogonality to a set extends to its span.
* `Matrix.star_dotProduct_eq_zero_of_mem_sup_span`: orthogonality to a submodule `K` and to a set
  `s` extends to `K ⊔ span R s`.
* `RingHom.star_dotProduct_map_mulVec_eq_zero_of_mem_span`: if the pairing of `J` vanishes on
  `s × t`, the pairing of `J.map f` vanishes on the spans of their images under a ring
  homomorphism `f` commuting with `star`.
* `RingHom.map_star_dotProduct_map_rat_mulVec`: a ring homomorphism `σ : R →+* S` carries the
  sesquilinear pairing of a rational matrix `Q` to the pairing on the `(star ∘ σ ∘ star)`-twist
  and `σ`-twist.
* `TauCeti.exists_dotProduct_self_eq_one_dotProduct_eq_zero`: over a field in which `2 ≠ 0`,
  every unit vector in a space of dimension at least two has an orthogonal unit vector.
* `Matrix.abs_dotProduct_le_mul_dotProduct_self_of_dotProduct_self_le`: over a strictly linearly
  ordered commutative ring, `u ⬝ᵥ u ≤ Λ² (v ⬝ᵥ v)` with `0 ≤ Λ` implies `|v ⬝ᵥ u| ≤ Λ (v ⬝ᵥ v)`.
* `Matrix.dotProduct_mem_neg_one_zero_one_of_dotProduct_self_eq_two`: over a strictly linearly
  ordered commutative ring, two vectors of squared length two with integral dot product, neither
  equal nor opposite, have dot product `-1`, `0` or `1`.
* `Matrix.IsSymm.dotProduct_col`: the dot product with a column of a symmetric matrix is an entry
  of the matrix-vector product.
* `Matrix.IsSymm.exists_pos_dotProduct_mulVec_add_single_neg`: over a linearly ordered field, a
  nonpositive symmetric form at `z` becomes negative after a small push of `z` at a coordinate
  where `M *ᵥ z` is negative.
* `Matrix.sub_le_dotProduct_mulVec_add_dotProduct_mulVec_add_dotProduct_mulVec`: over a linearly
  ordered field, Young's inequality bounds the block quadratic form
  `ξ ⬝ᵥ A *ᵥ ξ + v ⬝ᵥ b *ᵥ ξ + v ⬝ᵥ c *ᵥ v` below by `(λ - ε) |ξ|² - (K²/(4ε) + γ) |v|²`.
* `TauCeti.mem_signedCoordinateVectors_iff_dotProduct_self_eq_one`: the integral vectors of norm
  one are the signed coordinate vectors `±eₐ` (`TauCeti.signedCoordinateVectors`); there are
  `2 |ι|` of them and they sum to zero.
* `TauCeti.exists_eq_single_sub_or_add_or_neg_add_of_dotProduct_self_eq_two`: the integral vectors
  of norm two are `eₐ - e_b`, `eₐ + e_b` and `-(eₐ + e_b)`, for `a ≠ b`.

## References

* The weighted frame identity is adapted from TauCetiProject/TauCeti#50680 by sqrt-of-2, a port
  of `New.Parameters.sum_pullForm_resolutionLinearForm_apply` in
  [grh-lean, `TightFrames.lean` at `72fead1`][tight-frames] (Apache 2.0, Copyright 2026
  Anthropic, PBC).

[tight-frames]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/TightFrames.lean
-/

public section

open Matrix

/-! ### Algebraic and scaling identities -/

/-- A dot product of vectors whose coordinates lie in a set closed under addition and
multiplication, such as a subsemiring, lies in it. -/
theorem TauCeti.dotProduct_mem {n α S : Type*} [Fintype n] [Mul α] [AddCommMonoid α] [SetLike S α]
    [AddSubmonoidClass S α] [MulMemClass S α] {s : S} {v w : n → α} (hv : ∀ i, v i ∈ s)
    (hw : ∀ i, w i ∈ s) : v ⬝ᵥ w ∈ s :=
  sum_mem fun i _ ↦ mul_mem (hv i) (hw i)

/-- For a set closed under addition, multiplication and the involution, such as a star-stable
subring, the sesquilinear form of a matrix with entries in the set takes values in it at vectors
with coordinates in it. -/
theorem Matrix.star_dotProduct_mulVec_mem {m n α S : Type*} [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring α] [Star α] [SetLike S α] [AddSubmonoidClass S α] [MulMemClass S α]
    {s : S} (hs : ∀ x ∈ s, star x ∈ s) {J : Matrix m n α} (hJ : ∀ i j, J i j ∈ s) {v : m → α}
    {w : n → α} (hv : ∀ i, v i ∈ s) (hw : ∀ i, w i ∈ s) : star v ⬝ᵥ J *ᵥ w ∈ s :=
  TauCeti.dotProduct_mem (fun i ↦ hs _ (hv i)) fun i ↦ TauCeti.dotProduct_mem (hJ i) hw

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

/-- The quadratic form of a scaled column Gram matrix is the scaled sum of squares of the
coordinates of the image vector. -/
theorem Matrix.dotProduct_smul_transpose_mul_self_mulVec {m n R : Type*} [Fintype m] [Fintype n]
    [CommSemiring R] (X : Matrix m n R) (a : R) (v : n → R) :
    v ⬝ᵥ (a • (Xᵀ * X)) *ᵥ v = a * ∑ i, (X *ᵥ v) i ^ 2 := by
  rw [smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_transpose_mulVec]
  simp [dotProduct, sq]

/-- The dot product of `v` with a column of a symmetric matrix `A` is the corresponding entry of
`A *ᵥ v`. -/
theorem Matrix.IsSymm.dotProduct_col {n R : Type*} [Fintype n] [NonUnitalCommSemiring R]
    {A : Matrix n n R} (hA : A.IsSymm) (v : n → R) (k : n) : v ⬝ᵥ A.col k = (A *ᵥ v) k := by
  rw [dotProduct_comm, ← row_transpose, hA.eq, mulVec_apply]

/-! ### Sesquilinear and star identities -/

/-- Scaling both arguments of the sesquilinear form `(x, y) ↦ star x ⬝ᵥ y` by `c` multiplies it
by `c * star c`. -/
theorem Matrix.star_smul_dotProduct_smul {n R : Type*} [Fintype n] [NonUnitalCommSemiring R]
    [StarMul R] (c : R) (x y : n → R) :
    star (c • x) ⬝ᵥ (c • y) = c * star c * (star x ⬝ᵥ y) := by
  simp only [dotProduct, Finset.mul_sum, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
  exact Finset.sum_congr rfl fun i _ ↦ by ac_rfl

/-- **Expansion of a sesquilinear form at linear combinations of two vectors**: for
`⟨u, v⟩ = star u ⬝ᵥ K *ᵥ v`, the value `⟨a • x + b • y, a' • x' + b' • y'⟩` is the sum of
`star a * a' * ⟨x, x'⟩`, `star a * b' * ⟨x, y'⟩`, `star b * a' * ⟨y, x'⟩` and
`star b * b' * ⟨y, y'⟩`. -/
theorem Matrix.star_smul_add_smul_dotProduct_mulVec_smul_add_smul {m n R : Type*} [Fintype m]
    [Fintype n] [CommSemiring R] [StarRing R] (K : Matrix m n R) (a b a' b' : R) (x y : m → R)
    (x' y' : n → R) :
    star (a • x + b • y) ⬝ᵥ K *ᵥ (a' • x' + b' • y') =
      star a * a' * (star x ⬝ᵥ K *ᵥ x') + star a * b' * (star x ⬝ᵥ K *ᵥ y') +
      star b * a' * (star y ⬝ᵥ K *ᵥ x') + star b * b' * (star y ⬝ᵥ K *ᵥ y') := by
  simp only [star_add, star_smul, add_dotProduct, smul_dotProduct, mulVec_add, mulVec_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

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

/-- For a singleton column index type, the Gram equation `Xᴴ * G * X = B` is the equation
`star v ⬝ᵥ G *ᵥ v = B default default` on the column `v` of `X`. -/
theorem Matrix.conjTranspose_mul_mul_eq_iff_of_unique {m n R : Type*} [Fintype m] [Unique n]
    [NonUnitalSemiring R] [Star R] (X : Matrix m n R) (G : Matrix m m R) (B : Matrix n n R) :
    Xᴴ * G * X = B ↔ star (X.col default) ⬝ᵥ G *ᵥ X.col default = B default default := by
  rw [← conjTranspose_mul_mul_apply]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  ext i j
  rwa [Unique.eq_default i, Unique.eq_default j]

/-- The sesquilinear form of a framed matrix `Aᴴ * M * B` pulls back the form of `M` along `A` and
`B`: `star x ⬝ᵥ (Aᴴ * M * B) *ᵥ y = star (A *ᵥ x) ⬝ᵥ M *ᵥ (B *ᵥ y)`. -/
theorem Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec {k₁ k₂ l₁ l₂ α : Type*}
    [Fintype k₁] [Fintype k₂] [Fintype l₁] [Fintype l₂] [NonUnitalSemiring α] [StarRing α]
    (A : Matrix k₁ l₁ α) (M : Matrix k₁ k₂ α) (B : Matrix k₂ l₂ α) (x : l₁ → α) (y : l₂ → α) :
    star x ⬝ᵥ (Aᴴ * M * B) *ᵥ y = star (A *ᵥ x) ⬝ᵥ M *ᵥ (B *ᵥ y) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, star_mulVec, dotProduct_mulVec]

/-- The form of a principal submatrix `M.submatrix e e`, along an injective `e`, is the form of `M`
on the extensions by zero: `star v ⬝ᵥ M.submatrix e e *ᵥ v = star v' ⬝ᵥ M *ᵥ v'` for
`v' = Function.extend e v 0`. -/
theorem Matrix.star_dotProduct_submatrix_mulVec {p q α : Type*} [Fintype p] [Fintype q]
    [Semiring α] [StarRing α] {e : q → p} (he : Function.Injective e) (M : Matrix p p α)
    (v : q → α) :
    star v ⬝ᵥ M.submatrix e e *ᵥ v =
      star (Function.extend e v 0) ⬝ᵥ M *ᵥ Function.extend e v 0 := by
  classical
  have h := conjTranspose_submatrix_id_mul_mul_submatrix_id (1 : Matrix p p α) M e
  rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h
  rw [← one_mulVec (Function.extend e v 0), mulVec_extend_zero he,
    ← star_dotProduct_conjTranspose_mul_mul_mulVec, h]

/-- **The weighted frame identity.** If `c • (Aᴴ * diagonal m * A) = 1`, so that the rows of `A`
form a scaled tight frame with weights `m`, then
`star x ⬝ᵥ y = ∑ i, c * (m i * (star ((A *ᵥ x) i) * (A *ᵥ y) i))`. -/
theorem Matrix.star_dotProduct_eq_sum_of_smul_conjTranspose_mul_diagonal_mul_eq_one
    {ι n R : Type*} [Fintype ι] [Fintype n] [DecidableEq ι] [DecidableEq n] [CommSemiring R]
    [StarRing R] {A : Matrix ι n R} {m : ι → R} {c : R} (hA : c • (Aᴴ * diagonal m * A) = 1)
    (x y : n → R) : star x ⬝ᵥ y = ∑ i, c * (m i * (star ((A *ᵥ x) i) * (A *ᵥ y) i)) := by
  conv_lhs => rw [← one_mulVec y, ← hA, smul_mulVec, dotProduct_smul,
    star_dotProduct_conjTranspose_mul_mul_mulVec]
  simp only [smul_eq_mul, dotProduct, mulVec_diagonal, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The sesquilinear form of `B - Gᴴ * A * G` is the form of `B` minus the form of `A` pulled back
along `G`. For `B = A` and `x = y`, it is the decrement of the form of `A` from `x` to `G *ᵥ x`. -/
theorem Matrix.star_dotProduct_sub_conjTranspose_mul_mul_mulVec {k l R : Type*} [Fintype k]
    [Fintype l] [NonUnitalRing R] [StarRing R] (A : Matrix k k R) (B : Matrix l l R)
    (G : Matrix k l R) (x y : l → R) :
    star x ⬝ᵥ (B - Gᴴ * A * G) *ᵥ y = star x ⬝ᵥ B *ᵥ y - star (G *ᵥ x) ⬝ᵥ A *ᵥ (G *ᵥ y) := by
  rw [sub_mulVec, dotProduct_sub, star_dotProduct_conjTranspose_mul_mul_mulVec]

/-- The sesquilinear form of `Aᴴ * B` pulls back the standard form along `A` and `B`:
`star x ⬝ᵥ (Aᴴ * B) *ᵥ y = star (A *ᵥ x) ⬝ᵥ B *ᵥ y`. -/
theorem Matrix.star_dotProduct_conjTranspose_mul_mulVec {k l₁ l₂ α : Type*} [Fintype k]
    [Fintype l₁] [Fintype l₂] [NonUnitalSemiring α] [StarRing α] (A : Matrix k l₁ α)
    (B : Matrix k l₂ α) (x : l₁ → α) (y : l₂ → α) :
    star x ⬝ᵥ (Aᴴ * B) *ᵥ y = star (A *ᵥ x) ⬝ᵥ B *ᵥ y := by
  rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

/-- Moving a matrix across the form `⟨x, y⟩ = star x ⬝ᵥ y` replaces it by its conjugate transpose:
`star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Mᴴ *ᵥ y)`. -/
theorem Matrix.star_mulVec_dotProduct {m n α : Type*} [Fintype m] [Fintype n]
    [NonUnitalSemiring α] [StarRing α] (M : Matrix m n α) (x : n → α) (y : m → α) :
    star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Mᴴ *ᵥ y) := by
  rw [star_mulVec, ← dotProduct_mulVec]

/-- For a Hermitian matrix, powers on opposite sides of the dot product combine
into a single power on the right. -/
theorem Matrix.IsHermitian.star_pow_mulVec_dotProduct_pow_mulVec {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [Semiring R] [StarRing R]
    {M : Matrix ι ι R} (hM : M.IsHermitian) (x y : ι → R) (i j : ℕ) :
    star (M ^ i *ᵥ x) ⬝ᵥ (M ^ j *ᵥ y) = star x ⬝ᵥ (M ^ (i + j) *ᵥ y) := by
  rw [star_mulVec_dotProduct, (hM.pow i).eq, mulVec_mulVec, ← pow_add]

/-- The form `u* (C Cᴴ)⁻¹ v` is the standard inner product of `C⁻¹ u` and `C⁻¹ v`. This holds for
every `C`, with `C⁻¹ = 0` when `C` is singular. -/
theorem Matrix.star_dotProduct_inv_mul_conjTranspose_mulVec {n α : Type*} [Fintype n]
    [DecidableEq n] [CommRing α] [StarRing α] (C : Matrix n n α) (u v : n → α) :
    star u ⬝ᵥ ((C * Cᴴ)⁻¹ *ᵥ v) = star (C⁻¹ *ᵥ u) ⬝ᵥ (C⁻¹ *ᵥ v) := by
  rw [mul_inv_rev, ← conjTranspose_nonsing_inv, ← mulVec_mulVec, star_mulVec_dotProduct]

/-- If `Sᴴ * G₁ = G₂ * T`, then `T` is the right adjoint of `S` between the sesquilinear forms of
`G₁` and `G₂`: `star (S *ᵥ ξ) ⬝ᵥ (G₁ *ᵥ η) = star ξ ⬝ᵥ (G₂ *ᵥ (T *ᵥ η))`. -/
theorem Matrix.star_mulVec_dotProduct_mulVec_of_conjTranspose_mul_eq {k l m n α : Type*}
    [Fintype k] [Fintype l] [Fintype m] [Fintype n] [NonUnitalSemiring α] [StarRing α]
    {S : Matrix m k α} {G₁ : Matrix m n α} {G₂ : Matrix k l α} {T : Matrix l n α}
    (h : Sᴴ * G₁ = G₂ * T) (ξ : k → α) (η : n → α) :
    star (S *ᵥ ξ) ⬝ᵥ (G₁ *ᵥ η) = star ξ ⬝ᵥ (G₂ *ᵥ (T *ᵥ η)) := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, h, mulVec_mulVec, dotProduct_mulVec]

/-- **Pullback of a Hermitian form under an adjoint with `T * C = c • 1`.**
If `G₂` is Hermitian over a commutative star semiring, `G₂ * C = Tᴴ * G₁`, and `T * C = c • 1`,
then `star (C *ᵥ y) ⬝ᵥ G₂ *ᵥ (C *ᵥ y) = c * (star y ⬝ᵥ G₁ᴴ *ᵥ y)`. -/
theorem Matrix.IsHermitian.star_dotProduct_mulVec_eq_mul_conjTranspose_of_mul_eq_smul_one
    {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R] [StarRing R] [DecidableEq m]
    {G₁ : Matrix m m R} {G₂ : Matrix n n R} (hG₂ : G₂.IsHermitian)
    {T : Matrix m n R} {C : Matrix n m R} {c : R}
    (hGC : G₂ * C = Tᴴ * G₁) (hTC : T * C = c • 1) (y : m → R) :
    star (C *ᵥ y) ⬝ᵥ G₂ *ᵥ (C *ᵥ y) = c * (star y ⬝ᵥ G₁ᴴ *ᵥ y) := by
  rw [← Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec,
    hG₂.conjTranspose_mul_mul_eq_smul_conjTranspose hGC hTC, smul_mulVec, dotProduct_smul,
    smul_eq_mul]

/-- The value `x* S x` of the sesquilinear form of a skew-hermitian matrix `S` on the diagonal
is skew-adjoint. -/
theorem Matrix.star_dotProduct_mulVec_self_mem_skewAdjoint {n α : Type*} [Fintype n]
    [NonUnitalRing α] [StarRing α] {S : Matrix n n α} (hS : S ∈ skewAdjoint (Matrix n n α))
    (x : n → α) :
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

/-- The star of a value of the sesquilinear form `(x, y) ↦ x ⬝ᵥ ψ *ᵥ star y` of a square matrix
`ψ` is the value of the form of `ψᴴ` at the swapped pair:
`star (y ⬝ᵥ ψ *ᵥ star x) = x ⬝ᵥ ψᴴ *ᵥ star y`. -/
theorem Matrix.star_dotProduct_mulVec_star {n α : Type*} [Fintype n] [NonUnitalSemiring α]
    [StarRing α] (ψ : Matrix n n α) (x y : n → α) :
    star (y ⬝ᵥ ψ *ᵥ star x) = x ⬝ᵥ ψᴴ *ᵥ star y := by
  rw [← star_dotProduct_star, star_mulVec, star_star, ← dotProduct_mulVec]

/-- The form of `ψ + z • ψᴴ` on the diagonal: `x ⬝ᵥ (ψ + z • ψᴴ) *ᵥ star x = a + z • star a` for
`a = x ⬝ᵥ ψ *ᵥ star x`. For `z = ε = ±1` this is the value `λ(x, x) = a + ε a*` of the
symmetrization of a split `ε`-quadratic form. -/
theorem Matrix.dotProduct_add_zsmul_conjTranspose_mulVec_star_self {n α : Type*} [Fintype n]
    [NonUnitalRing α] [StarRing α] (ψ : Matrix n n α) (z : ℤ) (x : n → α) :
    x ⬝ᵥ (ψ + z • ψᴴ) *ᵥ star x = x ⬝ᵥ ψ *ᵥ star x + z • star (x ⬝ᵥ ψ *ᵥ star x) := by
  rw [Matrix.star_dotProduct_mulVec_star, add_mulVec, smul_mulVec, dotProduct_add,
    dotProduct_smul]

/-- **The difference of two values of the form at nearby vectors**: for a self-adjoint unit `ρ`,
with `D₁ = (u - u') / ρ` and `D₂ = (v - v') / ρ`, `⟨u, v⟩ - ⟨u', v'⟩ = ρ (⟨D₁, v⟩ + ⟨u', D₂⟩)`,
where `⟨u, v⟩ = star u ⬝ᵥ J *ᵥ v`. -/
theorem Matrix.star_dotProduct_mulVec_sub_eq {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]
    [StarRing R] {J : Matrix m n R} {ρ : Rˣ} (hρ : IsSelfAdjoint (ρ : R)) (u u' : m → R)
    (v v' : n → R) :
    star u ⬝ᵥ J *ᵥ v - star u' ⬝ᵥ J *ᵥ v' =
      ρ * (star (((ρ⁻¹ : Rˣ) : R) • (u - u')) ⬝ᵥ J *ᵥ v +
        star u' ⬝ᵥ J *ᵥ (((ρ⁻¹ : Rˣ) : R) • (v - v'))) := by
  have hρ' : star ((ρ⁻¹ : Rˣ) : R) = (ρ⁻¹ : Rˣ) := by
    simpa only [Ring.inverse_unit] using hρ.ringInverse.star_eq
  have h1 : (ρ : R) * ((ρ⁻¹ : Rˣ) : R) = 1 := Units.mul_inv ρ
  simp only [star_smul, hρ', star_sub, mulVec_smul, mulVec_sub, smul_dotProduct, dotProduct_smul,
    sub_dotProduct, dotProduct_sub, smul_eq_mul]
  linear_combination (-(star u ⬝ᵥ J *ᵥ v - star u' ⬝ᵥ J *ᵥ v')) * h1

/-- **A map preserving a nondegenerate sesquilinear form is bijective**: if `J` is invertible
and `T : (n → R) → (n → R)` satisfies `star (T u) ⬝ᵥ J *ᵥ T v = star u ⬝ᵥ J *ᵥ v` for all `u v`,
then `T` is bijective (it is multiplication by an invertible matrix). -/
theorem Matrix.bijective_of_isometry {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [StarRing R] {J : Matrix n n R} (hJ : IsUnit J.det) {T : (n → R) → (n → R)}
    (hiso : ∀ u v, star (T u) ⬝ᵥ J *ᵥ T v = star u ⬝ᵥ J *ᵥ v) : Function.Bijective T := by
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
  exact Function.bijective_iff_has_inverse.mpr ⟨M⁻¹.mulVec,
    fun v ↦ by rw [hT, mulVec_mulVec, nonsing_inv_mul _ hdetM.1, one_mulVec],
    fun ζ ↦ by rw [hT, mulVec_mulVec, mul_nonsing_inv _ hdetM.1, one_mulVec]⟩

/-- **An anisotropic form is nondegenerate**: a square matrix `J` over a field with involution such
that `x* J x = 0` only for `x = 0` is invertible. -/
theorem Matrix.isUnit_of_anisotropic {K n : Type*} [Field K] [StarRing K] [Fintype n]
    [DecidableEq n] {J : Matrix n n K} (hJa : ∀ x : n → K, star x ⬝ᵥ J *ᵥ x = 0 → x = 0) :
    IsUnit J := by
  -- `J x = J y` makes `x - y` isotropic.
  refine Matrix.mulVec_injective_iff_isUnit.1 fun x y hxy ↦ sub_eq_zero.1 (hJa _ ?_)
  rw [Matrix.mulVec_sub, hxy, sub_self, dotProduct_zero]

/-! ### Linear forms, spans, and orthogonality -/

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

/-- A linear functional on `(ι → R) × R` is `(v, t) ↦ v ⬝ᵥ u + t * s`, where `u k` is its value at
`(Pi.single k 1, 0)` and `s` its value at `(0, 1)`. -/
theorem Module.Dual.apply_prod_eq_dotProduct_add_mul {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] (f : Module.Dual R ((ι → R) × R)) (v : ι → R) (t : R) :
    f (v, t) = v ⬝ᵥ (fun k ↦ f (Pi.single k 1, 0)) + t * f (0, 1) := by
  have hsplit : (v, t) = (∑ k, v k • (Pi.single k 1, (0 : R))) + t • ((0 : ι → R), (1 : R)) := by
    ext i
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, add_zero]
      exact congrFun (pi_eq_sum_univ' v) i
    · simp [Prod.snd_sum]
  rw [hsplit, map_add, map_sum, map_smul, smul_eq_mul]
  simp only [map_smul, smul_eq_mul, dotProduct]

/-- A linearly independent family of linear forms `l : ι → ι → K` over a commutative semiring,
indexed by the same finite type `ι` as the coordinates, does not all vanish at any nonzero
point. -/
theorem LinearIndependent.exists_dotProduct_ne_zero {K ι : Type*} [CommSemiring K] [Fintype ι]
    {l : ι → ι → K} (hl : LinearIndependent K l) {x : ι → K} (hx : x ≠ 0) :
    ∃ i, l i ⬝ᵥ x ≠ 0 := by
  classical
  have hA : (Matrix.of l).Nonsingular := .of_linearIndependent_row hl
  by_contra! h
  have hAx : Matrix.of l *ᵥ x = 0 := funext h
  refine hx <| funext fun k ↦ hA (x k) 0 ?_
  have heq : (Matrix.of l).adjp 1 * Matrix.of l + (Matrix.of l).detp (-1) • 1 =
      (Matrix.of l).adjp (-1) * Matrix.of l + (Matrix.of l).detp 1 • 1 := by
    simpa only [transpose_add, transpose_mul, transpose_smul, transpose_one, transpose_transpose,
      adjp_transpose, detp_transpose] using
      congrArg Matrix.transpose (Matrix.mul_adjp_add_detp (Matrix.of l)ᵀ)
  have hk := congrFun (congrArg (· *ᵥ x) heq) k
  simpa [IsDetpBalanced, add_mulVec, smul_mulVec, ← mulVec_mulVec, hAx, mul_comm] using hk.symm

/-- **Orthogonality extends to the span**: if `w ⬝ᵥ v = 0` for every `v ∈ s`, then `w ⬝ᵥ u = 0`
for every `u` in the span of `s`. -/
theorem Matrix.dotProduct_eq_zero_of_mem_span {n R : Type*} [Fintype n] [CommSemiring R]
    {s : Set (n → R)} {w u : n → R} (h : ∀ v ∈ s, w ⬝ᵥ v = 0) (hu : u ∈ Submodule.span R s) :
    w ⬝ᵥ u = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => simp [dotProduct_add, hx, hy]
  | smul c x _ hx => simp [dotProduct_smul, hx]

/-- **Orthogonality extends to the span, on the right**: if `w ⬝ᵥ J *ᵥ v = 0` for every `v ∈ s`,
then `w ⬝ᵥ J *ᵥ u = 0` for every `u` in the span of `s`. -/
theorem Matrix.dotProduct_mulVec_eq_zero_of_mem_span {m n R : Type*} [Fintype m]
    [Fintype n] [CommSemiring R] {J : Matrix m n R} {s : Set (n → R)} {w : m → R} {u : n → R}
    (h : ∀ v ∈ s, w ⬝ᵥ J *ᵥ v = 0) (hu : u ∈ Submodule.span R s) : w ⬝ᵥ J *ᵥ u = 0 := by
  rw [dotProduct_mulVec]
  exact dotProduct_eq_zero_of_mem_span (fun v hv ↦ by simpa [dotProduct_mulVec] using h v hv) hu

/-- **Orthogonality extends to the span, on the left (sesquilinear)**: if `star v ⬝ᵥ w = 0` for
every `v ∈ s`, then `star u ⬝ᵥ w = 0` for every `u` in the span of `s`. -/
theorem Matrix.star_dotProduct_eq_zero_of_mem_span {n R : Type*} [Fintype n] [CommSemiring R]
    [StarRing R] {s : Set (n → R)} {w u : n → R} (h : ∀ v ∈ s, star v ⬝ᵥ w = 0)
    (hu : u ∈ Submodule.span R s) : star u ⬝ᵥ w = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => simp [add_dotProduct, hx, hy]
  | smul c x _ hx => simp [star_smul, smul_dotProduct, hx]

/-- If `star v ⬝ᵥ w = 0` for every `v` in a submodule `K` and for every `v` in a set `s`, then
`star u ⬝ᵥ w = 0` for every `u` in the sum of `K` and the span of `s`. -/
theorem Matrix.star_dotProduct_eq_zero_of_mem_sup_span {n R : Type*} [Fintype n] [CommSemiring R]
    [StarRing R] {K : Submodule R (n → R)} {s : Set (n → R)} {w u : n → R}
    (hK : ∀ v ∈ K, star v ⬝ᵥ w = 0) (hs : ∀ v ∈ s, star v ⬝ᵥ w = 0)
    (hu : u ∈ K ⊔ Submodule.span R s) : star u ⬝ᵥ w = 0 := by
  rw [← Submodule.span_eq K, ← Submodule.span_union] at hu
  exact star_dotProduct_eq_zero_of_mem_span (Set.forall_mem_union.2 ⟨hK, hs⟩) hu

/-- If `w` is orthogonal to every element of `s`, then `star u ⬝ᵥ w` takes the same value at any
two vectors `u` and `u'` that differ by an element of the span of `s`. -/
theorem Matrix.star_dotProduct_eq_of_sub_mem_span {n R : Type*} [Fintype n] [CommRing R]
    [StarRing R] {s : Set (n → R)} {w u u' : n → R} (h : ∀ v ∈ s, star v ⬝ᵥ w = 0)
    (hu : u - u' ∈ Submodule.span R s) : star u ⬝ᵥ w = star u' ⬝ᵥ w := by
  have h0 := star_dotProduct_eq_zero_of_mem_span h hu
  rwa [star_sub, sub_dotProduct, sub_eq_zero] at h0

/-- **Isotropy extends along a ring homomorphism**: if the pairing `(u, v) ↦ star u ⬝ᵥ J *ᵥ v` of
a matrix `J : Matrix m n K` vanishes on `s × t`, and `f : K →+* R` satisfies
`f (star c) = star (f c)`, then the pairing of `J.map f` vanishes on pairs from the `R`-spans of
the images `f ∘ γ`, `γ ∈ s`, and `f ∘ η`, `η ∈ t`. -/
theorem RingHom.star_dotProduct_map_mulVec_eq_zero_of_mem_span {m n K R : Type*} [Fintype m]
    [Fintype n] [NonAssocSemiring K] [Star K] [CommSemiring R] [StarRing R] (f : K →+* R)
    (hf : ∀ c, f (star c) = star (f c)) {J : Matrix m n K} {s : Set (m → K)} {t : Set (n → K)}
    (hst : ∀ γ ∈ s, ∀ η ∈ t, star γ ⬝ᵥ J *ᵥ η = 0) {a : n → R} {b : m → R}
    (ha : a ∈ Submodule.span R ((f ∘ ·) '' t)) (hb : b ∈ Submodule.span R ((f ∘ ·) '' s)) :
    star b ⬝ᵥ J.map f *ᵥ a = 0 := by
  refine Matrix.star_dotProduct_eq_zero_of_mem_span (fun v hv ↦ ?_) hb
  obtain ⟨γ, hγ, rfl⟩ := hv
  refine Matrix.dotProduct_mulVec_eq_zero_of_mem_span (fun u hu ↦ ?_) ha
  obtain ⟨η, hη, rfl⟩ := hu
  have h_star : star (f ∘ γ) = f ∘ star γ := funext fun i ↦ by
    simpa only [Pi.star_apply, Function.comp_apply] using (hf (γ i)).symm
  rw [h_star, ← f.map_dotProduct_mulVec, hst γ hγ η hη, map_zero]

/-- The pairing `(v, w) ↦ star v ⬝ᵥ G *ᵥ w` of rational vectors in a rational matrix, computed
in a division ring of characteristic zero, is the cast of the rational pairing. -/
theorem Matrix.star_ratCast_dotProduct_mulVec {m n K : Type*} [Fintype n] [Fintype m]
    [DivisionRing K] [CharZero K] [StarRing K] (G : Matrix m n ℚ) (v : m → ℚ) (w : n → ℚ) :
    star (fun i ↦ (v i : K)) ⬝ᵥ (G.map (algebraMap ℚ K) *ᵥ fun i ↦ (w i : K)) =
      ((v ⬝ᵥ (G *ᵥ w) : ℚ) : K) := by
  simp [dotProduct, mulVec]

/-- Over a field in which `2 ≠ 0`, **every unit vector in a space of dimension at least two has an
orthogonal unit vector**: the reflection exchanging a suitable signed standard basis vector `±eᵢ`
with `p` carries another standard basis vector `eⱼ` to one. -/
theorem TauCeti.exists_dotProduct_self_eq_one_dotProduct_eq_zero {ι K : Type*} [Fintype ι]
    [Nontrivial ι] [Field K] [NeZero (2 : K)] {p : ι → K} (hp : p ⬝ᵥ p = 1) :
    ∃ u, u ⬝ᵥ u = 1 ∧ p ⬝ᵥ u = 0 := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  -- Since `2 ≠ 0`, `p i` cannot equal both `1` and `-1`, so `s - p i ≠ 0` for some `s ∈ {1, -1}`.
  obtain ⟨s, hs, hsp⟩ : ∃ s : K, s ^ 2 = 1 ∧ s - p i ≠ 0 := by
    by_cases h : (1 : K) - p i ≠ 0
    · exact ⟨1, one_pow 2, h⟩
    · refine ⟨-1, neg_one_sq, fun h' ↦ two_ne_zero (α := K) ?_⟩
      linear_combination (not_not.mp h) - h'
  -- The reflection exchanging `s • eᵢ` and `p` sends `eⱼ` to a unit vector orthogonal to `p`.
  refine ⟨Pi.single j 1 + (s * p j / (s - p i)) • (Pi.single i s - p), ?_, ?_⟩
  · simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_sub,
      sub_dotProduct]
    simp only [single_dotProduct, dotProduct_single, Pi.single_eq_same,
      Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm, hp, smul_eq_mul]
    field_simp
    linear_combination (2 * s * p j ^ 2 * (s - p i) - s ^ 2 * p j ^ 2) * hs
  · simp only [dotProduct_add, dotProduct_smul, dotProduct_sub]
    simp only [dotProduct_single, hp, smul_eq_mul]
    field_simp
    linear_combination (p j * p i) * hs

/-! ### Ordered rings and inequalities -/

/-- Over a strictly linearly ordered commutative ring, if `u ⬝ᵥ u ≤ Λ² (v ⬝ᵥ v)` with `Λ ≥ 0`,
then `|v ⬝ᵥ u| ≤ Λ (v ⬝ᵥ v)`. -/
theorem Matrix.abs_dotProduct_le_mul_dotProduct_self_of_dotProduct_self_le {n R : Type*}
    [Fintype n] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {u v : n → R} {Λ : R}
    (hΛ : 0 ≤ Λ) (huv : u ⬝ᵥ u ≤ Λ ^ 2 * (v ⬝ᵥ v)) : |v ⬝ᵥ u| ≤ Λ * (v ⬝ᵥ v) := by
  have hv := dotProduct_self_nonneg v
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hΛ hv)
  calc (v ⬝ᵥ u) ^ 2 ≤ (v ⬝ᵥ v) * (u ⬝ᵥ u) :=
        dotProduct_sq_le_dotProduct_self_mul_dotProduct_self v u
    _ ≤ (v ⬝ᵥ v) * (Λ ^ 2 * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left huv hv
    _ = (Λ * (v ⬝ᵥ v)) ^ 2 := by ring

/-- Two vectors are equal if their dot product equals both squared lengths. -/
theorem Matrix.eq_of_dotProduct_eq_self {I R : Type*} [Fintype I] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {v w : I → R} {a : R} (hv : v ⬝ᵥ v = a) (hw : w ⬝ᵥ w = a)
    (h : v ⬝ᵥ w = a) : v = w := by
  apply sub_eq_zero.mp
  rw [← dotProduct_self_eq_zero, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_comm w v, hv, hw, h, sub_self]

/-- **Two vectors of squared length two with integral dot product, neither equal nor opposite,
have dot product `-1`, `0` or `1`.** This is the analogue of `Matrix.PosDef.dotProduct_mulVec_cases`
for the standard dot product over a strictly linearly ordered commutative ring, where
`(v ∓ w) ⬝ᵥ (v ∓ w) = 4 ∓ 2 (v ⬝ᵥ w)` is positive, so the integer `v ⬝ᵥ w` lies strictly between
`-2` and `2`. -/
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

/-- **A small push at a coordinate makes a nonpositive form negative.** If the form of a
symmetric matrix `M` over a linearly ordered field is nonpositive at `z` and `(M *ᵥ z) u < 0`, then
it is negative at `z + ε • Pi.single u 1` for some `ε > 0`: the push changes the form by
`2 ε (M *ᵥ z) u + ε ^ 2 M u u`, which is negative for small `ε`. -/
theorem Matrix.IsSymm.exists_pos_dotProduct_mulVec_add_single_neg {n R : Type*} [Fintype n]
    [DecidableEq n] [Field R] [LinearOrder R] [IsStrictOrderedRing R] {M : Matrix n n R}
    (hM : M.IsSymm) {z : n → R} (hz : z ⬝ᵥ M *ᵥ z ≤ 0) {u : n} (hu : (M *ᵥ z) u < 0) :
    ∃ ε > (0 : R), (z + ε • Pi.single u 1) ⬝ᵥ M *ᵥ (z + ε • Pi.single u 1) < 0 := by
  have hform (ε : R) : (z + ε • Pi.single u 1) ⬝ᵥ M *ᵥ (z + ε • Pi.single u 1) =
      z ⬝ᵥ M *ᵥ z + 2 * ε * (M *ᵥ z) u + ε ^ 2 * M u u := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    rw [hM.dotProduct_mulVec_comm (x := z) (y := Pi.single u 1), single_one_dotProduct,
      single_one_dotProduct, mulVec_single_one, col_apply]
    ring
  set r := (M *ᵥ z) u
  set b := M u u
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

/-- **Young's inequality for a block quadratic form.** Over a linearly ordered field, if
`λ |ξ|² ≤ ξ ⬝ A ξ`, `|b ξ|² ≤ K² |ξ|²` and `-γ |v|² ≤ v ⬝ c v`, then for every `ε > 0`
`(λ - ε) |ξ|² - (K²/(4ε) + γ) |v|² ≤ ξ ⬝ A ξ + v ⬝ b ξ + v ⬝ c v`. This is the pointwise bound on
the energy integrand in Gårding's inequality for elliptic systems under the Legendre condition. -/
theorem Matrix.sub_le_dotProduct_mulVec_add_dotProduct_mulVec_add_dotProduct_mulVec
    {m n R : Type*} [Fintype m] [Fintype n] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {A : Matrix m m R} {b : Matrix n m R} {c : Matrix n n R} {lam K γ ε : R} (hε : 0 < ε)
    {ξ : m → R} {v : n → R}
    (hA : lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)) (hb : (b *ᵥ ξ) ⬝ᵥ (b *ᵥ ξ) ≤ K ^ 2 * (ξ ⬝ᵥ ξ))
    (hc : -γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (c *ᵥ v)) :
    (lam - ε) * (ξ ⬝ᵥ ξ) - (K ^ 2 / (4 * ε) + γ) * (v ⬝ᵥ v) ≤
      ξ ⬝ᵥ (A *ᵥ ξ) + v ⬝ᵥ (b *ᵥ ξ) + v ⬝ᵥ (c *ᵥ v) := by
  have hξ := dotProduct_self_nonneg ξ
  have hv := dotProduct_self_nonneg v
  -- Young's inequality for the cross term, from Cauchy–Schwarz and `4 ε (K²/(4ε)) = K²`.
  have hY := two_mul_le_add_of_sq_le_mul (r := -(v ⬝ᵥ (b *ᵥ ξ)))
    (a := 2 * (ε * (ξ ⬝ᵥ ξ))) (b := 2 * (K ^ 2 / (4 * ε) * (v ⬝ᵥ v)))
    (by positivity) (by positivity) <| by
      calc (-(v ⬝ᵥ (b *ᵥ ξ))) ^ 2 ≤ (v ⬝ᵥ v) * ((b *ᵥ ξ) ⬝ᵥ (b *ᵥ ξ)) := by
            rw [neg_sq]
            exact dotProduct_sq_le_dotProduct_self_mul_dotProduct_self _ _
        _ ≤ (v ⬝ᵥ v) * (K ^ 2 * (ξ ⬝ᵥ ξ)) := mul_le_mul_of_nonneg_left hb hv
        _ = 2 * (ε * (ξ ⬝ᵥ ξ)) * (2 * (K ^ 2 / (4 * ε) * (v ⬝ᵥ v))) := by
            field_simp
            ring
  linarith

/-! ### Signed coordinate vectors -/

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
  simp [signedCoordinateVectors, eq_comm, exists_or]

/-- **The signed coordinate vectors are the integral vectors of norm one.** -/
theorem mem_signedCoordinateVectors_iff_dotProduct_self_eq_one {v : ι → ℤ} :
    v ∈ signedCoordinateVectors ι ↔ v ⬝ᵥ v = 1 := by
  rw [mem_signedCoordinateVectors, ← sum_sq_eq_one_iff, dotProduct]
  simp only [sq]

/-- **An integral vector of norm two is `eₐ - e_b`, `eₐ + e_b` or `-(eₐ + e_b)`**, for distinct `a`
and `b`. -/
theorem exists_eq_single_sub_or_add_or_neg_add_of_dotProduct_self_eq_two {v : ι → ℤ}
    (hv : v ⬝ᵥ v = 2) :
    ∃ a b, a ≠ b ∧ (v = Pi.single a 1 - Pi.single b 1 ∨ v = Pi.single a 1 + Pi.single b 1 ∨
      v = -(Pi.single a 1 + Pi.single b 1)) := by
  have h : ((Finsupp.equivFunOnFinite.symm v).sum fun _ c ↦ c ^ 2) = 2 := by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ zero_pow two_ne_zero, ← hv]
    simp [dotProduct, sq]
  obtain ⟨a, b, hab, c, d, hcd⟩ := finsuppSum_sq_eq_two_iff.mp h
  have hv' : v = Pi.single a (c : ℤ) + Pi.single b (d : ℤ) := by
    simpa only [← DFunLike.coe_fn_eq, Finsupp.coe_equivFunOnFinite_symm, FunLike.coe_add,
      Finsupp.coe_single] using hcd
  rcases Int.units_eq_one_or c with rfl | rfl <;> rcases Int.units_eq_one_or d with rfl | rfl
  · exact ⟨a, b, hab, .inr (.inl (by simpa using hv'))⟩
  · exact ⟨a, b, hab, .inl (by simpa [Pi.single_neg, sub_eq_add_neg] using hv')⟩
  · exact ⟨b, a, hab.symm, .inl (by simpa [Pi.single_neg, sub_eq_add_neg, add_comm] using hv')⟩
  · exact ⟨a, b, hab, .inr (.inr (by simpa [Pi.single_neg, add_comm] using hv'))⟩

/-- **A vector with integral coordinates and norm one is `±eₐ`**, in any ring of characteristic
zero: its coordinates form an integral vector of norm one, a signed coordinate vector. -/
theorem exists_eq_single_or_eq_neg_single_of_dotProduct_self_eq_one {R : Type*} [Ring R]
    [CharZero R] {v : ι → R} (hv : ∀ a, ∃ z : ℤ, v a = z) (h1 : v ⬝ᵥ v = 1) :
    ∃ a, v = Pi.single a 1 ∨ v = -Pi.single a 1 := by
  choose z hz using hv
  obtain rfl : v = fun a ↦ (z a : R) := funext hz
  have hz1 : z ⬝ᵥ z = 1 := by
    rw [← Int.cast_inj (α := R), Int.cast_one, ← h1]
    simp [dotProduct]
  obtain ⟨a, ha | ha⟩ := mem_signedCoordinateVectors.mp
    (mem_signedCoordinateVectors_iff_dotProduct_self_eq_one.mpr hz1) <;>
    refine ⟨a, ?_⟩ <;> [left; right] <;> funext b <;> rcases eq_or_ne b a with rfl | hb <;>
    simp [*]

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

namespace Matrix

/-- For a hermitian matrix `T` on `R^κ` whose rows at `e (Sum.inr i)` agree with those of the
identity matrix, evaluating the hermitian form `v ↦ star v ⬝ᵥ T *ᵥ v` on `Sum.elim w z ∘ e.symm`
splits orthogonally into the form of `T.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)` at `w` plus
`star z ⬝ᵥ z`. -/
theorem IsHermitian.star_sumElim_dotProduct_mulVec_of_apply_eq_one_apply {R κ₂ B κ : Type*}
    [NonAssocSemiring R] [StarAddMonoid R] [Fintype κ₂] [Fintype B] [Fintype κ] [DecidableEq κ]
    {T : Matrix κ κ R} (hT : T.IsHermitian) (e : κ₂ ⊕ B ≃ κ)
    (h_orth : ∀ (i : B) (k : κ), T (e (Sum.inr i)) k = (1 : Matrix κ κ R) (e (Sum.inr i)) k)
    (w : κ₂ → R) (z : B → R) :
    star (Sum.elim w z ∘ e.symm) ⬝ᵥ T *ᵥ (Sum.elim w z ∘ e.symm) =
      star w ⬝ᵥ T.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) *ᵥ w + star z ⬝ᵥ z := by
  classical
  have hsub : T.submatrix e e =
      Matrix.fromBlocks (T.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) 0 0 1 := by
    ext (i | i) (j | j)
    · simp
    · simpa [hT.apply] using congrArg star (h_orth j (e (Sum.inl i)))
    · simpa using h_orth i (e (Sum.inl j))
    · simpa [Matrix.one_apply] using h_orth i (e (Sum.inr j))
  calc star (Sum.elim w z ∘ e.symm) ⬝ᵥ T *ᵥ (Sum.elim w z ∘ e.symm)
      = star (Sum.elim w z) ⬝ᵥ (T.submatrix e e *ᵥ Sum.elim w z) := by
        rw [Matrix.submatrix_mulVec_equiv]
        exact comp_equiv_symm_dotProduct (star (Sum.elim w z)) _ e
    _ = star w ⬝ᵥ T.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) *ᵥ w + star z ⬝ᵥ z := by
        rw [hsub]
        simp [fromBlocks_mulVec, Function.star_sumElim, sumElim_dotProduct_sumElim]

end Matrix

namespace RingHom

/-- A ring homomorphism `σ : R →+* S` between commutative `ℚ`-algebras with star carries the
sesquilinear pairing `star u ⬝ᵥ (Q.map (algebraMap ℚ R) *ᵥ v)` of a rational matrix `Q` to the
pairing of `Q.map (algebraMap ℚ S)` on the `(star ∘ σ ∘ star)`-twist of `u` and the `σ`-twist
of `v`. -/
theorem map_star_dotProduct_map_rat_mulVec {m n R S : Type*} [Fintype m] [Fintype n]
    [CommSemiring R] [StarRing R] [Algebra ℚ R] [CommSemiring S] [StarRing S] [Algebra ℚ S]
    (σ : R →+* S) (Q : Matrix m n ℚ) (u : m → R) (v : n → R) :
    σ (star u ⬝ᵥ (Q.map (algebraMap ℚ R) *ᵥ v)) =
      star (((starRingEnd S).comp σ).comp (starRingEnd R) ∘ u) ⬝ᵥ
        (Q.map (algebraMap ℚ S) *ᵥ (σ ∘ v)) := by
  rw [σ.map_dotProduct_mulVec, Matrix.map_map]
  congr 1
  · ext i; simp [starRingEnd_apply]
  · congr 1; ext i j; exact σ.map_rat_algebraMap (Q i j)

end RingHom
