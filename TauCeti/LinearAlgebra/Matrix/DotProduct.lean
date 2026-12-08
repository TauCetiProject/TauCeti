/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.Group.Pi.Lemmas
import TauCeti.Data.Int.SumSquares

/-!
# Dot products

This file collects algebraic, sesquilinear, linear-algebraic, and order-theoretic identities for
the matrix dot product `v ⬝ᵥ w`.

Relabelling the row and column indices of a rectangular matrix `M` along equivalences `e₁`, `e₂`
preserves the pairing `(u, v) ↦ u ⬝ᵥ M *ᵥ v`, and the bilinear and sesquilinear forms of framed
matrices `Pᵀ * N * Q`, `Aᴴ * M * B`, and `Aᴴ * B` pull back along the outer factors. When `A`
scales `x` to a multiple of `x'` and `Aᵀ` scales `y'` to a multiple of `y`, the scalars transform
the dot products `x' ⬝ᵥ y'` and `x ⬝ᵥ y` into each other; for the character-lattice matrix of a
special isogeny acting on roots and coroots, this is the rule by which the Cartan integers
transform (R. Steinberg, *Endomorphisms of Linear Algebraic Groups*, §11). Over a non-unital ring,
the bilinear form of a matrix with its diagonal removed is the sum over ordered off-diagonal index
pairs.

For a self-adjoint unit `ρ`, the difference of two values of the sesquilinear form
`(u, v) ↦ star u ⬝ᵥ J *ᵥ v` is `ρ` times a sum of two values at the differences divided by `ρ`. A
self-map preserving the sesquilinear form of an invertible matrix is multiplication by an
invertible matrix, hence bijective.

A family of `n` linearly independent forms `l i` over a commutative semiring cannot all vanish at
a nonzero point. Orthogonality to a set under `w ⬝ᵥ ·`, `w ⬝ᵥ J *ᵥ ·`, or `star · ⬝ᵥ w` extends to
its span. Over a field in which `2 ≠ 0`, every unit vector in a space of dimension at least two
has an orthogonal unit vector.

Over an ordered ring, `v ⬝ᵥ v` is nonnegative and satisfies the Cauchy–Schwarz inequality and the
Frobenius matrix bound `(B *ᵥ ξ) ⬝ᵥ (B *ᵥ ξ) ≤ (∑ p, B p ⬝ᵥ B p) * (ξ ⬝ᵥ ξ)`. Over an ordered
field, if the form of a symmetric matrix `M` is nonpositive at `z` and `(M *ᵥ z) u < 0`, then a
small push of `z` at the coordinate `u` makes the form negative.

## Main results

* `TauCeti.dotProduct_mem`: a dot product of vectors with coordinates in a subsemiring lies in it.
* `Matrix.comp_equiv_symm_dotProduct_reindex_mulVec`: relabelling the row and column indices
  preserves the matrix pairing.
* `Matrix.dotProduct_transpose_mul_mul_mulVec`: the bilinear pairing of `Pᵀ * N * Q` at `(x, y)`
  is that of `N` at `(P *ᵥ x, Q *ᵥ y)`.
* `Matrix.sum_mulVec_dotProduct`: `(∑ j ∈ s, A j *ᵥ w j) ⬝ᵥ u = ∑ j ∈ s, w j ⬝ᵥ (A j)ᵀ *ᵥ u`.
* `TauCeti.mul_dotProduct_eq_of_mulVec_eq_smul`: if `A *ᵥ x = a • x'` and `Aᵀ *ᵥ y' = b • y`,
  then `a * (x' ⬝ᵥ y') = b * (x ⬝ᵥ y)`.
* `Matrix.dotProduct_mulVec_sub_diagonal_eq_sum_offDiag`: the zero-diagonal part of a matrix
  bilinear form is its sum over ordered off-diagonal pairs.
* `Matrix.star_smul_dotProduct_smul`: `(c x)* (c y) = c c* (x* y)`.
* `Matrix.conjTranspose_mul_mul_apply`: an entry of `Aᴴ * M * B` pairs columns of `A` and `B`
  through `M`.
* `Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec`: the sesquilinear form of `Aᴴ * M * B`
  pulls back to `M` along `A` and `B`.
* `Matrix.star_dotProduct_conjTranspose_mul_mulVec`: the sesquilinear form of `Aᴴ * B` pulls back
  the standard form along `A` and `B`.
* `Matrix.star_mulVec_dotProduct_mulVec_of_conjTranspose_mul_eq`: if `Sᴴ * G₁ = G₂ * T`, then
  `star (S *ᵥ ξ) ⬝ᵥ (G₁ *ᵥ η) = star ξ ⬝ᵥ (G₂ *ᵥ (T *ᵥ η))`.
* `Matrix.star_dotProduct_mulVec_self_mem_skewAdjoint`: `x* S x` is skew-adjoint for a
  skew-hermitian `S`.
* `Matrix.star_dotProduct_mulVec_sub_eq`: with `D₁ = (u - u') / ρ` and `D₂ = (v - v') / ρ` for a
  self-adjoint unit `ρ`, `⟨u, v⟩ - ⟨u', v'⟩ = ρ (⟨D₁, v⟩ + ⟨u', D₂⟩)`.
* `Matrix.bijective_of_isometry`: a self-map of `n → R` preserving the sesquilinear form of an
  invertible matrix is bijective.
* `Matrix.apply_last_eq_of_dotProduct_eq_zero`: if `w ⬝ᵥ v = 0` and the last coordinate of `w` is
  a unit, then the last coordinate of `v` is determined by its other coordinates.
* `Module.Dual.apply_prod_eq_dotProduct_add_mul`: a linear functional on `(ι → R) × R` is
  `(v, t) ↦ v ⬝ᵥ u + t * s`.
* `LinearIndependent.exists_dotProduct_ne_zero`: `n` linearly independent forms on `ι → K` over a
  commutative semiring do not all vanish at a nonzero point.
* `Matrix.dotProduct_eq_zero_of_mem_span`, `Matrix.dotProduct_mulVec_eq_zero_of_mem_span`,
  `Matrix.star_dotProduct_eq_zero_of_mem_span`, `Matrix.star_dotProduct_eq_of_sub_mem_span`:
  orthogonality to a set extends to its span.
* `TauCeti.exists_dotProduct_self_eq_one_dotProduct_eq_zero`: over a field in which `2 ≠ 0`,
  every unit vector in a space of dimension at least two has an orthogonal unit vector.
* `Matrix.dotProduct_self_nonneg`: over an ordered semiring, `v ⬝ᵥ v` is nonnegative.
* `Matrix.dotProduct_sq_le_dotProduct_self_mul_dotProduct_self`: Cauchy–Schwarz for `⬝ᵥ`.
* `Matrix.dotProduct_self_mulVec_le`, `Matrix.dotProduct_self_mulVec_le_of_abs_le`: Frobenius and
  entrywise bounds on `(B *ᵥ ξ) ⬝ᵥ (B *ᵥ ξ)`.
* `Matrix.dotProduct_mem_neg_one_zero_one_of_dotProduct_self_eq_two`: over an ordered ring, two
  vectors of squared length two with integral dot product, neither equal nor opposite, have dot
  product `-1`, `0` or `1`.
* `Matrix.IsSymm.exists_pos_dotProduct_mulVec_add_single_neg`: a nonpositive symmetric form at
  `z` becomes negative after a small push of `z` at a coordinate where `M *ᵥ z` is negative.
* `TauCeti.mem_signedCoordinateVectors_iff_dotProduct_self_eq_one`: the integral vectors of norm
  one are the signed coordinate vectors `±eₐ` (`TauCeti.signedCoordinateVectors`); there are
  `2 |ι|` of them and they sum to zero.
-/

public section

open Matrix

/-! ### Algebraic and matrix identities -/

/-- A dot product of vectors whose coordinates lie in a set closed under addition and
multiplication, such as a subsemiring, lies in it. -/
theorem TauCeti.dotProduct_mem {n α S : Type*} [Fintype n] [Mul α] [AddCommMonoid α] [SetLike S α]
    [AddSubmonoidClass S α] [MulMemClass S α] {s : S} {v w : n → α} (hv : ∀ i, v i ∈ s)
    (hw : ∀ i, w i ∈ s) : v ⬝ᵥ w ∈ s :=
  sum_mem fun i _ ↦ mul_mem (hv i) (hw i)

/-- **Relabelling the indices preserves the matrix pairing**: for relabellings `e₁ : I₁ ≃ J₁` and
`e₂ : I₂ ≃ J₂` of the rows and columns of `M`, the vectors `u ∘ e₁.symm` and `v ∘ e₂.symm` pair
under `M.reindex e₁ e₂` as `u` and `v` do under `M`. -/
theorem Matrix.comp_equiv_symm_dotProduct_reindex_mulVec {I₁ I₂ J₁ J₂ α : Type*}
    [Fintype I₁] [Fintype I₂] [Fintype J₁] [Fintype J₂] [NonUnitalNonAssocSemiring α]
    (e₁ : I₁ ≃ J₁) (e₂ : I₂ ≃ J₂) (M : Matrix I₁ I₂ α) (u : I₁ → α) (v : I₂ → α) :
    u ∘ e₁.symm ⬝ᵥ M.reindex e₁ e₂ *ᵥ (v ∘ e₂.symm) = u ⬝ᵥ M *ᵥ v := by
  simp [submatrix_mulVec_equiv, Function.comp_assoc]

/-- The bilinear pairing of a framed matrix `Pᵀ * N * Q` at `(x, y)` is that of `N` at
`(P *ᵥ x, Q *ᵥ y)`. -/
theorem Matrix.dotProduct_transpose_mul_mul_mulVec {ι₁ ι₂ κ₁ κ₂ S : Type*}
    [NonUnitalCommSemiring S] [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (P : Matrix ι₁ κ₁ S) (N : Matrix ι₁ ι₂ S) (Q : Matrix ι₂ κ₂ S) (x : κ₁ → S) (y : κ₂ → S) :
    x ⬝ᵥ ((Pᵀ * N * Q) *ᵥ y) = (P *ᵥ x) ⬝ᵥ (N *ᵥ (Q *ᵥ y)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- Pairing a finite sum `∑ j ∈ s, A j *ᵥ w j` of images under a family of rectangular matrices
`A j` with a vector `u` gives the sum of the pairings `w j ⬝ᵥ (A j)ᵀ *ᵥ u`. -/
theorem Matrix.sum_mulVec_dotProduct {ι n R : Type*} [Fintype n] {m : ι → Type*}
    [∀ j, Fintype (m j)] [NonUnitalCommSemiring R] (s : Finset ι) (A : ∀ j, Matrix n (m j) R)
    (w : ∀ j, m j → R) (u : n → R) :
    (∑ j ∈ s, A j *ᵥ w j) ⬝ᵥ u = ∑ j ∈ s, w j ⬝ᵥ ((A j)ᵀ *ᵥ u) := by
  rw [sum_dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [dotProduct_comm, dotProduct_transpose_mulVec]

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

/-- The zero-diagonal part of a matrix bilinear form is its sum over ordered off-diagonal pairs. -/
theorem Matrix.dotProduct_mulVec_sub_diagonal_eq_sum_offDiag {n 𝕜 : Type*}
    [Fintype n] [DecidableEq n] [NonUnitalRing 𝕜] (A : Matrix n n 𝕜) (u v : n → 𝕜) :
    u ⬝ᵥ (A - diagonal A.diag) *ᵥ v =
      ∑ p ∈ (Finset.univ : Finset n).offDiag, u p.1 * A p.1 p.2 * v p.2 := by
  let f (p : n × n) := u p.1 * (A - diagonal A.diag) p.1 p.2 * v p.2
  have he : u ⬝ᵥ (A - diagonal A.diag) *ᵥ v =
      ∑ p ∈ (Finset.univ : Finset n) ×ˢ (Finset.univ : Finset n), f p := by
    rw [dot_mulVec_eq_sum_sum, Finset.sum_comm, Finset.sum_product]
  rw [he, ← Finset.sum_offDiag_eq_sum_product _ fun a _ ↦ by simp [f]]
  exact Finset.sum_congr rfl fun _ hp ↦ by
    simp only [f, Matrix.sub_apply, diagonal_apply_ne _ (Finset.mem_offDiag.mp hp).2.2, sub_zero]

/-! ### Sesquilinear and star identities -/

/-- Scaling both arguments of the sesquilinear form `(x, y) ↦ star x ⬝ᵥ y` by `c` multiplies it
by `c * star c`. -/
theorem Matrix.star_smul_dotProduct_smul {n R : Type*} [Fintype n] [NonUnitalCommSemiring R]
    [StarMul R] (c : R) (x y : n → R) :
    star (c • x) ⬝ᵥ (c • y) = c * star c * (star x ⬝ᵥ y) := by
  simp only [dotProduct, Finset.mul_sum, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
  exact Finset.sum_congr rfl fun i _ ↦ by ac_rfl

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

/-- The sesquilinear form of a framed matrix `Aᴴ * M * B` pulls back the form of `M` along `A` and
`B`: `star x ⬝ᵥ (Aᴴ * M * B) *ᵥ y = star (A *ᵥ x) ⬝ᵥ M *ᵥ (B *ᵥ y)`. -/
theorem Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec {k₁ k₂ l₁ l₂ α : Type*}
    [Fintype k₁] [Fintype k₂] [Fintype l₁] [Fintype l₂] [NonUnitalSemiring α] [StarRing α]
    (A : Matrix k₁ l₁ α) (M : Matrix k₁ k₂ α) (B : Matrix k₂ l₂ α) (x : l₁ → α) (y : l₂ → α) :
    star x ⬝ᵥ (Aᴴ * M * B) *ᵥ y = star (A *ᵥ x) ⬝ᵥ M *ᵥ (B *ᵥ y) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, star_mulVec, dotProduct_mulVec]

/-- The sesquilinear form of `Aᴴ * B` pulls back the standard form along `A` and `B`:
`star x ⬝ᵥ (Aᴴ * B) *ᵥ y = star (A *ᵥ x) ⬝ᵥ B *ᵥ y`. -/
theorem Matrix.star_dotProduct_conjTranspose_mul_mulVec {k l₁ l₂ α : Type*} [Fintype k]
    [Fintype l₁] [Fintype l₂] [NonUnitalSemiring α] [StarRing α] (A : Matrix k l₁ α)
    (B : Matrix k l₂ α) (x : l₁ → α) (y : l₂ → α) :
    star x ⬝ᵥ (Aᴴ * B) *ᵥ y = star (A *ᵥ x) ⬝ᵥ B *ᵥ y := by
  rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

/-- If `Sᴴ * G₁ = G₂ * T`, then `T` is the right adjoint of `S` between the sesquilinear forms of
`G₁` and `G₂`: `star (S *ᵥ ξ) ⬝ᵥ (G₁ *ᵥ η) = star ξ ⬝ᵥ (G₂ *ᵥ (T *ᵥ η))`. -/
theorem Matrix.star_mulVec_dotProduct_mulVec_of_conjTranspose_mul_eq {k l m n α : Type*}
    [Fintype k] [Fintype l] [Fintype m] [Fintype n] [NonUnitalSemiring α] [StarRing α]
    {S : Matrix m k α} {G₁ : Matrix m n α} {G₂ : Matrix k l α} {T : Matrix l n α}
    (h : Sᴴ * G₁ = G₂ * T) (ξ : k → α) (η : n → α) :
    star (S *ᵥ ξ) ⬝ᵥ (G₁ *ᵥ η) = star ξ ⬝ᵥ (G₂ *ᵥ (T *ᵥ η)) := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, h, mulVec_mulVec, dotProduct_mulVec]

/-- The value `x* S x` of the sesquilinear form of a skew-hermitian matrix `S` on the diagonal
is skew-adjoint. -/
theorem Matrix.star_dotProduct_mulVec_self_mem_skewAdjoint {n α : Type*} [Fintype n]
    [NonUnitalRing α] [StarRing α] {S : Matrix n n α} (hS : S ∈ skewAdjoint (Matrix n n α))
    (x : n → α) :
    star x ⬝ᵥ S *ᵥ x ∈ skewAdjoint α := by
  rw [skewAdjoint.mem_iff, ← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec,
    ← star_eq_conjTranspose, skewAdjoint.mem_iff.1 hS, neg_mulVec, dotProduct_neg]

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

/-- `n` linearly independent linear forms on `ι → K` over a commutative semiring do not all vanish
at a nonzero point. -/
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
    ext a b
    obtain rfl | hab := eq_or_ne a b
    · simp [adjp_mul_apply_eq, add_comm]
    · simp [adjp_mul_apply_ne, hab]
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

/-- If `w` is orthogonal to every element of `s`, then `star u ⬝ᵥ w` takes the same value at any
two vectors `u` and `u'` that differ by an element of the span of `s`. -/
theorem Matrix.star_dotProduct_eq_of_sub_mem_span {n R : Type*} [Fintype n] [CommRing R]
    [StarRing R] {s : Set (n → R)} {w u u' : n → R} (h : ∀ v ∈ s, star v ⬝ᵥ w = 0)
    (hu : u - u' ∈ Submodule.span R s) : star u ⬝ᵥ w = star u' ⬝ᵥ w := by
  have h0 := star_dotProduct_eq_zero_of_mem_span h hu
  rwa [star_sub, sub_dotProduct, sub_eq_zero] at h0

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

/-- Over an ordered semiring, the dot product `v ⬝ᵥ v`, a sum of squares, is nonnegative. -/
@[simp]
theorem Matrix.dotProduct_self_nonneg {n R : Type*} [Fintype n] [Semiring R] [LinearOrder R]
    [IsOrderedRing R] [ExistsAddOfLE R] (v : n → R) : 0 ≤ v ⬝ᵥ v :=
  Fintype.sum_nonneg fun i ↦ mul_self_nonneg (v i)

/-- **Cauchy–Schwarz** for the dot product over an ordered commutative semiring:
`(u ⬝ᵥ v)² ≤ (u ⬝ᵥ u) (v ⬝ᵥ v)`. -/
theorem Matrix.dotProduct_sq_le_dotProduct_self_mul_dotProduct_self {n R : Type*} [Fintype n]
    [CommSemiring R] [LinearOrder R] [IsOrderedRing R] [ExistsAddOfLE R] (u v : n → R) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  classical
  have h2 (a b : R) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
    wlog hab : a ≤ b generalizing a b
    · simpa [mul_comm, add_comm] using this b a (le_of_not_ge hab)
    obtain ⟨d, rfl⟩ := exists_add_of_le hab
    calc 2 * (a * (a + d)) = 2 * (a * a) + 2 * (a * d) := by ring
      _ ≤ 2 * (a * a) + 2 * (a * d) + d ^ 2 := le_add_of_nonneg_right (sq_nonneg d)
      _ = a ^ 2 + (a + d) ^ 2 := by ring
  suffices ∀ s : Finset n,
      (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, u i * u i) * (∑ i ∈ s, v i * v i) from
    this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hcross : 2 * (u a * v a * ∑ i ∈ s, u i * v i) ≤
        u a * u a * ∑ i ∈ s, v i * v i + (∑ i ∈ s, u i * u i) * (v a * v a) := by
      calc 2 * (u a * v a * ∑ i ∈ s, u i * v i)
          = ∑ i ∈ s, 2 * ((u a * v i) * (u i * v a)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ i ∈ s, ((u a * v i) ^ 2 + (u i * v a) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ h2 _ _
        _ = u a * u a * ∑ i ∈ s, v i * v i + (∑ i ∈ s, u i * u i) * (v a * v a) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
            congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
    calc (u a * v a + ∑ i ∈ s, u i * v i) ^ 2
        = u a * u a * (v a * v a) + 2 * (u a * v a * ∑ i ∈ s, u i * v i) +
            (∑ i ∈ s, u i * v i) ^ 2 := by ring
      _ ≤ u a * u a * (v a * v a) +
            (u a * u a * ∑ i ∈ s, v i * v i + (∑ i ∈ s, u i * u i) * (v a * v a)) +
            (∑ i ∈ s, u i * u i) * ∑ i ∈ s, v i * v i :=
          add_le_add (add_le_add_right hcross _) ih
      _ = (u a * u a + ∑ i ∈ s, u i * u i) * (v a * v a + ∑ i ∈ s, v i * v i) := by ring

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

/-- **Frobenius bound** for matrix-vector multiplication:
`(B *ᵥ ξ) ⬝ᵥ (B *ᵥ ξ) ≤ (∑ p, B p ⬝ᵥ B p) * (ξ ⬝ᵥ ξ)`. -/
theorem Matrix.dotProduct_self_mulVec_le {m n R : Type*} [Fintype m] [Fintype n]
    [CommSemiring R] [LinearOrder R] [IsOrderedRing R] [ExistsAddOfLE R]
    (B : Matrix m n R) (ξ : n → R) :
    (B *ᵥ ξ) ⬝ᵥ (B *ᵥ ξ) ≤ (∑ p, B p ⬝ᵥ B p) * (ξ ⬝ᵥ ξ) := by
  calc (B *ᵥ ξ) ⬝ᵥ (B *ᵥ ξ)
      = ∑ p, (B p ⬝ᵥ ξ) ^ 2 := by simp [dotProduct, mulVec_apply, sq]
    _ ≤ ∑ p, (B p ⬝ᵥ B p) * (ξ ⬝ᵥ ξ) :=
      Finset.sum_le_sum fun p _ ↦ dotProduct_sq_le_dotProduct_self_mul_dotProduct_self _ _
    _ = (∑ p, B p ⬝ᵥ B p) * (ξ ⬝ᵥ ξ) := (Finset.sum_mul ..).symm

/-- A matrix whose entries are bounded by `M` in absolute value satisfies
`|B ξ|² ≤ #m #n M² |ξ|²`. -/
theorem Matrix.dotProduct_self_mulVec_le_of_abs_le {m n R : Type*} [Fintype m] [Fintype n]
    [CommRing R] [LinearOrder R] [IsOrderedRing R] {M : R} {B : Matrix m n R}
    (hB : ∀ p q, |B p q| ≤ M) (ξ : n → R) :
    (B *ᵥ ξ) ⬝ᵥ (B *ᵥ ξ) ≤ Fintype.card m * Fintype.card n * M ^ 2 * (ξ ⬝ᵥ ξ) := by
  refine (dotProduct_self_mulVec_le B ξ).trans <|
    mul_le_mul_of_nonneg_right ?_ (dotProduct_self_nonneg ξ)
  calc ∑ p, B p ⬝ᵥ B p
      ≤ ∑ _p : m, ∑ _q : n, M ^ 2 := Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ by
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB p q) 2
    _ = Fintype.card m * Fintype.card n * M ^ 2 := by simp [mul_assoc]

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

/-- **A small push at a coordinate makes a nonpositive form negative.** If the form of a
symmetric matrix `M` over an ordered field is nonpositive at `z` and `(M *ᵥ z) u < 0`, then it is
negative at `z + ε • Pi.single u 1` for some `ε > 0`: the push changes the form by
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
