/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import Mathlib.Tactic.NoncommRing
import TauCeti.Data.Matrix.Block

/-!
# Fractional linear maps of block matrices

A square block matrix `g = [[A, B], [C, D]]` on `n ⊕ n` acts on square matrices on `n` by the
fractional linear formula `g · z = (A z + B) (C z + D)⁻¹` (`Matrix.blockFractionalLinear`), with
Mathlib's matrix inverse. The numerator `A z + B` is `Matrix.blockNum g z` and the denominator, or
*automorphy factor*, `J(g, z) = C z + D` is `Matrix.blockDenom g z`. Over a commutative ring the
numerator and denominator of a product are linear in those of the right factor, which gives the
cocycle relation `J(g h, z) = J(g, h · z) J(h, z)` and the compatibility
`(g h) · z = g · (h · z)` wherever `J(h, z)` is invertible.

Over a commutative star ring there is a second automorphy factor
`J'(g, z) = conj C zᵀ + conj D` (`Matrix.blockConjDenom`), the entrywise conjugate of `J(g, zᴴ)`.

The unitary group `U(n, n)` of the skew-hermitian form with Gram matrix
`Matrix.J n R = [[0, -1], [1, 0]]` is `Matrix.unitaryGroupOf (Matrix.J n R)`. Its elements are
characterized by three block identities (`Matrix.mem_unitaryGroupOf_J_iff`), from which
`J(g, z)ᴴ (A w + B) - (A z + B)ᴴ J(g, w) = w - zᴴ`. This identity is what makes `U(n, n)` act on the
hermitian upper half space through `Matrix.blockFractionalLinear`, with the two automorphy factors
satisfying the cocycle relation; that action is developed over `ℂ` in
`TauCeti.Analysis.Complex.HermitianUpperHalfSpace`.

## Main definitions

* `Matrix.blockNum g z`: the numerator `A z + B`.
* `Matrix.blockDenom g z`: the automorphy factor `C z + D`.
* `Matrix.blockFractionalLinear g z`: the fractional linear map `(A z + B) (C z + D)⁻¹`.
* `Matrix.blockConjDenom g z`: the conjugate automorphy factor `conj C zᵀ + conj D`.

## Main results

* `Matrix.blockDenom_mul_of_isUnit` and `Matrix.blockFractionalLinear_mul_of_isUnit`: the cocycle
  relation and compatibility with products, whenever `J(h, z)` is invertible.
* `Matrix.blockConjDenom_eq_map_blockDenom`: `J'(g, z)` is the entrywise conjugate of `J(g, zᴴ)`.
* `Matrix.star_mul_J_mul_eq_J_iff` and `Matrix.mem_unitaryGroupOf_J_iff`: the block equations of
  `U(n, n)`.
* `Matrix.conjTranspose_blockDenom_mul_blockNum_sub`: for `g ∈ U(n, n)`,
  `J(g, z)ᴴ (A w + B) - (A z + B)ᴴ J(g, w) = w - zᴴ`.
* `Matrix.conjTranspose_blockFractionalLinear_sub`: for `g ∈ U(n, n)` with `J(g, z)` invertible,
  `(g · z)ᴴ - g · z = J(g, z)⁻ᴴ (zᴴ - z) J(g, z)⁻¹`.

## References

* G. Shimura, *Arithmeticity in the theory of automorphic forms*, Mathematical Surveys and
  Monographs 82, American Mathematical Society (2000), for the factors `μ(g, z) = C z + D` and
  `λ(g, z) = conj C zᵀ + conj D` of the unitary group of `[[0, -1], [1, 0]]`.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n]

section Semiring

variable [Semiring R]

/-- The **numerator** `A z + B` of the fractional linear map of a block matrix
`g = [[A, B], [C, D]]` at a square matrix `z`. -/
def blockNum (g : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) : Matrix n n R :=
  g.toBlocks₁₁ * z + g.toBlocks₁₂

/-- The **automorphy factor** `J(g, z) = C z + D` of a block matrix `g = [[A, B], [C, D]]` at a
square matrix `z`: the denominator of its fractional linear map. -/
def blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) : Matrix n n R :=
  g.toBlocks₂₁ * z + g.toBlocks₂₂

theorem blockNum_def (g : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) :
    blockNum g z = g.toBlocks₁₁ * z + g.toBlocks₁₂ :=
  (rfl)

theorem blockDenom_def (g : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) :
    blockDenom g z = g.toBlocks₂₁ * z + g.toBlocks₂₂ :=
  (rfl)

@[simp]
theorem blockNum_fromBlocks (A B C D z : Matrix n n R) :
    blockNum (fromBlocks A B C D) z = A * z + B := by
  simp [blockNum_def]

@[simp]
theorem blockDenom_fromBlocks (A B C D z : Matrix n n R) :
    blockDenom (fromBlocks A B C D) z = C * z + D := by
  simp [blockDenom_def]

/-- The numerator of a product is linear in the numerator and the denominator of the right
factor: `A_{g h} z + B_{g h} = A_g (A_h z + B_h) + B_g (C_h z + D_h)`. -/
theorem blockNum_mul (g h : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) :
    blockNum (g * h) z = g.toBlocks₁₁ * blockNum h z + g.toBlocks₁₂ * blockDenom h z := by
  simp only [blockNum_def, blockDenom_def, toBlocks₁₁_mul, toBlocks₁₂_mul, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- The automorphy factor of a product is linear in the numerator and the denominator of the
right factor: `C_{g h} z + D_{g h} = C_g (A_h z + B_h) + D_g (C_h z + D_h)`. -/
theorem blockDenom_mul (g h : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) :
    blockDenom (g * h) z = g.toBlocks₂₁ * blockNum h z + g.toBlocks₂₂ * blockDenom h z := by
  simp only [blockNum_def, blockDenom_def, toBlocks₂₁_mul, toBlocks₂₂_mul, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_assoc]
  abel

variable [DecidableEq n]

@[simp]
theorem blockNum_one (z : Matrix n n R) : blockNum 1 z = z := by
  simp [← fromBlocks_one]

@[simp]
theorem blockDenom_one (z : Matrix n n R) : blockDenom 1 z = 1 := by
  simp [← fromBlocks_one]

end Semiring

/-- An upper block triangular matrix `[[A, B], [0, D]]`, such as an element of a Siegel
parabolic subgroup, has constant automorphy factor `D`. -/
theorem blockDenom_of_toBlocks₂₁_eq_zero [Semiring R] {g : Matrix (n ⊕ n) (n ⊕ n) R}
    (hg : g.toBlocks₂₁ = 0) (z : Matrix n n R) : blockDenom g z = g.toBlocks₂₂ := by
  simp [blockDenom_def, hg]

section CommRing

variable [CommRing R] [DecidableEq n]

/-- The **fractional linear map** `g · z = (A z + B) (C z + D)⁻¹` of a block matrix
`g = [[A, B], [C, D]]`, with Mathlib's matrix inverse (which is `0` when `C z + D` is singular). -/
noncomputable def blockFractionalLinear (g : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) :
    Matrix n n R :=
  blockNum g z * (blockDenom g z)⁻¹

theorem blockFractionalLinear_def (g : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) :
    blockFractionalLinear g z = blockNum g z * (blockDenom g z)⁻¹ :=
  (rfl)

@[simp]
theorem blockFractionalLinear_one (z : Matrix n n R) : blockFractionalLinear 1 z = z := by
  rw [blockFractionalLinear_def, blockNum_one, blockDenom_one, inv_one, Matrix.mul_one]

variable {g h : Matrix (n ⊕ n) (n ⊕ n) R} {z : Matrix n n R}

/-- The numerator of `h` at `z` is the value of the fractional linear map times its denominator,
whenever the denominator is invertible. -/
theorem blockFractionalLinear_mul_blockDenom (hh : IsUnit (blockDenom h z).det) :
    blockFractionalLinear h z * blockDenom h z = blockNum h z := by
  rw [blockFractionalLinear_def, nonsing_inv_mul_cancel_right _ _ hh]

/-- **The cocycle relation for the numerator**, `A_{g h} z + B_{g h} = (A_g (h · z) + B_g) J(h, z)`,
whenever `J(h, z)` is invertible. -/
theorem blockNum_mul_of_isUnit (hh : IsUnit (blockDenom h z).det) :
    blockNum (g * h) z = blockNum g (blockFractionalLinear h z) * blockDenom h z := by
  rw [blockNum_mul, blockNum_def g, Matrix.add_mul, Matrix.mul_assoc,
    blockFractionalLinear_mul_blockDenom hh]

/-- **The cocycle relation** `J(g h, z) = J(g, h · z) J(h, z)` for the automorphy factor, whenever
`J(h, z)` is invertible. -/
theorem blockDenom_mul_of_isUnit (hh : IsUnit (blockDenom h z).det) :
    blockDenom (g * h) z = blockDenom g (blockFractionalLinear h z) * blockDenom h z := by
  rw [blockDenom_mul, blockDenom_def g, Matrix.add_mul, Matrix.mul_assoc,
    blockFractionalLinear_mul_blockDenom hh]

/-- **Compatibility with products**, `(g h) · z = g · (h · z)`, whenever `J(h, z)` is invertible. -/
theorem blockFractionalLinear_mul_of_isUnit (hh : IsUnit (blockDenom h z).det) :
    blockFractionalLinear (g * h) z = blockFractionalLinear g (blockFractionalLinear h z) := by
  rw [blockFractionalLinear_def (g * h), blockNum_mul_of_isUnit hh, blockDenom_mul_of_isUnit hh,
    Matrix.mul_inv_rev, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hh,
    blockFractionalLinear_def g]

end CommRing

section StarRing

variable [CommRing R] [StarRing R]

/-- The **conjugate automorphy factor** `J'(g, z) = conj C zᵀ + conj D` of a block matrix
`g = [[A, B], [C, D]]` at a square matrix `z`, where `conj` is the entrywise involution. It is the
entrywise conjugate of `J(g, zᴴ)` (`Matrix.blockConjDenom_eq_map_blockDenom`). -/
def blockConjDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) : Matrix n n R :=
  g.toBlocks₂₁.map star * zᵀ + g.toBlocks₂₂.map star

theorem blockConjDenom_def (g : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) :
    blockConjDenom g z = g.toBlocks₂₁.map star * zᵀ + g.toBlocks₂₂.map star :=
  (rfl)

/-- The conjugate automorphy factor `J'(g, z)` is the entrywise conjugate of `J(g, zᴴ)`. -/
theorem blockConjDenom_eq_map_blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) :
    blockConjDenom g z = (blockDenom g zᴴ).map star := by
  rw [blockConjDenom_def, blockDenom_def]
  ext i j
  simp [Matrix.mul_apply, star_sum, mul_comm]

/-- The entrywise conjugate of `J'(g, z)` is `J(g, zᴴ)`. -/
theorem map_blockConjDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) :
    (blockConjDenom g z).map star = blockDenom g zᴴ := by
  rw [blockConjDenom_eq_map_blockDenom, Matrix.map_map]
  simp [Function.comp_def]

/-- The determinant of `J'(g, z)` is the conjugate of the determinant of `J(g, zᴴ)`. -/
theorem det_blockConjDenom [DecidableEq n] (g : Matrix (n ⊕ n) (n ⊕ n) R) (z : Matrix n n R) :
    (blockConjDenom g z).det = star (blockDenom g zᴴ).det := by
  rw [blockConjDenom_eq_map_blockDenom, ← det_transpose, ← det_conjTranspose]
  -- `Mᴴ` is by definition `Mᵀ.map star`, which is `(M.map star)ᵀ`
  rfl

@[simp]
theorem blockConjDenom_fromBlocks (A B C D z : Matrix n n R) :
    blockConjDenom (fromBlocks A B C D) z = C.map star * zᵀ + D.map star := by
  simp [blockConjDenom_def]

/-- An upper block triangular matrix `[[A, B], [0, D]]` has constant conjugate automorphy factor
`conj D`. -/
theorem blockConjDenom_of_toBlocks₂₁_eq_zero {g : Matrix (n ⊕ n) (n ⊕ n) R}
    (hg : g.toBlocks₂₁ = 0) (z : Matrix n n R) : blockConjDenom g z = g.toBlocks₂₂.map star := by
  simp [blockConjDenom_def, hg]

@[simp]
theorem blockConjDenom_one [DecidableEq n] (z : Matrix n n R) : blockConjDenom 1 z = 1 := by
  simp [← fromBlocks_one]

/-! ### The unitary group `U(n, n)` of `[[0, -1], [1, 0]]` -/

variable [DecidableEq n]

/-- **The block equations of `U(n, n)`.** A block matrix `M = [[A, B], [C, D]]` preserves the
skew-hermitian form of Gram matrix `Matrix.J n R = [[0, -1], [1, 0]]`, that is
`star M * J * M = J`, exactly when `Cᴴ A = Aᴴ C`, `Dᴴ B = Bᴴ D` and `Aᴴ D - Cᴴ B = 1`. -/
theorem star_mul_J_mul_eq_J_iff (M : Matrix (n ⊕ n) (n ⊕ n) R) :
    star M * J n R * M = J n R ↔
      M.toBlocks₂₁ᴴ * M.toBlocks₁₁ = M.toBlocks₁₁ᴴ * M.toBlocks₂₁ ∧
        M.toBlocks₂₂ᴴ * M.toBlocks₁₂ = M.toBlocks₁₂ᴴ * M.toBlocks₂₂ ∧
        M.toBlocks₁₁ᴴ * M.toBlocks₂₂ - M.toBlocks₂₁ᴴ * M.toBlocks₁₂ = 1 := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  set A := M.toBlocks₁₁
  set B := M.toBlocks₁₂
  set C := M.toBlocks₂₁
  set D := M.toBlocks₂₂
  -- `Mᴴ J M = [[Cᴴ A - Aᴴ C, Cᴴ B - Aᴴ D], [Dᴴ A - Bᴴ C, Dᴴ B - Bᴴ D]]`, whose lower-left block is
  -- minus the conjugate transpose of its upper-right block.
  rw [star_eq_conjTranspose, J, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_inj]
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero]
  constructor
  · rintro ⟨h₁₁, h₁₂, -, h₂₂⟩
    refine ⟨(add_neg_eq_zero.1 h₁₁), (add_neg_eq_zero.1 h₂₂), ?_⟩
    rw [← neg_neg (1 : Matrix n n R), ← h₁₂]
    abel
  · rintro ⟨h₁, h₂, h₃⟩
    have h₄ : Dᴴ * A - Bᴴ * C = 1 := by
      simpa [conjTranspose_sub, conjTranspose_mul] using congrArg conjTranspose h₃
    refine ⟨by rw [h₁]; abel, ?_, ?_, by rw [h₂]; abel⟩
    · rw [← h₃]
      abel
    · rw [← h₄]
      abel

/-- **The block equations of `U(n, n)`.** An invertible block matrix `g = [[A, B], [C, D]]` lies in
the unitary group of `Matrix.J n R = [[0, -1], [1, 0]]` exactly when `Cᴴ A = Aᴴ C`, `Dᴴ B = Bᴴ D`
and `Aᴴ D - Cᴴ B = 1`. -/
theorem mem_unitaryGroupOf_J_iff {g : GL (n ⊕ n) R} :
    g ∈ unitaryGroupOf (J n R) ↔
      (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₁ᴴ * (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₁ =
          (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₁ᴴ *
            (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₁ ∧
        (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₂ᴴ * (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₂ =
          (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₂ᴴ *
            (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₂ ∧
        (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₁ᴴ * (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₂ -
          (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₁ᴴ *
            (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₂ = 1 := by
  rw [mem_unitaryGroupOf_iff, star_mul_J_mul_eq_J_iff]

variable {g : GL (n ⊕ n) R}

/-- **The fundamental identity of `U(n, n)`.** For `g = [[A, B], [C, D]]` in the unitary group of
`[[0, -1], [1, 0]]` and square matrices `z`, `w`,
`J(g, z)ᴴ (A w + B) - (A z + B)ᴴ J(g, w) = w - zᴴ`. -/
theorem conjTranspose_blockDenom_mul_blockNum_sub (hg : g ∈ unitaryGroupOf (J n R))
    (z w : Matrix n n R) :
    (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z)ᴴ * blockNum (g : Matrix (n ⊕ n) (n ⊕ n) R) w -
        (blockNum (g : Matrix (n ⊕ n) (n ⊕ n) R) z)ᴴ *
          blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) w =
      w - zᴴ := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_unitaryGroupOf_J_iff.1 hg
  set A := (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₁
  set B := (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₂
  set C := (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₁
  set D := (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₂
  have h₄ : Dᴴ * A - Bᴴ * C = 1 := by
    simpa [conjTranspose_sub, conjTranspose_mul] using congrArg conjTranspose h₃
  calc _ = zᴴ * (Cᴴ * A - Aᴴ * C) * w - zᴴ * (Aᴴ * D - Cᴴ * B) +
        (Dᴴ * A - Bᴴ * C) * w + (Dᴴ * B - Bᴴ * D) := by
        simp only [blockDenom_def, blockNum_def, conjTranspose_add, conjTranspose_mul]
        noncomm_ring
    _ = w - zᴴ := by
        rw [h₁, h₂, h₃, h₄, sub_self, sub_self]
        noncomm_ring

/-- If `J(g, z)` kills a vector `v`, then `v` is isotropic for `z - zᴴ`, for `g ∈ U(n, n)`. -/
theorem dotProduct_sub_conjTranspose_mulVec_eq_zero (hg : g ∈ unitaryGroupOf (J n R))
    {z : Matrix n n R} {v : n → R} (hv : blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z *ᵥ v = 0) :
    star v ⬝ᵥ ((z - zᴴ) *ᵥ v) = 0 := by
  rw [← conjTranspose_blockDenom_mul_blockNum_sub hg z z]
  simp [sub_mulVec, ← mulVec_mulVec, hv, dotProduct_mulVec, ← star_mulVec]

/-- If `g ∈ U(n, n)` fixes `w` in the sense `A w + B = w J(g, w)`, then `J(g, w)` preserves the
form `w - wᴴ`: `J(g, w)ᴴ (w - wᴴ) J(g, w) = w - wᴴ`. -/
theorem conjTranspose_blockDenom_mul_sub_mul_blockDenom (hg : g ∈ unitaryGroupOf (J n R))
    {w : Matrix n n R}
    (hw : blockNum (g : Matrix (n ⊕ n) (n ⊕ n) R) w =
      w * blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) w) :
    (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) w)ᴴ * (w - wᴴ) *
        blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) w =
      w - wᴴ := by
  have h := conjTranspose_blockDenom_mul_blockNum_sub hg w w
  rw [hw, conjTranspose_mul] at h
  refine Eq.trans ?_ h
  noncomm_ring

/-- If `g ∈ U(n, n)` fixes `z` in the sense `A z + B = z J(g, z)`, with `J(g, z)` invertible, then
it fixes `zᴴ` in the same sense. -/
theorem blockNum_conjTranspose_eq_mul (hg : g ∈ unitaryGroupOf (J n R)) {z : Matrix n n R}
    (hz : IsUnit (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z).det)
    (hfix : blockNum (g : Matrix (n ⊕ n) (n ⊕ n) R) z =
      z * blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z) :
    blockNum (g : Matrix (n ⊕ n) (n ⊕ n) R) zᴴ =
      zᴴ * blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) zᴴ := by
  have h := conjTranspose_blockDenom_mul_blockNum_sub hg z zᴴ
  rw [sub_self, hfix, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_sub,
    ← Matrix.mul_zero (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z)ᴴ] at h
  have hz' : IsUnit (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z)ᴴ := by
    rw [isUnit_iff_isUnit_det, det_conjTranspose]
    exact hz.star
  exact sub_eq_zero.1 (hz'.mul_left_cancel h)

/-- **The imaginary part of the fractional linear map.** For `g ∈ U(n, n)` with `J(g, z)`
invertible, `(g · z)ᴴ - g · z = J(g, z)⁻ᴴ (zᴴ - z) J(g, z)⁻¹`. -/
theorem conjTranspose_blockFractionalLinear_sub (hg : g ∈ unitaryGroupOf (J n R))
    {z : Matrix n n R} (hz : IsUnit (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z).det) :
    (blockFractionalLinear (g : Matrix (n ⊕ n) (n ⊕ n) R) z)ᴴ -
        blockFractionalLinear (g : Matrix (n ⊕ n) (n ⊕ n) R) z =
      (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z)⁻¹ᴴ * (zᴴ - z) *
        (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z)⁻¹ := by
  have h := conjTranspose_blockDenom_mul_blockNum_sub hg z z
  rw [blockFractionalLinear_def] at ⊢
  generalize blockNum (g : Matrix (n ⊕ n) (n ⊕ n) R) z = P at h ⊢
  generalize blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z = Q at h hz ⊢
  have hQh : IsUnit Qᴴ.det := by rwa [det_conjTranspose, isUnit_star]
  rw [← neg_sub z zᴴ, ← h, neg_sub, conjTranspose_mul, conjTranspose_nonsing_inv, Matrix.mul_sub,
    Matrix.sub_mul]
  simp only [Matrix.mul_assoc]
  rw [mul_nonsing_inv _ hz, Matrix.mul_one, nonsing_inv_mul_cancel_left _ _ hQh]

/-- For `g ∈ U(n, n)` with `J(g, z)` and `J(g, zᴴ)` invertible, `g · zᴴ = (g · z)ᴴ`. -/
theorem blockFractionalLinear_conjTranspose (hg : g ∈ unitaryGroupOf (J n R)) {z : Matrix n n R}
    (hz : IsUnit (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z).det)
    (hz' : IsUnit (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) zᴴ).det) :
    blockFractionalLinear (g : Matrix (n ⊕ n) (n ⊕ n) R) zᴴ =
      (blockFractionalLinear (g : Matrix (n ⊕ n) (n ⊕ n) R) z)ᴴ := by
  -- `J(g, z)ᴴ (A zᴴ + B) = (A z + B)ᴴ J(g, zᴴ)` by the fundamental identity at `w = zᴴ`
  have h := sub_eq_zero.1 ((conjTranspose_blockDenom_mul_blockNum_sub hg z zᴴ).trans (sub_self _))
  set Q := blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z
  have hQh : IsUnit Qᴴ.det := by rwa [det_conjTranspose, isUnit_star]
  rw [blockFractionalLinear_def, blockFractionalLinear_def, conjTranspose_mul,
    conjTranspose_nonsing_inv, ← nonsing_inv_mul_cancel_left _
      (blockNum (g : Matrix (n ⊕ n) (n ⊕ n) R) zᴴ) hQh, h, Matrix.mul_assoc, Matrix.mul_assoc,
    mul_nonsing_inv _ hz', Matrix.mul_one]

end StarRing

end Matrix
