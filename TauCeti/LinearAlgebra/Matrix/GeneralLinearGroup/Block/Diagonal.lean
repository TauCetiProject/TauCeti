/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.Block
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Prod
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Pi.Sum

/-!
# The block-diagonal embedding of a product of general linear groups

A tuple `(gᵢ)` of invertible `n × n` matrices indexed by a finite type `ι` gives the invertible
block-diagonal matrix `Matrix.blockDiagonal g` indexed by `n × ι`. This is a group homomorphism
`(ι → GL n R) →* GL (n × ι) R`, whose image is the Levi subgroup `GL n R × ⋯ × GL n R` of the
standard parabolic subgroups with equal blocks. Conjugating by it multiplies the block `X_(i,j)`
of a matrix on the left by `gᵢ` and on the right by `gⱼ⁻¹`.

The homomorphism `TauCeti.fromBlocksGL : GL m A × GL k A →* GL (m ⊕ k) A` combines two
invertible matrices so they act independently on the two summands.

## Main declarations

* `TauCeti.blockDiagonalGL`: the block-diagonal embedding `(ι → GL n R) →* GL (n × ι) R`.
* `TauCeti.submatrix_blockDiagonalGL_mul_mul_inv`: the blocks of a conjugate by a block-diagonal
  element.
* `TauCeti.blockDiagonal'GL`: the block-diagonal embedding `(∀ i, GL (m' i) R) →* GL (Σ i, m' i) R`
  with blocks of varying sizes.
* `TauCeti.blockDiagonal'GL_injective` and `TauCeti.mem_range_blockDiagonal'GL_iff`: this embedding
  is injective, and its image consists of the block diagonal invertible matrices.
* `TauCeti.star_blockDiagonal'GL` and `TauCeti.blockDiagonal'GL_mem_unitarySubgroup_iff`: this
  embedding commutes with the conjugate transpose, and preserves and reflects unitarity.
* `TauCeti.coe_fromBlocksGL` describes the underlying matrix, and
  `TauCeti.coe_fromBlocksGL_mul_fromRows` its product with a matrix split into two row blocks.
* `TauCeti.fromBlocksGL_injective` and `TauCeti.mem_range_fromBlocksGL_iff` identify the product
  with the block diagonal subgroup.
* `TauCeti.fromBlocksGL_conj_one`: a conjugate placed in the upper left block is a conjugate by a
  block diagonal matrix.
* `TauCeti.det_fromBlocksGL` computes the determinant as the product of the block determinants.
* `TauCeti.fromBlocksGL_scalar`: a scalar matrix is the block diagonal matrix of two scalar
  matrices.
* `TauCeti.exists_fromBlocksGL_one_eq` recovers the second unit when the first block is one.
* `Matrix.GeneralLinearGroup.det_fromBlocksGL` computes the determinant, as a unit, as the product
  of the block determinants.
* `Matrix.GeneralLinearGroup.toLin_fromBlocksGL` gives the induced action on pairs of vectors.
-/

public section

open Matrix

namespace TauCeti

variable (n ι R : Type*) [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] [Semiring R]

/-- The block-diagonal embedding `∏ᵢ GL n R → GL (n × ι) R` of the Levi subgroup. -/
def blockDiagonalGL : (ι → GL n R) →* GL (n × ι) R :=
  (Units.map
      (blockDiagonalRingHom n ι R : (ι → Matrix n n R) →* Matrix (n × ι) (n × ι) R)).comp
    MulEquiv.piUnits.symm.toMonoidHom

variable {n ι R}

@[simp]
theorem coe_blockDiagonalGL (g : ι → GL n R) :
    (blockDiagonalGL n ι R g : Matrix (n × ι) (n × ι) R) =
      blockDiagonal fun i => (g i : Matrix n n R) :=
  (rfl)

/-- The inverse of a Levi element is block diagonal with the inverse blocks. The high `simp`
priority makes this fire before `Matrix.coe_units_inv` turns the left side into the inverse of a
block-diagonal matrix. -/
@[simp high]
theorem coe_blockDiagonalGL_inv (g : ι → GL n R) :
    ((blockDiagonalGL n ι R g)⁻¹ : GL (n × ι) R) =
      (blockDiagonal fun i => ((g i)⁻¹ : GL n R) : Matrix (n × ι) (n × ι) R) := by
  rw [← map_inv, coe_blockDiagonalGL, Pi.inv_def]

/-- The blocks of a conjugate by a Levi element. -/
theorem submatrix_blockDiagonalGL_mul_mul_inv (g : ι → GL n R) (X : Matrix (n × ι) (n × ι) R)
    (i j : ι) :
    ((blockDiagonalGL n ι R g : Matrix (n × ι) (n × ι) R) * X *
        ((blockDiagonalGL n ι R g)⁻¹ : GL (n × ι) R)).submatrix (·, i) (·, j) =
      (g i : Matrix n n R) * X.submatrix (·, i) (·, j) * ((g j)⁻¹ : GL n R) := by
  rw [coe_blockDiagonalGL, coe_blockDiagonalGL_inv, submatrix_blockDiagonal_mul_mul_blockDiagonal]

section Sigma

variable (m' : ι → Type*) [∀ i, Fintype (m' i)] [∀ i, DecidableEq (m' i)]

variable (R) in
/-- The block-diagonal embedding `∏ᵢ GL (m' i) R → GL (Σ i, m' i) R`, with blocks of varying
sizes: the direct sum of a finite family of invertible matrices. -/
def blockDiagonal'GL : (∀ i, GL (m' i) R) →* GL (Σ i, m' i) R :=
  (Units.map (blockDiagonal'RingHom m' R :
      (∀ i, Matrix (m' i) (m' i) R) →* Matrix (Σ i, m' i) (Σ i, m' i) R)).comp
    MulEquiv.piUnits.symm.toMonoidHom

variable {m'}

@[simp]
theorem coe_blockDiagonal'GL (g : ∀ i, GL (m' i) R) :
    (blockDiagonal'GL R m' g : Matrix (Σ i, m' i) (Σ i, m' i) R) =
      blockDiagonal' fun i => (g i : Matrix (m' i) (m' i) R) :=
  (rfl)

/-- The inverse of a block-diagonal element is block diagonal with the inverse blocks. The high
`simp` priority makes this fire before `Matrix.coe_units_inv` turns the left side into the inverse
of a block-diagonal matrix. -/
@[simp high]
theorem coe_blockDiagonal'GL_inv (g : ∀ i, GL (m' i) R) :
    ((blockDiagonal'GL R m' g)⁻¹ : GL (Σ i, m' i) R) =
      (blockDiagonal' fun i => ((g i)⁻¹ : GL (m' i) R) : Matrix (Σ i, m' i) (Σ i, m' i) R) := by
  rw [← map_inv, coe_blockDiagonal'GL, Pi.inv_def]

/-- The block-diagonal embedding with blocks of varying sizes is injective. -/
theorem blockDiagonal'GL_injective : Function.Injective (blockDiagonal'GL R m') := by
  intro g h hgh
  have hval := congrArg Units.val hgh
  rw [coe_blockDiagonal'GL, coe_blockDiagonal'GL] at hval
  exact funext fun i ↦ Units.ext (congrFun (blockDiagonal'_injective hval) i)

/-- An invertible matrix lies in the image of the block-diagonal embedding with blocks of varying
sizes if and only if it is block diagonal. Its inverse is then block diagonal as well. -/
theorem mem_range_blockDiagonal'GL_iff {u : GL (Σ i, m' i) R} :
    u ∈ (blockDiagonal'GL R m').range ↔ ∀ i j, i.1 ≠ j.1 → u.val i j = 0 := by
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨g, rfl⟩ i j hij
    rw [coe_blockDiagonal'GL, blockDiagonal'_apply_ne _ _ _ hij]
  have h : blockDiagonal' (fun k ↦ u.val.submatrix (Sigma.mk k) (Sigma.mk k)) = u.val := by
    ext ⟨i, a⟩ ⟨j, b⟩
    obtain rfl | hij := eq_or_ne i j
    · rw [blockDiagonal'_apply_eq, submatrix_apply]
    · rw [blockDiagonal'_apply_ne _ _ _ hij, hu _ _ hij]
  -- the diagonal blocks of `u` and `u⁻¹` are inverse to each other
  have h₁ (k : ι) : u.val.submatrix (Sigma.mk k) (Sigma.mk k) *
      u⁻¹.val.submatrix (Sigma.mk k) (Sigma.mk k) = 1 :=
    (submatrix_blockDiagonal'_mul _ _ k _).symm.trans <| by
      rw [h, u.mul_inv, submatrix_one _ sigma_mk_injective]
  have h₂ (k : ι) : u⁻¹.val.submatrix (Sigma.mk k) (Sigma.mk k) *
      u.val.submatrix (Sigma.mk k) (Sigma.mk k) = 1 :=
    (submatrix_mul_blockDiagonal' _ _ _ k).symm.trans <| by
      rw [h, u.inv_mul, submatrix_one _ sigma_mk_injective]
  exact ⟨fun k ↦ ⟨_, _, h₁ k, h₂ k⟩, Units.ext ((coe_blockDiagonal'GL _).trans h)⟩

/-- The block-diagonal embedding commutes with the star operation of the general linear group, the
conjugate transpose. -/
@[simp]
theorem star_blockDiagonal'GL [StarRing R] (g : ∀ i, GL (m' i) R) :
    star (blockDiagonal'GL R m' g) = blockDiagonal'GL R m' (star g) := by
  ext1
  simp only [Units.coe_star, coe_blockDiagonal'GL, star_eq_conjTranspose,
    blockDiagonal'_conjTranspose, Pi.star_apply]

/-- A block-diagonal invertible matrix is unitary if and only if its blocks are unitary. -/
theorem blockDiagonal'GL_mem_unitarySubgroup_iff [StarRing R] {g : ∀ i, GL (m' i) R} :
    blockDiagonal'GL R m' g ∈ unitarySubgroup (GL (Σ i, m' i) R) ↔
      ∀ i, g i ∈ unitarySubgroup (GL (m' i) R) := by
  simp only [mem_unitarySubgroup_iff, Unitary.mem_iff, star_blockDiagonal'GL, ← map_mul,
    map_eq_one_iff _ blockDiagonal'GL_injective, funext_iff, Pi.mul_apply, Pi.star_apply,
    Pi.one_apply, forall_and]

end Sigma

end TauCeti

namespace TauCeti

variable {A : Type*} [Semiring A] {m k : Type*} [DecidableEq m] [Fintype m] [DecidableEq k]
  [Fintype k]

/-- The **block diagonal homomorphism** `(u, v) ↦ u ⊕ v` from `GL m A × GL k A` to
`GL (m ⊕ k) A`. -/
def fromBlocksGL : GL m A × GL k A →* GL (m ⊕ k) A where
  toFun u :=
    { val := fromBlocks u.1 0 0 u.2
      inv := fromBlocks ↑u.1⁻¹ 0 0 ↑u.2⁻¹
      val_inv := by simp [fromBlocks_multiply]
      inv_val := by simp [fromBlocks_multiply] }
  map_one' := Units.ext (by simp)
  map_mul' u v := Units.ext (by simp [fromBlocks_multiply])

/-- The matrix underlying a block diagonal invertible matrix. -/
@[simp]
theorem coe_fromBlocksGL (u : GL m A × GL k A) :
    (fromBlocksGL u : Matrix (m ⊕ k) (m ⊕ k) A) = fromBlocks u.1 0 0 u.2 :=
  (rfl)

/-- A block diagonal invertible matrix multiplies a matrix split into two row blocks blockwise. -/
theorem coe_fromBlocksGL_mul_fromRows {p : Type*} (u : GL m A × GL k A) (B : Matrix m p A)
    (C : Matrix k p A) :
    (fromBlocksGL u : Matrix (m ⊕ k) (m ⊕ k) A) * fromRows B C =
      fromRows ((u.1 : Matrix m m A) * B) ((u.2 : Matrix k k A) * C) := by
  simp [fromBlocks_mul_fromRows]

/-- The block diagonal homomorphism is injective. -/
theorem fromBlocksGL_injective :
    Function.Injective (fromBlocksGL : GL m A × GL k A →* GL (m ⊕ k) A) := by
  intro u v huv
  have h := congrArg Units.val huv
  rw [coe_fromBlocksGL, coe_fromBlocksGL] at h
  obtain ⟨h₁, -, -, h₂⟩ := fromBlocks_inj.1 h
  exact Prod.ext (Units.ext h₁) (Units.ext h₂)

/-- Placing a conjugate `g e g⁻¹` in the upper left block, with the identity in the lower right
block, conjugates `e ⊕ 1` by `g ⊕ v`, for any invertible matrix `v`. -/
theorem fromBlocksGL_conj_one (g e : GL m A) (v : GL k A) :
    fromBlocksGL (g * e * g⁻¹, 1) =
      fromBlocksGL (g, v) * fromBlocksGL (e, 1) * (fromBlocksGL (g, v))⁻¹ := by
  rw [← map_inv, ← map_mul, ← map_mul]
  simp

/-- An invertible matrix lies in the range of `fromBlocksGL` if and only if both of its
off-diagonal blocks vanish. -/
theorem mem_range_fromBlocksGL_iff {g : GL (m ⊕ k) A} :
    g ∈ (fromBlocksGL : GL m A × GL k A →* GL (m ⊕ k) A).range ↔
      (g : Matrix (m ⊕ k) (m ⊕ k) A).toBlocks₁₂ = 0 ∧
        (g : Matrix (m ⊕ k) (m ⊕ k) A).toBlocks₂₁ = 0 := by
  refine ⟨?_, fun ⟨h₁₂, h₂₁⟩ ↦ ?_⟩
  · rintro ⟨⟨u, v⟩, rfl⟩
    simp
  set M : Matrix (m ⊕ k) (m ⊕ k) A := ↑g
  set N : Matrix (m ⊕ k) (m ⊕ k) A := ↑g⁻¹
  have hM : M = fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ := by
    rw [← h₁₂, ← h₂₁, fromBlocks_toBlocks]
  have hMN : M * N = 1 := g.mul_inv
  have hNM : N * M = 1 := g.inv_mul
  rw [hM, ← fromBlocks_toBlocks N, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at hMN hNM
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at hMN hNM
  exact ⟨(⟨M.toBlocks₁₁, N.toBlocks₁₁, hMN.1, hNM.1⟩,
    ⟨M.toBlocks₂₂, N.toBlocks₂₂, hMN.2.2.2, hNM.2.2.2⟩),
    Units.ext (by rw [coe_fromBlocksGL]; exact hM.symm)⟩

/-- The determinant of a block-diagonal unit is the product of its block determinants. -/
theorem det_fromBlocksGL {R a b : Type*} [CommRing R]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (h : GL b R) (k : GL a R) :
    (fromBlocksGL (h, k) : Matrix (b ⊕ a) (b ⊕ a) R).det = h.val.det * k.val.det := by
  rw [coe_fromBlocksGL, det_fromBlocks_zero₂₁]

/-- The block diagonal matrix of two scalar matrices `z` is the scalar matrix `z`. -/
@[simp]
theorem fromBlocksGL_scalar (z : Aˣ) :
    fromBlocksGL (GeneralLinearGroup.scalar m z, GeneralLinearGroup.scalar k z) =
      GeneralLinearGroup.scalar (m ⊕ k) z :=
  Units.ext (by simp [fromBlocks_diagonal])

/-- An invertible matrix of the block form `fromBlocks 1 0 0 D` is the block diagonal matrix of
the identity and an invertible matrix with underlying matrix `D`. -/
theorem exists_fromBlocksGL_one_eq {g : GL (m ⊕ k) A} {D : Matrix k k A}
    (hg : (g : Matrix (m ⊕ k) (m ⊕ k) A) = fromBlocks 1 0 0 D) :
    ∃ u : GL k A, (u : Matrix k k A) = D ∧ fromBlocksGL (1, u) = g := by
  obtain ⟨⟨v, u⟩, h⟩ := (mem_range_fromBlocksGL_iff (g := g)).mpr (by simp [hg])
  have he := (congrArg Units.val h).trans hg
  rw [coe_fromBlocksGL] at he
  obtain ⟨hv, _, _, hu⟩ := fromBlocks_inj.mp he
  have hv1 : v = 1 := Units.ext hv
  exact ⟨u, hu, hv1 ▸ h⟩

end TauCeti

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The determinant, as a unit, of a block-diagonal invertible matrix is the product of the
determinants of the blocks. -/
@[simp]
theorem det_fromBlocksGL (u : GL n R × GL m R) :
    GeneralLinearGroup.det (TauCeti.fromBlocksGL u) =
      GeneralLinearGroup.det u.1 * GeneralLinearGroup.det u.2 :=
  Units.ext (by simp [val_det_apply])

/-- Under `Matrix.GeneralLinearGroup.toLin`, a block-diagonal invertible matrix is the product
automorphism of the blocks, transported along `(n → R) × (m → R) ≃ (n ⊕ m → R)`. -/
theorem toLin_fromBlocksGL (g : GL n R) (h : GL m R) :
    toLin (TauCeti.fromBlocksGL (g, h)) =
      LinearMap.GeneralLinearGroup.congrLinearEquiv
        (LinearEquiv.sumArrowLequivProdArrow n m R R).symm
        (LinearMap.GeneralLinearGroup.prodMap (toLin g) (toLin h)) := by
  apply Units.ext
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨⟨x, y⟩, rfl⟩ := (LinearEquiv.sumArrowLequivProdArrow n m R R).symm.surjective v
  simp [LinearMap.GeneralLinearGroup.congrLinearEquiv_apply, TauCeti.coe_fromBlocksGL,
    LinearEquiv.sumArrowLequivProdArrow_symm_apply, Matrix.fromBlocks_mulVec]

end Matrix.GeneralLinearGroup
