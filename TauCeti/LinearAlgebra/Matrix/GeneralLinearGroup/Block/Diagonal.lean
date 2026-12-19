/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Prod
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Pi.Sum

/-!
# Block diagonal invertible matrices

The homomorphism `TauCeti.fromBlocksGL : GL m A × GL k A →* GL (m ⊕ k) A` combines two
invertible matrices so they act independently on the two summands.

## Main declarations

* `TauCeti.coe_fromBlocksGL` describes the underlying matrix.
* `TauCeti.fromBlocksGL_injective` and `TauCeti.mem_range_fromBlocksGL_iff` identify the product
  with the block diagonal subgroup.
* `TauCeti.det_fromBlocksGL` computes the determinant as the product of the block determinants.
* `TauCeti.exists_fromBlocksGL_one_eq` recovers the second unit when the first block is one.
* `Matrix.GeneralLinearGroup.toLin_fromBlocksGL` gives the induced action on pairs of vectors.
-/

public section

open Matrix

namespace TauCeti

variable {A : Type*} [Ring A] {m k : Type*} [DecidableEq m] [Fintype m] [DecidableEq k]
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

/-- The block diagonal homomorphism is injective. -/
theorem fromBlocksGL_injective :
    Function.Injective (fromBlocksGL : GL m A × GL k A →* GL (m ⊕ k) A) := by
  intro u v huv
  have h := congrArg Units.val huv
  rw [coe_fromBlocksGL, coe_fromBlocksGL] at h
  obtain ⟨h₁, -, -, h₂⟩ := fromBlocks_inj.1 h
  exact Prod.ext (Units.ext h₁) (Units.ext h₂)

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


/-- An invertible matrix of the block form `fromBlocks 1 0 0 D` is the block diagonal matrix of
the identity and an invertible matrix with underlying matrix `D`. -/
theorem exists_fromBlocksGL_one_eq {g : GL (m ⊕ k) A} {D : Matrix k k A}
    (hg : (g : Matrix (m ⊕ k) (m ⊕ k) A) = fromBlocks 1 0 0 D) :
    ∃ u : GL k A, (u : Matrix k k A) = D ∧ fromBlocksGL (1, u) = g := by
  set M : Matrix (m ⊕ k) (m ⊕ k) A := ↑g⁻¹
  have h₁ : (g : Matrix (m ⊕ k) (m ⊕ k) A) * M = 1 := g.mul_inv
  have h₂ : M * (g : Matrix (m ⊕ k) (m ⊕ k) A) = 1 := g.inv_mul
  rw [hg, ← fromBlocks_toBlocks M, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at h₁ h₂
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add] at h₁ h₂
  obtain ⟨-, -, -, hDM⟩ := h₁
  obtain ⟨-, -, -, hMD⟩ := h₂
  exact ⟨⟨D, M.toBlocks₂₂, hDM, hMD⟩, rfl, Units.ext (by simp [hg])⟩

end TauCeti

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
variable {m : Type*} [Fintype m] [DecidableEq m]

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
