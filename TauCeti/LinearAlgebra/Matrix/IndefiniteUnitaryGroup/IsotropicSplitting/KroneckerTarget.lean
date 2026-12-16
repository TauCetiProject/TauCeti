/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# The splitting of a space of maps induced by its target

A splitting `D` of a hermitian matrix `A` over a core `A₀` induces a splitting of the maps
from a nonsingular hermitian space with Gram matrix `B` to the space with Gram matrix `A`.
Index a matrix `X` of such a map by its row and column. The form on maps has Gram matrix
`A ⊗ₖ B⁻¹ᵀ`. The first frame sends `Z` to `D.k * Z * B`, so the pairing with the opposite
frame `Z ↦ D.l * Z` is the identity.

* `TauCeti.IsotropicSplitting.kroneckerTarget` constructs the splitting over `A₀ ⊗ₖ B⁻¹ᵀ`.
* `kroneckerTarget_kCoord_mulVec`, `kroneckerTarget_lCoord_mulVec` and
  `kroneckerTarget_ιCoord_mulVec` identify the three coordinates on matrices.
  The coordinate along the opposite frame, which indexes the slices, is `D.lCoord * X`.
* `kroneckerTarget_coords_eq_iff` reconstructs a map from all three matrix coordinates.
* `kronecker_mul_kroneckerTarget_k` and `kroneckerTarget_ιCoord_mul_kronecker_mul_ι`
  compute the frame action and the core block for use in the parabolic law.

The frames follow `New.Space.Splitting.homTarget` in
[grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/MixedModel.lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open Matrix
open scoped Kronecker

namespace TauCeti.IsotropicSplitting

-- The four vanishing Gram blocks only use orthogonality in the target.
private theorem kronecker_gram_eq_zero {R n i j m : Type*} [CommSemiring R] [StarMul R]
    [Fintype n] [Fintype m] {A : Matrix n n R} {U : Matrix n i R} {V : Matrix n j R}
    {B X Y : Matrix m m R} (h : Uᴴ * A * V = 0) :
    (U ⊗ₖ X)ᴴ * (A ⊗ₖ B) * (V ⊗ₖ Y) = 0 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, h, zero_kronecker]

variable {R n n₀ p m : Type*} [CommRing R] [StarRing R]
  [Fintype n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  [Fintype m] [DecidableEq m] {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R}
  (D : IsotropicSplitting A A₀ p) {B : Matrix m m R}

/-- The splitting of maps out of `B` induced by a splitting `D` of their target `A` over
`A₀`. Its two frames and core embedding are `D.k ⊗ₖ Bᵀ`, `D.l ⊗ₖ 1` and `D.ι ⊗ₖ 1`. -/
def kroneckerTarget (hB : B.IsHermitian) (uB : IsUnit B) :
    IsotropicSplitting (A ⊗ₖ B⁻¹ᵀ) (A₀ ⊗ₖ B⁻¹ᵀ) (p × m) where
  k := D.k ⊗ₖ Bᵀ
  l := D.l ⊗ₖ 1
  ι := D.ι ⊗ₖ 1
  isHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, D.isHermitian.eq, hB.inv.transpose.eq]
  isUnit_core := Matrix.IsUnit.kronecker D.isUnit_core
    ((isUnit_transpose _).mpr (isUnit_nonsing_inv_iff.mpr uB))
  gram_kk := kronecker_gram_eq_zero D.gram_kk
  gram_ll := kronecker_gram_eq_zero D.gram_ll
  gram_lk := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, D.gram_lk,
      conjTranspose_one, Matrix.one_mul, ← transpose_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp uB), transpose_one, one_kronecker_one]
  gram_ιι := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, D.gram_ιι,
      conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  gram_ιk := kronecker_gram_eq_zero D.gram_ιk
  gram_ιl := kronecker_gram_eq_zero D.gram_ιl
  card_eq := by
    simp only [Fintype.card_prod, D.card_eq]
    ring

variable (hB : B.IsHermitian) (uB : IsUnit B)

/-- The first frame includes right multiplication by the source Gram matrix. -/
@[simp] theorem kroneckerTarget_k : (D.kroneckerTarget hB uB).k = D.k ⊗ₖ Bᵀ := (rfl)

/-- The opposite frame acts column by column. -/
@[simp] theorem kroneckerTarget_l : (D.kroneckerTarget hB uB).l = D.l ⊗ₖ 1 := (rfl)

/-- The core embedding acts column by column. -/
@[simp] theorem kroneckerTarget_ι : (D.kroneckerTarget hB uB).ι = D.ι ⊗ₖ 1 := (rfl)

/-- The first coordinate compensates for the factor of `B` in the first frame. -/
@[simp] theorem kroneckerTarget_kCoord :
    (D.kroneckerTarget hB uB).kCoord = D.kCoord ⊗ₖ B⁻¹ᵀ := by
  rw [kCoord_def, kroneckerTarget_l, conjTranspose_kronecker, ← mul_kronecker_mul,
    conjTranspose_one, Matrix.one_mul, kCoord_def]

/-- The coordinate along the opposite frame acts column by column. -/
@[simp] theorem kroneckerTarget_lCoord :
    (D.kroneckerTarget hB uB).lCoord = D.lCoord ⊗ₖ 1 := by
  rw [lCoord_def, kroneckerTarget_k, conjTranspose_kronecker, ← mul_kronecker_mul,
    hB.transpose.eq, ← transpose_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp uB),
    transpose_one, lCoord_def]

/-- The core projection acts column by column. -/
@[simp] theorem kroneckerTarget_ιCoord :
    (D.kroneckerTarget hB uB).ιCoord = D.ιCoord ⊗ₖ 1 := by
  rw [ιCoord_def, kroneckerTarget_ι, inv_kronecker, conjTranspose_kronecker,
    ← mul_kronecker_mul, ← mul_kronecker_mul, conjTranspose_one, Matrix.mul_one,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp
      ((isUnit_transpose _).mpr (isUnit_nonsing_inv_iff.mpr uB))), ιCoord_def]

/-- The first frame lifts `Z` to the matrix `D.k * Z * B`. -/
theorem kroneckerTarget_k_mulVec (Z : Matrix p m R) :
    (D.kroneckerTarget hB uB).k *ᵥ Function.uncurry Z = Function.uncurry (D.k * Z * B) := by
  rw [kroneckerTarget_k]
  simpa only [← transpose_mul, Matrix.mul_assoc] using! kronecker_mulVec_vec Bᵀ Zᵀ D.k

/-- The opposite frame lifts a matrix slice index `Z` to `D.l * Z`. -/
theorem kroneckerTarget_l_mulVec (Z : Matrix p m R) :
    (D.kroneckerTarget hB uB).l *ᵥ Function.uncurry Z = Function.uncurry (D.l * Z) := by
  rw [kroneckerTarget_l]
  simpa only [Matrix.one_mul, ← transpose_mul] using!
    kronecker_mulVec_vec (1 : Matrix m m R) Zᵀ D.l

/-- The induced core embedding composes a map into the original core with `D.ι`. -/
theorem kroneckerTarget_ι_mulVec (Y : Matrix n₀ m R) :
    (D.kroneckerTarget hB uB).ι *ᵥ Function.uncurry Y = Function.uncurry (D.ι * Y) := by
  rw [kroneckerTarget_ι]
  simpa only [Matrix.one_mul, ← transpose_mul] using!
    kronecker_mulVec_vec (1 : Matrix m m R) Yᵀ D.ι

/-- In row-column order the first coordinate of `X` is `D.kCoord * X * B⁻¹`. -/
theorem kroneckerTarget_kCoord_mulVec (X : Matrix n m R) :
    (D.kroneckerTarget hB uB).kCoord *ᵥ Function.uncurry X =
      Function.uncurry (D.kCoord * X * B⁻¹) := by
  rw [kroneckerTarget_kCoord]
  simpa only [← transpose_mul, Matrix.mul_assoc] using! kronecker_mulVec_vec B⁻¹ᵀ Xᵀ D.kCoord

/-- The slice index of `X` is the matrix of opposite coordinates of its columns. -/
theorem kroneckerTarget_lCoord_mulVec (X : Matrix n m R) :
    (D.kroneckerTarget hB uB).lCoord *ᵥ Function.uncurry X =
      Function.uncurry (D.lCoord * X) := by
  rw [kroneckerTarget_lCoord]
  simpa only [Matrix.one_mul, ← transpose_mul] using!
    kronecker_mulVec_vec (1 : Matrix m m R) Xᵀ D.lCoord

/-- The core coordinate of `X` is obtained by projecting each column onto the core. -/
theorem kroneckerTarget_ιCoord_mulVec (X : Matrix n m R) :
    (D.kroneckerTarget hB uB).ιCoord *ᵥ Function.uncurry X =
      Function.uncurry (D.ιCoord * X) := by
  rw [kroneckerTarget_ιCoord]
  simpa only [Matrix.one_mul, ← transpose_mul] using!
    kronecker_mulVec_vec (1 : Matrix m m R) Xᵀ D.ιCoord

/-- A map has the three prescribed matrix coordinates `K`, `Y`, `Z` exactly when it is the
sum of their lifts. In particular, at fixed `K` and `Y`, varying the slice index `Z` translates
the map by the opposite frame of the target. -/
theorem kroneckerTarget_coords_eq_iff (X : Matrix n m R) (K : Matrix p m R)
    (Y : Matrix n₀ m R) (Z : Matrix p m R) :
    let H := D.kroneckerTarget hB uB
    H.kCoord *ᵥ Function.uncurry X = Function.uncurry K ∧
      H.ιCoord *ᵥ Function.uncurry X = Function.uncurry Y ∧
      H.lCoord *ᵥ Function.uncurry X = Function.uncurry Z ↔
      X = D.k * (K * B) + D.ι * Y + D.l * Z := by
  simp only [kroneckerTarget_kCoord_mulVec, kroneckerTarget_ιCoord_mulVec,
    kroneckerTarget_lCoord_mulVec]
  have hu := (isUnit_iff_isUnit_det _).mp uB
  constructor
  · rintro ⟨hk, hι, hl⟩
    have hk' : D.kCoord * X * B⁻¹ = K := Function.uncurry_injective hk
    have hι' : D.ιCoord * X = Y := Function.uncurry_injective hι
    have hl' : D.lCoord * X = Z := Function.uncurry_injective hl
    rw [← hk', ← hι', ← hl', nonsing_inv_mul_cancel_right _ _ hu]
    exact (D.k_mul_kCoord_mul_add_ι_mul_ιCoord_mul_add_l_mul_lCoord_mul X).symm
  · rintro rfl
    simp [Matrix.mul_add, mul_nonsing_inv_cancel_right _ _ hu]

/-- If `G` carries the frame `k` to `k * M` and `h` preserves the source form, then the action
`X ↦ G * X * h⁻¹` preserves the induced first frame with matrix `M ⊗ₖ (star h)ᵀ`. -/
theorem kronecker_mul_kroneckerTarget_k {G : Matrix n n R} {M : Matrix p p R}
    (hG : G * D.k = D.k * M) (h : unitaryGroupOf B) :
    (G ⊗ₖ (↑(h : GL m R)⁻¹ : Matrix m m R)ᵀ) * (D.kroneckerTarget hB uB).k =
      (D.kroneckerTarget hB uB).k * (M ⊗ₖ (star ((h : GL m R) : Matrix m m R))ᵀ) := by
  rw [kroneckerTarget_k, ← mul_kronecker_mul, ← mul_kronecker_mul, hG, ← transpose_mul,
    mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf h.property, transpose_mul]

/-- The core block of the product action replaces the left factor by its core block
and leaves the right factor unchanged. -/
theorem kroneckerTarget_ιCoord_mul_kronecker_mul_ι (G : Matrix n n R) (H : Matrix m m R) :
    (D.kroneckerTarget hB uB).ιCoord * (G ⊗ₖ H) * (D.kroneckerTarget hB uB).ι =
      (D.ιCoord * G * D.ι) ⊗ₖ H := by
  rw [kroneckerTarget_ιCoord, kroneckerTarget_ι, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

end TauCeti.IsotropicSplitting
