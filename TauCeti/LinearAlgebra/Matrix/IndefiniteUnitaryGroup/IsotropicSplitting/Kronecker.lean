/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting

/-!
# Isotropic splittings of spaces of maps

Let `D = (k, l, ι)` be an isotropic splitting of a hermitian Gram matrix `A` on `n` over a core
`A₀` on `n₀` along `p` (`TauCeti.IsotropicSplitting`), and let `B` be an invertible hermitian Gram
matrix on `n′`. The maps from `A` to `B` are the `n′ × n` matrices, with the Gram matrix
`B ⊗ (A⁻¹)ᵀ`, the entry `(i, j)` of a matrix sitting at the index `(i, j)`. The splitting `D`
induces a splitting of them.

* `TauCeti.IsotropicSplitting.kroneckerSource`: the splitting of `B ⊗ (A⁻¹)ᵀ` over `B ⊗ (A₀⁻¹)ᵀ`
  along `n′ × p`, with frames `B⁻¹ ⊗ lCoordᵀ`, `1 ⊗ kCoordᵀ` and core embedding `1 ⊗ ιCoordᵀ`. As
  maps, the frame `k` consists of the maps `Z ↦ B⁻¹ Z lCoord`, which kill the orthogonal
  complement of the span of `k`, the frame `l` of the maps `Z ↦ Z kCoord`, and the core embedding
  precomposes a map out of `A₀` with `ιCoord`.

## Main results

* `TauCeti.IsotropicSplitting.kroneckerSource_kCoord`, `kroneckerSource_lCoord`,
  `kroneckerSource_ιCoord`: the coordinates of `kroneckerSource` are `B ⊗ lᵀ`, `1 ⊗ kᵀ` and
  `1 ⊗ ιᵀ`.
* `TauCeti.IsotropicSplitting.conjTranspose_kronecker_mul_kronecker_mul_kronecker`: the Gram matrix
  `B ⊗ (A⁻¹)ᵀ` on Kronecker products `X ⊗ (U A)ᵀ` and `Y ⊗ (W A)ᵀ` is `(Xᴴ B Y) ⊗ (W A Uᴴ)ᵀ`,
  the computation behind the frames of `kroneckerSource`.

## References

Ported from `New.Space.Splitting.homSource` in
`src/Lib/Weil/DualPair/MixedModel.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean), where it is stated for hermitian spaces with
adelic frames over a CM field. Here they are stated for Gram matrices over a commutative ring with
involution.
-/

public section

noncomputable section

open Matrix
open scoped Kronecker

namespace TauCeti

namespace IsotropicSplitting

variable {R : Type*} [CommRing R] [StarRing R]
  {n n₀ n' p : Type*} [Fintype n] [Fintype n₀] [Fintype p] [DecidableEq n] [DecidableEq n₀]
  [DecidableEq p] {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R} {B : Matrix n' n' R}

omit [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] in
/-- The Gram matrix `B ⊗ (A⁻¹)ᵀ` of the maps from an invertible hermitian `A` to `B`, on the
Kronecker products `X ⊗ (U A)ᵀ` and `Y ⊗ (W A)ᵀ`, is `(Xᴴ B Y) ⊗ (W A Uᴴ)ᵀ`. -/
theorem conjTranspose_kronecker_mul_kronecker_mul_kronecker [Fintype n'] (hA : A.IsHermitian)
    (hA' : IsUnit A) {a b m₁ m₂ : Type*} (X : Matrix n' a R) (Y : Matrix n' b R)
    (U : Matrix m₁ n R) (W : Matrix m₂ n R) :
    (X ⊗ₖ (U * A)ᵀ)ᴴ * (B ⊗ₖ A⁻¹ᵀ) * (Y ⊗ₖ (W * A)ᵀ) = (Xᴴ * B * Y) ⊗ₖ (W * A * Uᴴ)ᵀ := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
    conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul, ← transpose_mul,
    conjTranspose_mul, hA.eq, Matrix.mul_assoc W, ← Matrix.mul_assoc A,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA'), Matrix.one_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] in
/-- The Gram matrix `B ⊗ (A⁻¹)ᵀ` of the maps from an invertible hermitian `A` to `B`, applied on
the left to the Kronecker product `X ⊗ (U A)ᵀ`, is `(Xᴴ B) ⊗ (Uᴴ)ᵀ`. -/
theorem conjTranspose_kronecker_mul_kronecker [Fintype n'] (hA : A.IsHermitian)
    (hA' : IsUnit A) {a m₁ : Type*} (X : Matrix n' a R) (U : Matrix m₁ n R) :
    (X ⊗ₖ (U * A)ᵀ)ᴴ * (B ⊗ₖ A⁻¹ᵀ) = (Xᴴ * B) ⊗ₖ Uᴴᵀ := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul,
    conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul, conjTranspose_mul, hA.eq,
    ← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA'), Matrix.one_mul]

omit [CommRing R] [StarRing R] [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
  [Fintype p] [DecidableEq p] in
/-- The Gram matrix `B ⊗ (C⁻¹)ᵀ` is hermitian for hermitian `B` and `C`. -/
theorem isHermitian_kronecker_transpose_inv [CommRing R] [StarRing R] {m : Type*} [Fintype m]
    [DecidableEq m] {C : Matrix m m R} (hB : B.IsHermitian) (hC : C.IsHermitian) :
    (B ⊗ₖ C⁻¹ᵀ).IsHermitian := by
  rw [IsHermitian, conjTranspose_kronecker, hB.eq,
    conjTranspose_transpose_eq_transpose_conjTranspose, conjTranspose_nonsing_inv, hC.eq]

omit [StarRing R] [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] in
/-- The Gram matrix `B ⊗ (C⁻¹)ᵀ` is invertible for invertible `B` and `C`. -/
theorem isUnit_kronecker_transpose_inv [Fintype n'] [DecidableEq n'] {m : Type*} [Fintype m]
    [DecidableEq m] {C : Matrix m m R} (hB : IsUnit B) (hC : IsUnit C) :
    IsUnit (B ⊗ₖ C⁻¹ᵀ) := by
  rw [isUnit_iff_isUnit_det, det_kronecker, det_transpose]
  exact ((isUnit_iff_isUnit_det B).mp hB).pow _ |>.mul
    (((isUnit_iff_isUnit_det C⁻¹).mp (isUnit_nonsing_inv_iff.mpr hC)).pow _)

variable [Fintype n'] [DecidableEq n'] (D : IsotropicSplitting A A₀ p)

/-- The **splitting of the maps out of `A`** induced by a splitting `D` of `A` over `A₀` along `p`,
for an invertible hermitian `B` on `n′`: the splitting of the Gram matrix `B ⊗ (A⁻¹)ᵀ` of the
maps from `A` to `B` over the Gram matrix `B ⊗ (A₀⁻¹)ᵀ` of the maps from `A₀` to `B`, along
`n′ × p`, with frames `B⁻¹ ⊗ lCoordᵀ` and `1 ⊗ kCoordᵀ` and core embedding `1 ⊗ ιCoordᵀ`. -/
def kroneckerSource (hB : B.IsHermitian) (hB' : IsUnit B) :
    IsotropicSplitting (B ⊗ₖ A⁻¹ᵀ) (B ⊗ₖ A₀⁻¹ᵀ) (n' × p) where
  k := B⁻¹ ⊗ₖ D.lCoordᵀ
  l := 1 ⊗ₖ D.kCoordᵀ
  ι := 1 ⊗ₖ D.ιCoordᵀ
  isHermitian := isHermitian_kronecker_transpose_inv hB D.isHermitian
  isUnit_core := isUnit_kronecker_transpose_inv hB' D.isUnit_core
  gram_kk := by
    rw [lCoord_def, conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit,
      conjTranspose_conjTranspose, D.gram_kk, transpose_zero, kronecker_zero]
  gram_ll := by
    rw [kCoord_def, conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit,
      conjTranspose_conjTranspose, D.gram_ll, transpose_zero, kronecker_zero]
  gram_lk := by
    rw [kCoord_def, lCoord_def,
      conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit,
      conjTranspose_conjTranspose, D.gram_kl, conjTranspose_one, Matrix.one_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det B).mp hB'), transpose_one, one_kronecker_one]
  gram_ιι := by
    rw [ιCoord_def, conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit,
      ← ιCoord_def, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, conjTranspose_mul,
      conjTranspose_conjTranspose, ← Matrix.mul_assoc, ιCoord_mul_ι, Matrix.one_mul,
      conjTranspose_nonsing_inv, D.isHermitian_core.eq]
  gram_ιk := by
    rw [ιCoord_def, lCoord_def,
      conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit,
      conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc, D.gram_kι,
      Matrix.zero_mul, transpose_zero, kronecker_zero]
  gram_ιl := by
    rw [ιCoord_def, kCoord_def,
      conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit,
      conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc, D.gram_lι,
      Matrix.zero_mul, transpose_zero, kronecker_zero]
  card_eq := by
    simp only [Fintype.card_prod, D.card_eq]
    ring

section Source

variable (hB : B.IsHermitian) (hB' : IsUnit B)

/-- The frame `k` of the splitting of the maps out of `A` is `B⁻¹ ⊗ lCoordᵀ`. -/
@[simp] theorem kroneckerSource_k : (D.kroneckerSource hB hB').k = B⁻¹ ⊗ₖ D.lCoordᵀ := (rfl)

/-- The frame `l` of the splitting of the maps out of `A` is `1 ⊗ kCoordᵀ`. -/
@[simp] theorem kroneckerSource_l : (D.kroneckerSource hB hB').l = 1 ⊗ₖ D.kCoordᵀ := (rfl)

/-- The core embedding of the splitting of the maps out of `A` is `1 ⊗ ιCoordᵀ`. -/
@[simp] theorem kroneckerSource_ι : (D.kroneckerSource hB hB').ι = 1 ⊗ₖ D.ιCoordᵀ := (rfl)

/-- The coordinate `kCoord` of the splitting of the maps out of `A` is `B ⊗ lᵀ`. -/
@[simp] theorem kroneckerSource_kCoord : (D.kroneckerSource hB hB').kCoord = B ⊗ₖ D.lᵀ := by
  rw [kCoord_def, kroneckerSource_l, kCoord_def,
    conjTranspose_kronecker_mul_kronecker D.isHermitian D.isUnit, conjTranspose_one,
    Matrix.one_mul, conjTranspose_conjTranspose]

/-- The coordinate `lCoord` of the splitting of the maps out of `A` is `1 ⊗ kᵀ`. -/
@[simp] theorem kroneckerSource_lCoord : (D.kroneckerSource hB hB').lCoord = 1 ⊗ₖ D.kᵀ := by
  rw [lCoord_def, kroneckerSource_k, lCoord_def,
    conjTranspose_kronecker_mul_kronecker D.isHermitian D.isUnit, conjTranspose_nonsing_inv,
    hB.eq, nonsing_inv_mul _ ((isUnit_iff_isUnit_det B).mp hB'), conjTranspose_conjTranspose]

/-- The coordinate `ιCoord` of the splitting of the maps out of `A` is `1 ⊗ ιᵀ`. -/
@[simp] theorem kroneckerSource_ιCoord : (D.kroneckerSource hB hB').ιCoord = 1 ⊗ₖ D.ιᵀ := by
  have h₀ : IsUnit (A₀⁻¹ᵀ).det := by
    rw [det_transpose]
    exact isUnit_nonsing_inv_det _ ((isUnit_iff_isUnit_det A₀).mp D.isUnit_core)
  -- `ιᴴ (B ⊗ (A⁻¹)ᵀ) = B ⊗ (A₀⁻¹)ᵀ ιᵀ`, as `ιCoordᴴ = A ι A₀⁻¹`.
  rw [ιCoord_def, kroneckerSource_ι, ιCoord_def, Matrix.mul_assoc _ (1 ⊗ₖ _)ᴴ,
    conjTranspose_kronecker_mul_kronecker D.isHermitian D.isUnit, conjTranspose_one,
    Matrix.one_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv,
    D.isHermitian_core.eq, transpose_mul, inv_kronecker, ← mul_kronecker_mul,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det B).mp hB'), ← Matrix.mul_assoc,
    nonsing_inv_mul _ h₀, Matrix.one_mul]

end Source

end IsotropicSplitting

end TauCeti
