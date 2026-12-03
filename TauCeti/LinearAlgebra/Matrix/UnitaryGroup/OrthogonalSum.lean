/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Data.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form

/-!
# Unitary groups of an orthogonal sum of forms

The orthogonal sum of sesquilinear forms with Gram matrices `A` (on `m`) and `D` (on `n`) is the
form on `m ⊕ n` with the block-diagonal Gram matrix `fromBlocks A 0 0 D`; for diagonal forms it is
the diagonal form of the concatenated entries (`Matrix.diagonal_comp_sumElim`). Congruence by a
block-diagonal matrix acts blockwise:
`diag(x, y)ᴴ * diag(A, D) * diag(x, y) = diag(xᴴ * A * x, yᴴ * D * y)`
(`Matrix.conjTranspose_fromBlocks_mul_fromBlocks_mul_fromBlocks`). Hence a block-diagonal invertible
matrix `diag(g, h)` preserves the sum of the forms exactly when `g` preserves the form of `A` and
`h` that of `D` (`Matrix.fromBlocksGL_mem_unitaryGroupOf_iff`).

For `A = 1` and `D = 1` this underlies the block-diagonal sum of unitary matrices
`Matrix.UnitaryGroup.sum`, and for `A = 1`, `D = -1` the embedding of `U(p) × U(q)` in `U(p, q)`
(`TauCeti.Matrix.indefiniteUnitaryGroup.fromBlocksHom`). Over a CM field it gives the
block-diagonal elements of the adelic unitary group of an orthogonal sum of hermitian spaces.

The block-diagonal embedding `Matrix.unitaryGroupOf.fromBlocksHom` sends `(g, h)` to `diag(g, h)`,
with left and right factor embeddings `fromBlocksLeftHom` (`g ↦ diag(g, 1)`) and
`fromBlocksRightHom` (`h ↦ diag(1, h)`). The image of `fromBlocksHom` consists of the elements
whose off-diagonal blocks vanish. When `D` (respectively `A`) is left-regular, an element of
`U(diag(A, D))` lies in the image of `fromBlocksLeftHom` (respectively `fromBlocksRightHom`)
exactly when its second (respectively first) block of columns is that of the identity matrix: the
remaining off-diagonal block is killed by `D` (respectively `A`) in the form-preservation equation.

## Main definitions

* `Matrix.unitaryGroupOf.fromBlocksHom A D`: the block-diagonal embedding
  `U(A) × U(D) →* U(diag(A, D))`.
* `Matrix.unitaryGroupOf.fromBlocksLeftHom A D`: the left factor embedding `g ↦ diag(g, 1)`.
* `Matrix.unitaryGroupOf.fromBlocksRightHom A D`: the right factor embedding `h ↦ diag(1, h)`.

## Main results

* `Matrix.fromBlocksGL_mem_unitaryGroupOf_iff`: `diag(g, h)` preserves `diag(A, D)` exactly when
  `g` preserves `A` and `h` preserves `D`.
* `Matrix.unitaryGroupOf.mem_range_fromBlocksHom_iff`: the image of `fromBlocksHom` consists of
  the elements whose off-diagonal blocks vanish.
* `Matrix.unitaryGroupOf.mem_range_fromBlocksLeftHom_iff`: for left-regular `D`, the image of
  `fromBlocksLeftHom` consists of the elements whose second block of columns is that of `1`.
* `Matrix.unitaryGroupOf.mem_range_fromBlocksRightHom_iff`: for left-regular `A`, the image of
  `fromBlocksRightHom` consists of the elements whose first block of columns is that of `1`.

## Attribution

The column characterizations `mem_range_fromBlocksLeftHom_iff` and
`mem_range_fromBlocksRightHom_iff` are adapted from `New.U.mem_range_sum_left` and
`New.U.mem_range_sum_right` in `src/Lib/Adelic/Unitary/RationalPoints.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized here from invertible forms over
commutative star rings to left-regular forms over arbitrary star rings.
-/

public section

namespace Matrix

open TauCeti

variable {m n R : Type*}

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Ring R] [StarRing R]
  {A : Matrix m m R} {D : Matrix n n R}

/-- **A block-diagonal matrix preserves an orthogonal sum of forms** exactly when its blocks
preserve the summands: `diag(g, h) ∈ U(diag(A, D))` if and only if `g ∈ U(A)` and `h ∈ U(D)`. -/
theorem fromBlocksGL_mem_unitaryGroupOf_iff {g : GL m R} {h : GL n R} :
    fromBlocksGL (g, h) ∈ unitaryGroupOf (fromBlocks A 0 0 D) ↔
      g ∈ unitaryGroupOf A ∧ h ∈ unitaryGroupOf D := by
  simp only [mem_unitaryGroupOf_iff, coe_fromBlocksGL, star_eq_conjTranspose,
    conjTranspose_fromBlocks_mul_fromBlocks_mul_fromBlocks, fromBlocks_inj, true_and]

namespace unitaryGroupOf

variable (A D)

/-- The **block-diagonal embedding** `(g, h) ↦ diag(g, h)` of `U(A) × U(D)` into the unitary group
of the orthogonal sum `fromBlocks A 0 0 D`. -/
def fromBlocksHom :
    unitaryGroupOf A × unitaryGroupOf D →* unitaryGroupOf (fromBlocks A 0 0 D) :=
  MonoidHom.codRestrict
    (fromBlocksGL.comp ((unitaryGroupOf A).subtype.prodMap (unitaryGroupOf D).subtype)) _
    fun g ↦ fromBlocksGL_mem_unitaryGroupOf_iff.2 ⟨g.1.property, g.2.property⟩

/-- The **left factor embedding** `g ↦ diag(g, 1)` of `U(A)` into `U(fromBlocks A 0 0 D)`. -/
def fromBlocksLeftHom : unitaryGroupOf A →* unitaryGroupOf (fromBlocks A 0 0 D) :=
  (fromBlocksHom A D).comp (MonoidHom.inl _ _)

/-- The **right factor embedding** `h ↦ diag(1, h)` of `U(D)` into `U(fromBlocks A 0 0 D)`. -/
def fromBlocksRightHom : unitaryGroupOf D →* unitaryGroupOf (fromBlocks A 0 0 D) :=
  (fromBlocksHom A D).comp (MonoidHom.inr _ _)

variable {A D}

@[simp]
theorem fromBlocksLeftHom_apply (g : unitaryGroupOf A) :
    fromBlocksLeftHom A D g = fromBlocksHom A D (g, 1) :=
  (rfl)

@[simp]
theorem fromBlocksRightHom_apply (h : unitaryGroupOf D) :
    fromBlocksRightHom A D h = fromBlocksHom A D (1, h) :=
  (rfl)

@[simp]
theorem coe_fromBlocksHom (g : unitaryGroupOf A × unitaryGroupOf D) :
    (fromBlocksHom A D g : GL (m ⊕ n) R) = fromBlocksGL (g.1, g.2) :=
  (rfl)

@[simp]
theorem coe_fromBlocksLeftHom (g : unitaryGroupOf A) :
    (fromBlocksLeftHom A D g : GL (m ⊕ n) R) = fromBlocksGL (g, 1) :=
  (rfl)

@[simp]
theorem coe_fromBlocksRightHom (h : unitaryGroupOf D) :
    (fromBlocksRightHom A D h : GL (m ⊕ n) R) = fromBlocksGL (1, h) :=
  (rfl)

/-- The block-diagonal embedding `U(A) × U(D) →* U(diag(A, D))` is injective. -/
theorem fromBlocksHom_injective : Function.Injective (fromBlocksHom A D) := by
  intro x y hxy
  have h := fromBlocksGL_injective (congrArg Subtype.val hxy)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

/-- The left factor embedding `U(A) →* U(diag(A, D))` is injective. -/
theorem fromBlocksLeftHom_injective : Function.Injective (fromBlocksLeftHom A D) :=
  fromBlocksHom_injective.comp fun _ _ h ↦ congrArg Prod.fst h

/-- The right factor embedding `U(D) →* U(diag(A, D))` is injective. -/
theorem fromBlocksRightHom_injective : Function.Injective (fromBlocksRightHom A D) :=
  fromBlocksHom_injective.comp fun _ _ h ↦ congrArg Prod.snd h

/-- An element of `U(fromBlocks A 0 0 D)` lies in the image of `fromBlocksHom A D` if and only if
both of its off-diagonal blocks vanish. -/
theorem mem_range_fromBlocksHom_iff {g : unitaryGroupOf (fromBlocks A 0 0 D)} :
    g ∈ (fromBlocksHom A D).range ↔
      ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₂ = 0 ∧
        ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₁ = 0 := by
  refine ⟨?_, fun ⟨h₁₂, h₂₁⟩ ↦ ?_⟩
  · rintro ⟨⟨a, d⟩, rfl⟩
    simp
  set M : Matrix (m ⊕ n) (m ⊕ n) R := ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R)
  set N : Matrix (m ⊕ n) (m ⊕ n) R := ↑(g : GL (m ⊕ n) R)⁻¹
  have hM : M = fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ := by
    rw [← h₁₂, ← h₂₁, fromBlocks_toBlocks]
  have hMN : M * N = 1 := (g : GL (m ⊕ n) R).mul_inv
  have hNM : N * M = 1 := (g : GL (m ⊕ n) R).inv_mul
  rw [hM, ← fromBlocks_toBlocks N, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at hMN hNM
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at hMN hNM
  let u : GL m R := ⟨M.toBlocks₁₁, N.toBlocks₁₁, hMN.1, hNM.1⟩
  let v : GL n R := ⟨M.toBlocks₂₂, N.toBlocks₂₂, hMN.2.2.2, hNM.2.2.2⟩
  have huv : fromBlocksGL (u, v) = (g : GL (m ⊕ n) R) :=
    Units.ext (by rw [coe_fromBlocksGL]; exact hM.symm)
  have hmem := fromBlocksGL_mem_unitaryGroupOf_iff.1 (huv.symm ▸ g.property)
  exact ⟨(⟨u, hmem.1⟩, ⟨v, hmem.2⟩), Subtype.ext huv⟩

/-- If `D` is left-regular, an element of `U(fromBlocks A 0 0 D)` lies in the image of
`fromBlocksLeftHom A D` (`g ↦ diag(g, 1)`) if and only if its second block of columns is that of
the identity matrix. -/
theorem mem_range_fromBlocksLeftHom_iff (hD : IsLeftRegular D)
    {g : unitaryGroupOf (fromBlocks A 0 0 D)} :
    g ∈ (fromBlocksLeftHom A D).range ↔
      ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ = fromRows 0 1 := by
  refine ⟨?_, fun hcols ↦ ?_⟩
  · rintro ⟨a, rfl⟩
    simp [← fromCols_fromRows_eq_fromBlocks]
  set M : Matrix (m ⊕ n) (m ⊕ n) R := ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R)
  have hblocks : M.toBlocks₁₂ = 0 ∧ M.toBlocks₂₂ = 1 := by
    rw [← fromBlocks_toBlocks M, ← fromCols_fromRows_eq_fromBlocks, toCols₂_fromCols] at hcols
    exact fromRows_inj hcols
  have hprop : Mᴴ * fromBlocks A 0 0 D * M = fromBlocks A 0 0 D := by
    simpa [M, star_eq_conjTranspose] using mem_unitaryGroupOf_iff.1 g.property
  rw [← fromBlocks_toBlocks M, hblocks.1, hblocks.2, fromBlocks_conjTranspose, conjTranspose_zero,
    conjTranspose_one, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at hprop
  have hDC : D * M.toBlocks₂₁ = 0 := by
    simpa only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero,
      zero_add] using hprop.2.2.1
  have h₂₁ : M.toBlocks₂₁ = 0 := by
    ext i j
    have hcol : D * of (fun r (_ : n) ↦ M.toBlocks₂₁ r j) = D * 0 := by
      rw [Matrix.mul_zero]
      ext r _
      simpa [Matrix.mul_apply] using congrFun (congrFun hDC r) j
    simpa using congrFun (congrFun (hD hcol) i) i
  obtain ⟨⟨a, d⟩, had⟩ := mem_range_fromBlocksHom_iff.2 ⟨hblocks.1, h₂₁⟩
  have hd : d = 1 := by
    refine unitaryGroupOf.ext ?_
    have := congrArg (fun x : unitaryGroupOf (fromBlocks A 0 0 D) ↦
      ((x : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂) had
    simpa [M, hblocks.2] using this
  exact ⟨a, by rw [fromBlocksLeftHom_apply, ← hd]; exact had⟩

/-- If `A` is left-regular, an element of `U(fromBlocks A 0 0 D)` lies in the image of
`fromBlocksRightHom A D` (`h ↦ diag(1, h)`) if and only if its first block of columns is that of
the identity matrix. -/
theorem mem_range_fromBlocksRightHom_iff (hA : IsLeftRegular A)
    {g : unitaryGroupOf (fromBlocks A 0 0 D)} :
    g ∈ (fromBlocksRightHom A D).range ↔
      ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ = fromRows 1 0 := by
  refine ⟨?_, fun hcols ↦ ?_⟩
  · rintro ⟨d, rfl⟩
    simp [← fromCols_fromRows_eq_fromBlocks]
  set M : Matrix (m ⊕ n) (m ⊕ n) R := ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R)
  have hblocks : M.toBlocks₁₁ = 1 ∧ M.toBlocks₂₁ = 0 := by
    rw [← fromBlocks_toBlocks M, ← fromCols_fromRows_eq_fromBlocks, toCols₁_fromCols] at hcols
    exact fromRows_inj hcols
  have hprop : Mᴴ * fromBlocks A 0 0 D * M = fromBlocks A 0 0 D := by
    simpa [M, star_eq_conjTranspose] using mem_unitaryGroupOf_iff.1 g.property
  rw [← fromBlocks_toBlocks M, hblocks.1, hblocks.2, fromBlocks_conjTranspose, conjTranspose_zero,
    conjTranspose_one, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at hprop
  have hAB : A * M.toBlocks₁₂ = 0 := by
    simpa only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero,
      zero_add] using hprop.2.1
  have h₁₂ : M.toBlocks₁₂ = 0 := by
    ext i j
    have hcol : A * of (fun r (_ : m) ↦ M.toBlocks₁₂ r j) = A * 0 := by
      rw [Matrix.mul_zero]
      ext r _
      simpa [Matrix.mul_apply] using congrFun (congrFun hAB r) j
    simpa using congrFun (congrFun (hA hcol) i) i
  obtain ⟨⟨a, d⟩, had⟩ := mem_range_fromBlocksHom_iff.2 ⟨h₁₂, hblocks.2⟩
  have ha : a = 1 := by
    refine unitaryGroupOf.ext ?_
    have := congrArg (fun x : unitaryGroupOf (fromBlocks A 0 0 D) ↦
      ((x : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁) had
    simpa [M, hblocks.1] using this
  exact ⟨d, by rw [fromBlocksRightHom_apply, ← ha]; exact had⟩

end unitaryGroupOf

end Matrix
