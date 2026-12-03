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
import Mathlib.LinearAlgebra.Matrix.Nonsingular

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
with left and right factor embeddings `fromBlocksInl` (`g ↦ diag(g, 1)`) and
`fromBlocksInr` (`h ↦ diag(1, h)`). The image of `fromBlocksHom` consists of the elements
whose off-diagonal blocks vanish. When `D` (respectively `A`) is left-regular, an element of
`U(diag(A, D))` lies in the image of `fromBlocksInl` (respectively `fromBlocksInr`)
exactly when its second (respectively first) block of columns is that of the identity matrix: the
remaining off-diagonal block is killed by `D` (respectively `A`) in the form-preservation equation.

## Main definitions

* `Matrix.unitaryGroupOf.fromBlocksHom A D`: the block-diagonal embedding
  `U(A) × U(D) →* U(diag(A, D))`.
* `Matrix.unitaryGroupOf.fromBlocksInl A D`: the left factor embedding `g ↦ diag(g, 1)`.
* `Matrix.unitaryGroupOf.fromBlocksInr A D`: the right factor embedding `h ↦ diag(1, h)`.

## Main results

* `Matrix.fromBlocksGL_mem_unitaryGroupOf_iff`: `diag(g, h)` preserves `diag(A, D)` exactly when
  `g` preserves `A` and `h` preserves `D`.
* `Matrix.unitaryGroupOf.mem_range_fromBlocksHom_iff`: the image of `fromBlocksHom` consists of
  the elements whose off-diagonal blocks vanish.
* `Matrix.unitaryGroupOf.mem_range_fromBlocksInl_iff`: for left-regular `D`, the image of
  `fromBlocksInl` consists of the elements whose second block of columns is that of `1`.
* `Matrix.unitaryGroupOf.mem_range_fromBlocksInr_iff`: for left-regular `A`, the image of
  `fromBlocksInr` consists of the elements whose first block of columns is that of `1`.

## Attribution

The column characterizations `mem_range_fromBlocksInl_iff` and `mem_range_fromBlocksInr_iff` are
adapted from `New.U.mem_range_sum_left` and `New.U.mem_range_sum_right` in
`src/Lib/Adelic/Unitary/RationalPoints.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized here from invertible forms over
commutative star rings to left-regular forms over arbitrary star rings.
-/

public section

namespace Matrix

open TauCeti

variable {m n R : Type*}

/-- Left-multiplication by a left-regular square matrix kills no nonzero rectangular matrix. -/
theorem _root_.IsLeftRegular.matrix_mul_eq_zero [Fintype n] [Semiring R]
    {p : Type*} {D : Matrix n n R} (hD : IsLeftRegular D) {X : Matrix n p R}
    (h : D * X = 0) : X = 0 := by
  classical
  have hinj := Matrix.isLeftRegular_iff_mulVec_injective.1 hD
  ext i j
  have hcol : D *ᵥ (X · j) = D *ᵥ 0 := by
    rw [mulVec_zero]
    ext r
    simpa [mulVec, dotProduct, Matrix.mul_apply] using congr_fun₂ h r j
  exact congr_fun (hinj hcol) i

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
def fromBlocksInl : unitaryGroupOf A →* unitaryGroupOf (fromBlocks A 0 0 D) :=
  (fromBlocksHom A D).comp (MonoidHom.inl _ _)

/-- The **right factor embedding** `h ↦ diag(1, h)` of `U(D)` into `U(fromBlocks A 0 0 D)`. -/
def fromBlocksInr : unitaryGroupOf D →* unitaryGroupOf (fromBlocks A 0 0 D) :=
  (fromBlocksHom A D).comp (MonoidHom.inr _ _)

variable {A D}

@[simp]
theorem fromBlocksInl_apply (g : unitaryGroupOf A) :
    fromBlocksInl A D g = fromBlocksHom A D (g, 1) :=
  (rfl)

@[simp]
theorem fromBlocksInr_apply (h : unitaryGroupOf D) :
    fromBlocksInr A D h = fromBlocksHom A D (1, h) :=
  (rfl)

@[simp]
theorem coe_fromBlocksHom (g : unitaryGroupOf A × unitaryGroupOf D) :
    (fromBlocksHom A D g : GL (m ⊕ n) R) = fromBlocksGL (g.1, g.2) :=
  (rfl)

theorem coe_fromBlocksInl (g : unitaryGroupOf A) :
    (fromBlocksInl A D g : GL (m ⊕ n) R) = fromBlocksGL (g, 1) :=
  (rfl)

theorem coe_fromBlocksInr (h : unitaryGroupOf D) :
    (fromBlocksInr A D h : GL (m ⊕ n) R) = fromBlocksGL (1, h) :=
  (rfl)

@[simp]
theorem toBlocks₁₁_fromBlocksHom (a : unitaryGroupOf A) (d : unitaryGroupOf D) :
    ((fromBlocksHom A D (a, d) : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁ =
      ((a : GL m R) : Matrix m m R) := by
  simp

@[simp]
theorem toBlocks₂₂_fromBlocksHom (a : unitaryGroupOf A) (d : unitaryGroupOf D) :
    ((fromBlocksHom A D (a, d) : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂ =
      ((d : GL n R) : Matrix n n R) := by
  simp

/-- The block-diagonal embedding `U(A) × U(D) →* U(diag(A, D))` is injective. -/
theorem fromBlocksHom_injective : Function.Injective (fromBlocksHom A D) := by
  intro x y hxy
  have h := fromBlocksGL_injective (congrArg Subtype.val hxy)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

/-- The left factor embedding `U(A) →* U(diag(A, D))` is injective. -/
theorem fromBlocksInl_injective : Function.Injective (fromBlocksInl A D) :=
  fromBlocksHom_injective.comp fun _ _ h ↦ congrArg Prod.fst h

/-- The right factor embedding `U(D) →* U(diag(A, D))` is injective. -/
theorem fromBlocksInr_injective : Function.Injective (fromBlocksInr A D) :=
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

/-- If `g ∈ U(fromBlocks A 0 0 D)` has second column block equal to that of `1`, then `D` kills
its lower-left block `toBlocks₂₁`. -/
theorem mul_toBlocks₂₁_eq_zero_of_toCols₂_eq {g : unitaryGroupOf (fromBlocks A 0 0 D)}
    (hcols : ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ = fromRows 0 1) :
    D * ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₁ = 0 := by
  set M : Matrix (m ⊕ n) (m ⊕ n) R := ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R)
  have hblocks : M.toBlocks₁₂ = 0 ∧ M.toBlocks₂₂ = 1 := by
    rw [← fromBlocks_toBlocks M, ← fromCols_fromRows_eq_fromBlocks, toCols₂_fromCols] at hcols
    exact fromRows_inj hcols
  have hprop : Mᴴ * fromBlocks A 0 0 D * M = fromBlocks A 0 0 D := by
    simpa [M, star_eq_conjTranspose] using mem_unitaryGroupOf_iff.1 g.property
  rw [← fromBlocks_toBlocks M, hblocks.1, hblocks.2, fromBlocks_conjTranspose, conjTranspose_zero,
    conjTranspose_one, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at hprop
  simpa only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero,
    zero_add] using hprop.2.2.1

/-- If `g ∈ U(fromBlocks A 0 0 D)` has first column block equal to that of `1`, then `A` kills
its upper-right block `toBlocks₁₂`. -/
theorem mul_toBlocks₁₂_eq_zero_of_toCols₁_eq {g : unitaryGroupOf (fromBlocks A 0 0 D)}
    (hcols : ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ = fromRows 1 0) :
    A * ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₂ = 0 := by
  set M : Matrix (m ⊕ n) (m ⊕ n) R := ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R)
  have hblocks : M.toBlocks₁₁ = 1 ∧ M.toBlocks₂₁ = 0 := by
    rw [← fromBlocks_toBlocks M, ← fromCols_fromRows_eq_fromBlocks, toCols₁_fromCols] at hcols
    exact fromRows_inj hcols
  have hprop : Mᴴ * fromBlocks A 0 0 D * M = fromBlocks A 0 0 D := by
    simpa [M, star_eq_conjTranspose] using mem_unitaryGroupOf_iff.1 g.property
  rw [← fromBlocks_toBlocks M, hblocks.1, hblocks.2, fromBlocks_conjTranspose, conjTranspose_zero,
    conjTranspose_one, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at hprop
  simpa only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero,
    zero_add] using hprop.2.1

/-- If `D` is left-regular, an element of `U(fromBlocks A 0 0 D)` lies in the image of
`fromBlocksInl A D` (`g ↦ diag(g, 1)`) if and only if its second block of columns is that of
the identity matrix. -/
theorem mem_range_fromBlocksInl_iff (hD : IsLeftRegular D)
    {g : unitaryGroupOf (fromBlocks A 0 0 D)} :
    g ∈ (fromBlocksInl A D).range ↔
      ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ = fromRows 0 1 := by
  refine ⟨?_, fun hcols ↦ ?_⟩
  · rintro ⟨a, rfl⟩
    simp [← fromCols_fromRows_eq_fromBlocks]
  have hblocks :
      ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₂ = 0 ∧
        ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂ = 1 := by
    have h := hcols
    rw [← fromBlocks_toBlocks ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R),
      ← fromCols_fromRows_eq_fromBlocks, toCols₂_fromCols] at h
    exact fromRows_inj h
  have h₂₁ := hD.matrix_mul_eq_zero (mul_toBlocks₂₁_eq_zero_of_toCols₂_eq hcols)
  obtain ⟨⟨a, d⟩, had⟩ := mem_range_fromBlocksHom_iff.2 ⟨hblocks.1, h₂₁⟩
  have hd : d = 1 := unitaryGroupOf.ext (by
    rw [← toBlocks₂₂_fromBlocksHom a d, had]; exact hblocks.2)
  exact ⟨a, by rw [fromBlocksInl_apply, ← hd]; exact had⟩

/-- If `A` is left-regular, an element of `U(fromBlocks A 0 0 D)` lies in the image of
`fromBlocksInr A D` (`h ↦ diag(1, h)`) if and only if its first block of columns is that of
the identity matrix. -/
theorem mem_range_fromBlocksInr_iff (hA : IsLeftRegular A)
    {g : unitaryGroupOf (fromBlocks A 0 0 D)} :
    g ∈ (fromBlocksInr A D).range ↔
      ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ = fromRows 1 0 := by
  refine ⟨?_, fun hcols ↦ ?_⟩
  · rintro ⟨d, rfl⟩
    simp [← fromCols_fromRows_eq_fromBlocks]
  have hblocks :
      ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁ = 1 ∧
        ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₁ = 0 := by
    have h := hcols
    rw [← fromBlocks_toBlocks ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R),
      ← fromCols_fromRows_eq_fromBlocks, toCols₁_fromCols] at h
    exact fromRows_inj h
  have h₁₂ := hA.matrix_mul_eq_zero (mul_toBlocks₁₂_eq_zero_of_toCols₁_eq hcols)
  obtain ⟨⟨a, d⟩, had⟩ := mem_range_fromBlocksHom_iff.2 ⟨h₁₂, hblocks.2⟩
  have ha : a = 1 := unitaryGroupOf.ext (by
    rw [← toBlocks₁₁_fromBlocksHom a d, had]; exact hblocks.1)
  exact ⟨d, by rw [fromBlocksInr_apply, ← ha]; exact had⟩

end unitaryGroupOf

end Matrix
