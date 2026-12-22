/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Frame
import TauCeti.LinearAlgebra.Matrix.Range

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
* `Matrix.mem_unitaryGroupOf_fromBlocks_iff`: an element of `GL (m ⊕ n) R` preserves `diag(A, D)`
  exactly when the four blocks of the form-preservation equation hold.
* `Matrix.unitaryGroupOf.mem_range_fromBlocksHom_iff`: the image of `fromBlocksHom` consists of
  the elements whose off-diagonal blocks vanish.
* `Matrix.unitaryGroupOf.mem_range_fromBlocksInl_iff`: for left-regular `D`, the image of
  `fromBlocksInl` consists of the elements whose second block of columns is that of `1`.
* `Matrix.unitaryGroupOf.mem_range_fromBlocksInr_iff`: for left-regular `A`, the image of
  `fromBlocksInr` consists of the elements whose first block of columns is that of `1`.
* `Matrix.unitaryGroupOf.toCols₂_eq_iff_inv_mul_mem_range_fromBlocksInl`: for left-regular `D`,
  `g` and `h` have the same second block of columns if and only if `g⁻¹ * h` lies in the image of
  `fromBlocksInl`.
* `Matrix.unitaryGroupOf.quotientFromBlocksInlEquiv`: the left cosets of the image of
  `fromBlocksInl` are equivalent to the attainable second blocks of columns. For a
  one-dimensional second summand these are last columns, so a sum over cosets can be indexed by
  last columns without counting any column twice.
* `Matrix.unitaryGroupOf.conj_fromBlocksInl_sub_one`,
  `Matrix.unitaryGroupOf.conj_fromBlocksInl_sub_one_mul`,
  `Matrix.unitaryGroupOf.conj_fromBlocksInl_sub_one_mul_toCols₁`,
  `Matrix.unitaryGroupOf.conj_fromBlocksInl_sub_one_mul_toCols₂`: algebraic identities for
  `w * fromBlocksInl A D g * w⁻¹ - 1` and its action on `w.toCols₁` and `w.toCols₂`.
* `Matrix.unitaryGroupOf.sub_one_mul_toCols₂_eq_zero_iff_exists_conj_fromBlocksInl`: for
  left-regular `D`, an element `g ∈ U(fromBlocks A 0 0 D)` fixes `w.toCols₂` if and only if
  `g = w * fromBlocksInl A D y * w⁻¹` for some `y ∈ U(A)`.
* `Matrix.unitaryGroupOf.conjTranspose_toCols₁_mul_fromBlocks_mul_toCols₁`: the first block of
  columns of an element of `U(fromBlocks A 0 0 D)` has Gram matrix `A`.
* `Matrix.unitaryGroupOf.toCols₁_eq_toCols₁_mul_iff_exists_mul_fromBlocksHom`: for left-regular `A`
  and `c ∈ U(A)`, the first block of columns of `g` is that of `h` times `c` if and only if
  `g = h * diag(c, d)` for some `d ∈ U(D)`.
* `Matrix.unitaryGroupOf.exists_coe_eq_of_toCols₁_eq_toCols₁_mul`: over a commutative ring, if the
  first block of columns of `g` is that of `h` times a square matrix `c`, then `c ∈ U(A)`.
* `Matrix.unitaryGroupOf.exists_toCols₁_eq_toCols₁_mul_iff_inv_mul_mem_range_fromBlocksHom`: over a
  commutative ring and for left-regular `A`, the first block of columns of `g` is that of `h` times
  some square matrix if and only if `h⁻¹ * g` lies in the image of `U(A) × U(D)`.

## Attribution

The column characterizations `mem_range_fromBlocksInl_iff` and `mem_range_fromBlocksInr_iff` are
adapted from `New.U.mem_range_sum_left` and `New.U.mem_range_sum_right` in
`src/Lib/Adelic/Unitary/RationalPoints.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized here from invertible forms over
commutative star rings to left-regular forms over arbitrary star rings.

The coset description `toCols₂_eq_iff_inv_mul_mem_range_fromBlocksInl` and
`quotientFromBlocksInlEquiv` follow the last-column criterion
`New.Space.IsLastColumn.inv_mul_mem_range` in
`grh/src/New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean` of the same repository
(commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
stated here for block Gram matrices without an adelic frame; they are adapted from
TauCetiProject/TauCeti#50256 by sqrt-of-2.

The conjugated block-inclusion identities `conj_fromBlocksInl_sub_one`,
`conj_fromBlocksInl_sub_one_mul`, `conj_fromBlocksInl_sub_one_mul_toCols₁`,
`conj_fromBlocksInl_sub_one_mul_toCols₂`, and
`sub_one_mul_toCols₂_eq_zero_iff_exists_conj_fromBlocksInl` are adapted from `conj_inl_sub_one`,
`conj_inl_sub_one_mul`, and `New.DiscreteSeries.IsPosition.exists_conj_inl_eq` in
`src/New/Appendix/DiscreteSeries/PositionGroup.lean` of the same repository (commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `ℂ`, diagonal sign matrices, and `n = Unit` to arbitrary star rings and
left-regular block forms `D`.

The comparison of first blocks of columns, `conjTranspose_toCols₁_mul_fromBlocks_mul_toCols₁`,
`toCols₁_eq_toCols₁_mul_iff_exists_mul_fromBlocksHom`,
`exists_coe_eq_of_toCols₁_eq_toCols₁_mul` and
`exists_toCols₁_eq_toCols₁_mul_iff_inv_mul_mem_range_fromBlocksHom`, is adapted from
`New.Exchange.gram_signMatrix_fromRows_one_zero` and `New.Exchange.exists_unitary_pair_of_frame` in
`src/New/Determinant/Exchange/RealVectors.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized from families of diagonal sign matrices over `ℂ` to
left-regular block forms `A`.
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

/-- **Blockwise form preservation for an orthogonal sum**: `g ∈ U(diag(A, D))` exactly when the four
blocks of `gᴴ * diag(A, D) * g`, computed from the blocks of `g`, are those of `diag(A, D)`. -/
theorem mem_unitaryGroupOf_fromBlocks_iff {g : GL (m ⊕ n) R} :
    g ∈ unitaryGroupOf (fromBlocks A 0 0 D) ↔
      (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁ᴴ * A * (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁ +
          (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₁ᴴ * D *
            (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₁ = A ∧
        (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁ᴴ * A * (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₂ +
          (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₁ᴴ * D *
            (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂ = 0 ∧
        (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₂ᴴ * A * (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁ +
          (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂ᴴ * D *
            (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₁ = 0 ∧
        (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₂ᴴ * A * (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₂ +
          (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂ᴴ * D *
            (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂ = D := by
  rw [mem_unitaryGroupOf_iff]
  conv_lhs => rw [star_eq_conjTranspose, ← fromBlocks_toBlocks (g : Matrix (m ⊕ n) (m ⊕ n) R),
    fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
  simp only [Matrix.mul_zero, add_zero, zero_add]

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

theorem toBlocks₁₁_fromBlocksHom (a : unitaryGroupOf A) (d : unitaryGroupOf D) :
    ((fromBlocksHom A D (a, d) : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁ =
      ((a : GL m R) : Matrix m m R) := by
  simp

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
  refine ⟨by rintro ⟨⟨a, d⟩, rfl⟩; simp, fun h ↦ ?_⟩
  obtain ⟨⟨u, v⟩, huv⟩ := mem_range_fromBlocksGL_iff.2 h
  have hmem := fromBlocksGL_mem_unitaryGroupOf_iff.1 (huv.symm ▸ g.property)
  exact ⟨(⟨u, hmem.1⟩, ⟨v, hmem.2⟩), Subtype.ext huv⟩

/-- If `g ∈ U(fromBlocks A 0 0 D)` has second column block equal to that of `1`, then `D` kills
its lower-left block `toBlocks₂₁`. -/
private theorem mul_toBlocks₂₁_eq_zero_of_toCols₂_eq {g : unitaryGroupOf (fromBlocks A 0 0 D)}
    (hcols : ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ = fromRows 0 1) :
    D * ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₁ = 0 := by
  obtain ⟨h₁₂, h₂₂⟩ := toCols₂_eq_fromRows_iff.1 hcols
  have h := (mem_unitaryGroupOf_fromBlocks_iff.1 g.property).2.2.1
  simpa [h₁₂, h₂₂] using h

/-- If `g ∈ U(fromBlocks A 0 0 D)` has first column block equal to that of `1`, then `A` kills
its upper-right block `toBlocks₁₂`. -/
private theorem mul_toBlocks₁₂_eq_zero_of_toCols₁_eq {g : unitaryGroupOf (fromBlocks A 0 0 D)}
    (hcols : ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ = fromRows 1 0) :
    A * ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₂ = 0 := by
  obtain ⟨h₁₁, h₂₁⟩ := toCols₁_eq_fromRows_iff.1 hcols
  have h := (mem_unitaryGroupOf_fromBlocks_iff.1 g.property).2.1
  simpa [h₁₁, h₂₁] using h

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
  have hblocks := toCols₂_eq_fromRows_iff.1 hcols
  have h₂₁ := Matrix.mul_left_cancel_of_mulVec_injective
    (Matrix.isLeftRegular_iff_mulVec_injective.mp hD)
    ((mul_toBlocks₂₁_eq_zero_of_toCols₂_eq hcols).trans (Matrix.mul_zero D).symm)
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
  have hblocks := toCols₁_eq_fromRows_iff.1 hcols
  have h₁₂ := Matrix.mul_left_cancel_of_mulVec_injective
    (Matrix.isLeftRegular_iff_mulVec_injective.mp hA)
    ((mul_toBlocks₁₂_eq_zero_of_toCols₁_eq hcols).trans (Matrix.mul_zero A).symm)
  obtain ⟨⟨a, d⟩, had⟩ := mem_range_fromBlocksHom_iff.2 ⟨h₁₂, hblocks.2⟩
  have ha : a = 1 := unitaryGroupOf.ext (by
    rw [← toBlocks₁₁_fromBlocksHom a d, had]; exact hblocks.1)
  exact ⟨d, by rw [fromBlocksInr_apply, ← ha]; exact had⟩

/-- If `D` is left regular, two unitary matrices `g`, `h` have the same right columns exactly when
`g⁻¹ * h` lies in the embedded first summand. -/
theorem toCols₂_eq_iff_inv_mul_mem_range_fromBlocksInl (hD : IsLeftRegular D)
    (g h : unitaryGroupOf (fromBlocks A 0 0 D)) :
    ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ =
        ((h : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ ↔
      g⁻¹ * h ∈ (fromBlocksInl A D).range := by
  rw [mem_range_fromBlocksInl_iff hD, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul,
    toCols₂_mul]
  -- the identity columns are the right columns of `g⁻¹ * g`
  have hone : fromRows (0 : Matrix m n R) 1 =
      (((g : GL (m ⊕ n) R)⁻¹ : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) *
        ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ := by
    rw [← toCols₂_mul, Units.inv_mul, toCols₂_one]
  rw [hone]
  constructor
  · intro he
    rw [he]
  · intro he
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] using
      (congrArg (((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) * ·) he).symm

/-- If `D` is left regular, the left cosets of the embedded first summand are equivalent to the
attainable right column blocks. The forward map reads the right columns of a representative. -/
noncomputable def quotientFromBlocksInlEquiv (hD : IsLeftRegular D) :
    unitaryGroupOf (fromBlocks A 0 0 D) ⧸ (fromBlocksInl A D).range ≃
      Set.range fun g : unitaryGroupOf (fromBlocks A 0 0 D) ↦
        ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ :=
  (Quotient.congrRight fun g h ↦ QuotientGroup.leftRel_apply.trans
    (toCols₂_eq_iff_inv_mul_mem_range_fromBlocksInl hD g h).symm).trans
    (Setoid.quotientKerEquivRange _)

/-- The equivalence sends the coset of `g` to the right columns of `g`. -/
@[simp] theorem coe_quotientFromBlocksInlEquiv_mk (hD : IsLeftRegular D)
    (g : unitaryGroupOf (fromBlocks A 0 0 D)) :
    (quotientFromBlocksInlEquiv hD (QuotientGroup.mk g)).val =
      ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ :=
  -- `Quotient.congrRight` keeps the representative and `Setoid.quotientKerEquivRange` evaluates
  -- the map on it
  (rfl)

/-- For `w ∈ U(fromBlocks A 0 0 D)` and `g ∈ U(A)`,
`w * diag(g, 1) * w⁻¹ - 1 = w * diag(g - 1, 0) * w⁻¹`. -/
theorem conj_fromBlocksInl_sub_one (w : unitaryGroupOf (fromBlocks A 0 0 D))
    (g : unitaryGroupOf A) :
    (((w * fromBlocksInl A D g * w⁻¹ :
        unitaryGroupOf (fromBlocks A 0 0 D)) :
          GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) - 1 =
      ((w : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) *
        fromBlocks (((g : GL m R) : Matrix m m R) - 1) 0 0 0 *
        (((w⁻¹ : unitaryGroupOf (fromBlocks A 0 0 D)) :
          GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) := by
  have hblock :
      ((fromBlocksInl A D g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) - 1 =
        fromBlocks (((g : GL m R) : Matrix m m R) - 1) 0 0 0 := by
    rw [coe_fromBlocksInl, coe_fromBlocksGL]
    ext (a | a) (b | b) <;> simp [Matrix.one_apply]
  rw [← hblock, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  simp [Matrix.mul_assoc]

/-- For `w ∈ U(fromBlocks A 0 0 D)` and `g ∈ U(A)`,
`(w * diag(g, 1) * w⁻¹ - 1) * w = w * diag(g - 1, 0)`. -/
theorem conj_fromBlocksInl_sub_one_mul (w : unitaryGroupOf (fromBlocks A 0 0 D))
    (g : unitaryGroupOf A) :
    ((((w * fromBlocksInl A D g * w⁻¹ :
        unitaryGroupOf (fromBlocks A 0 0 D)) :
          GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) - 1) *
        ((w : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) =
      ((w : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) *
        fromBlocks (((g : GL m R) : Matrix m m R) - 1) 0 0 0 := by
  rw [conj_fromBlocksInl_sub_one w g, Matrix.mul_assoc, Subgroup.coe_inv, Units.inv_mul,
    Matrix.mul_one]

/-- For `w ∈ U(fromBlocks A 0 0 D)` and `g ∈ U(A)`, `w * fromBlocksInl A D g * w⁻¹ - 1` acts on
the first column block `w.toCols₁` by right multiplication by `g - 1`. -/
theorem conj_fromBlocksInl_sub_one_mul_toCols₁ (w : unitaryGroupOf (fromBlocks A 0 0 D))
    (g : unitaryGroupOf A) :
    ((((w * fromBlocksInl A D g * w⁻¹ :
        unitaryGroupOf (fromBlocks A 0 0 D)) :
          GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) - 1) *
        ((w : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ =
      ((w : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ *
        (((g : GL m R) : Matrix m m R) - 1) := by
  rw [← toCols₁_mul, conj_fromBlocksInl_sub_one_mul, toCols₁_mul_fromBlocks, Matrix.mul_zero,
    add_zero]

/-- For `w ∈ U(fromBlocks A 0 0 D)` and `g ∈ U(A)`, the conjugate `w * fromBlocksInl A D g * w⁻¹`
fixes the second column block `w.toCols₂`. -/
theorem conj_fromBlocksInl_sub_one_mul_toCols₂ (w : unitaryGroupOf (fromBlocks A 0 0 D))
    (g : unitaryGroupOf A) :
    ((((w * fromBlocksInl A D g * w⁻¹ :
        unitaryGroupOf (fromBlocks A 0 0 D)) :
          GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) - 1) *
        ((w : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ = 0 := by
  rw [← toCols₂_mul, conj_fromBlocksInl_sub_one_mul, toCols₂_mul_fromBlocks, Matrix.mul_zero,
    Matrix.mul_zero, add_zero]

/-- When `D` is left-regular, an element `g ∈ U(fromBlocks A 0 0 D)` fixes `w.toCols₂`
(`(g - 1) * w.toCols₂ = 0`) if and only if `g = w * fromBlocksInl A D y * w⁻¹` for some
`y ∈ U(A)`. -/
theorem sub_one_mul_toCols₂_eq_zero_iff_exists_conj_fromBlocksInl (hD : IsLeftRegular D)
    (w : unitaryGroupOf (fromBlocks A 0 0 D)) {g : unitaryGroupOf (fromBlocks A 0 0 D)} :
    (((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) - 1) *
        ((w : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ = 0 ↔
      ∃ y : unitaryGroupOf A, w * fromBlocksInl A D y * w⁻¹ = g := by
  refine ⟨fun hg ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ conj_fromBlocksInl_sub_one_mul_toCols₂ w y⟩
  let W : Matrix (m ⊕ n) (m ⊕ n) R := ((w : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R)
  let G : Matrix (m ⊕ n) (m ⊕ n) R := ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R)
  have hGu : G * W.toCols₂ = W.toCols₂ :=
    sub_eq_zero.mp (by rwa [Matrix.sub_mul, Matrix.one_mul] at hg)
  have hcols : (((w⁻¹ * g * w : unitaryGroupOf (fromBlocks A 0 0 D)) : GL (m ⊕ n) R) :
      Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ = fromRows 0 1 := by
    have hmul : (((w⁻¹ * g * w : unitaryGroupOf (fromBlocks A 0 0 D)) : GL (m ⊕ n) R) :
        Matrix (m ⊕ n) (m ⊕ n) R) =
        (((w⁻¹ : unitaryGroupOf (fromBlocks A 0 0 D)) : GL (m ⊕ n) R) :
          Matrix (m ⊕ n) (m ⊕ n) R) * (G * W) := by simp [G, W, Matrix.mul_assoc]
    have h1 : (((w⁻¹ * g * w : unitaryGroupOf (fromBlocks A 0 0 D)) : GL (m ⊕ n) R) :
        Matrix (m ⊕ n) (m ⊕ n) R).toCols₂ =
        (((w⁻¹ : unitaryGroupOf (fromBlocks A 0 0 D)) : GL (m ⊕ n) R) :
          Matrix (m ⊕ n) (m ⊕ n) R) * (G * W.toCols₂) := by
      rw [hmul, toCols₂_mul, toCols₂_mul]
    rw [h1, hGu, ← toCols₂_mul, Subgroup.coe_inv, Units.inv_mul, toCols₂_one]
  obtain ⟨y, hy⟩ := (mem_range_fromBlocksInl_iff hD).2 hcols
  exact ⟨y, by rw [hy]; group⟩

/-- The first block of columns of an element of `U(fromBlocks A 0 0 D)` has Gram matrix `A`. -/
theorem conjTranspose_toCols₁_mul_fromBlocks_mul_toCols₁
    (g : unitaryGroupOf (fromBlocks A 0 0 D)) :
    ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ᴴ * fromBlocks A 0 0 D *
      ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ = A := by
  have h := congrArg toBlocks₁₁ (mem_unitaryGroupOf_iff.1 g.property)
  rwa [toBlocks_fromBlocks₁₁, star_eq_conjTranspose, ← toRows₁_toCols₁, toCols₁_mul, toRows₁_mul,
    toRows₁_mul, toRows₁_conjTranspose] at h

/-- The first block of columns of `h * diag(c, d)` is that of `h` times `c`. -/
theorem toCols₁_mul_fromBlocksHom (h : unitaryGroupOf (fromBlocks A 0 0 D)) (c : unitaryGroupOf A)
    (d : unitaryGroupOf D) :
    (((h * fromBlocksHom A D (c, d) : unitaryGroupOf (fromBlocks A 0 0 D)) : GL (m ⊕ n) R) :
        Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ =
      ((h : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ * ((c : GL m R) : Matrix m m R) :=
  GeneralLinearGroup.toCols₁_coe_mul_fromBlocksGL (h : GL (m ⊕ n) R) c d

/-- Let `A` be left-regular and `c ∈ U(A)`. The first block of columns of `g` is that of `h` times
`c` if and only if `g = h * diag(c, d)` for some `d ∈ U(D)`. -/
theorem toCols₁_eq_toCols₁_mul_iff_exists_mul_fromBlocksHom (hA : IsLeftRegular A)
    (g h : unitaryGroupOf (fromBlocks A 0 0 D)) (c : unitaryGroupOf A) :
    ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ =
        ((h : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ * ((c : GL m R) : Matrix m m R) ↔
      ∃ d : unitaryGroupOf D, h * fromBlocksHom A D (c, d) = g := by
  refine ⟨fun hg ↦ ?_, fun ⟨d, hd⟩ ↦ hd ▸ toCols₁_mul_fromBlocksHom h c d⟩
  -- `(h * diag(c, 1))⁻¹ * g` has the first columns of the identity
  have hcols : ((((h * fromBlocksHom A D (c, 1))⁻¹ * g : unitaryGroupOf (fromBlocks A 0 0 D)) :
      GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ = fromRows 1 0 := by
    rw [Subgroup.coe_mul, Units.val_mul, toCols₁_mul, hg, ← toCols₁_mul_fromBlocksHom h c 1,
      ← toCols₁_mul, Subgroup.coe_inv, Units.inv_mul, toCols₁_one]
  obtain ⟨d, hd⟩ := (mem_range_fromBlocksInr_iff hA).2 hcols
  refine ⟨d, ?_⟩
  rw [fromBlocksInr_apply, eq_inv_mul_iff_mul_eq, mul_assoc, ← map_mul] at hd
  simpa using hd

section CommRing

variable {R : Type*} [CommRing R] [StarRing R] {A : Matrix m m R} {D : Matrix n n R}

/-- Over a commutative ring, if the first block of columns of `g` is that of `h` times a square
matrix `c`, then `c` is an element of `U(A)`. -/
theorem exists_coe_eq_of_toCols₁_eq_toCols₁_mul {g h : unitaryGroupOf (fromBlocks A 0 0 D)}
    {c : Matrix m m R}
    (hc : ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ =
      ((h : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ * c) :
    ∃ u : unitaryGroupOf A, ((u : GL m R) : Matrix m m R) = c := by
  -- `h⁻¹ * g` has first columns `(c, 0)`, so it is block triangular and `c` is invertible
  have hcols : (((h⁻¹ * g : unitaryGroupOf (fromBlocks A 0 0 D)) : GL (m ⊕ n) R) :
      Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ = fromRows c 0 := by
    rw [Subgroup.coe_mul, Units.val_mul, toCols₁_mul, hc, ← Matrix.mul_assoc, ← toCols₁_mul,
      Subgroup.coe_inv, Units.inv_mul, toCols₁_one, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  obtain ⟨h₁₁, h₂₁⟩ := toCols₁_eq_fromRows_iff.1 hcols
  have hdet := isUnits_det_units ((h⁻¹ * g : unitaryGroupOf (fromBlocks A 0 0 D)) : GL (m ⊕ n) R)
  rw [← fromBlocks_toBlocks (((h⁻¹ * g : unitaryGroupOf (fromBlocks A 0 0 D)) : GL (m ⊕ n) R) :
    Matrix (m ⊕ n) (m ⊕ n) R), h₁₁, h₂₁, det_fromBlocks_zero₂₁] at hdet
  obtain ⟨u, rfl⟩ := (isUnit_iff_isUnit_det c).2 (isUnit_of_mul_isUnit_left hdet)
  refine ⟨⟨u, mem_unitaryGroupOf_iff.2 ?_⟩, rfl⟩
  -- the first columns of `g` and of `h` both have Gram matrix `A`
  have hg := conjTranspose_toCols₁_mul_fromBlocks_mul_toCols₁ g
  rw [hc, conjTranspose_mul] at hg
  calc star (u : Matrix m m R) * A * (u : Matrix m m R)
      = (u : Matrix m m R)ᴴ * (((h : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ᴴ *
          fromBlocks A 0 0 D * ((h : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₁) *
            (u : Matrix m m R) := by
        rw [conjTranspose_toCols₁_mul_fromBlocks_mul_toCols₁, star_eq_conjTranspose]
    _ = A := by simpa only [Matrix.mul_assoc] using hg

/-- Over a commutative ring, let `A` be left-regular. The first block of columns of `g` is that of
`h` times some square matrix if and only if `h⁻¹ * g` is block diagonal, that is, lies in the image
of `U(A) × U(D)`. By `exists_coe_eq_of_toCols₁_eq_toCols₁_mul` the square matrix is then an element
of `U(A)`. -/
theorem exists_toCols₁_eq_toCols₁_mul_iff_inv_mul_mem_range_fromBlocksHom (hA : IsLeftRegular A)
    (g h : unitaryGroupOf (fromBlocks A 0 0 D)) :
    (∃ c : Matrix m m R, ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ =
        ((h : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toCols₁ * c) ↔
      h⁻¹ * g ∈ (fromBlocksHom A D).range := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨u, rfl⟩ := exists_coe_eq_of_toCols₁_eq_toCols₁_mul hc
    obtain ⟨d, hd⟩ := (toCols₁_eq_toCols₁_mul_iff_exists_mul_fromBlocksHom hA g h u).1 hc
    exact ⟨(u, d), eq_inv_mul_of_mul_eq hd⟩
  · rintro ⟨⟨c, d⟩, hcd⟩
    exact ⟨_, (toCols₁_eq_toCols₁_mul_iff_exists_mul_fromBlocksHom hA g h c).2
      ⟨d, mul_eq_of_eq_inv_mul hcd⟩⟩

end CommRing

end unitaryGroupOf

end Matrix
