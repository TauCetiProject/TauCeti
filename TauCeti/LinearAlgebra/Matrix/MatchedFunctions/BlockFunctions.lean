/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.ComplementaryMinor
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Frame
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Complementary
import TauCeti.NumberTheory.MulChar.Basic

/-!
# Block functions are matrix partners

Let `R` be a commutative ring and `χ` a multiplicative character of `R` with values in a
commutative monoid with zero `Λ`. A function `f` of `a × b` matrices gives two *block functions*:
`Φ (x₁ x₂) = χ⁻¹ (det x₂) * f (x₂⁻¹ x₁)` on `a × (b ⊕ a)` matrices, where `x₁` and `x₂` are the
blocks of the columns `b` and `a`, and `Ψ (y₁; y₂) = χ⁻¹ (det y₁) * f (-y₂ y₁⁻¹)` on
`(b ⊕ a) × b` matrices, where `y₁` and `y₂` are the blocks of the rows `b` and `a`. Both vanish
where their square block is singular. They are partners for `χ` over `R` itself, that is
`Subring.AreMatrixPartners` for the subring `⊤` and the restriction of `χ` to it: a row frame
with invertible last block, and a column frame with invertible first block, are the frames of an
invertible matrix, and for `k ∈ GL_{b ⊕ a}(R)` the blocks of the last rows `x` of `k⁻¹` and of the
first columns `y` of `k` satisfy `det y₁ = det k * det x₂` by Jacobi's identity for principal
minors and `x₂⁻¹ x₁ = -y₂ y₁⁻¹` by `x * y = 0`.

When `R` is finite and `Λ` is a commutative semiring, paired with functions `L` and `L'` that
transform by `χ ∘ det` under `GL_a(R)` acting on the left, respectively `GL_b(R)` acting on the
right, the block functions give `∑ x, Φ x * L x = #GL_a(R) * ∑ z, f z * L (z 1)` and
`∑ y, Ψ y * L' y = #GL_b(R) * ∑ z, f z * L' (1; -z)`, where `(z 1)` has the block `z` on the
columns `b` and the identity on the columns `a`, and `(1; -z)` has the identity on the rows `b`
and the block `-z` on the rows `a`.

## Main definitions

* `MulChar.rowBlockFun χ f` and `MulChar.colBlockFun χ f`: the block functions of `f`.

## Main results

* `MulChar.rowBlockFun_apply`, `MulChar.colBlockFun_apply`: the block functions at a general matrix.
* `MulChar.areMatrixPartners_rowBlockFun_colBlockFun`: the block functions of `f` are partners.
* `MulChar.sum_rowBlockFun_mul`, `MulChar.sum_colBlockFun_mul`: the pairings of the block
  functions with equivariant functions.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/New/Determinant/Exchange/MatchingPartners.lean` (declaration `New.Rows.areMatched_block`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. The statements follow this declaration.
-/

public section

open Matrix

namespace MulChar

variable {R Λ a b : Type*} [CommRing R]

section BlockFun

variable [CommMonoidWithZero Λ]

/-- The row block function of a function `f` of `a × b` matrices: at an `a × (b ⊕ a)` matrix `x`,
with square block `x₂` of the columns `a` and block `x₁` of the columns `b`, it is
`χ⁻¹ (det x₂) * f (x₂⁻¹ * x₁)`. It vanishes where `x₂` is singular. -/
noncomputable def rowBlockFun [Fintype a] [DecidableEq a] (χ : MulChar R Λ)
    (f : Matrix a b R → Λ) (x : Matrix a (b ⊕ a) R) : Λ :=
  χ⁻¹ x.toCols₂.det * f (x.toCols₂⁻¹ * x.toCols₁)

/-- The column block function of a function `f` of `a × b` matrices: at a `(b ⊕ a) × b` matrix
`y`, with square block `y₁` of the rows `b` and block `y₂` of the rows `a`, it is
`χ⁻¹ (det y₁) * f (-(y₂ * y₁⁻¹))`. It vanishes where `y₁` is singular. -/
noncomputable def colBlockFun [Fintype b] [DecidableEq b] (χ : MulChar R Λ)
    (f : Matrix a b R → Λ) (y : Matrix (b ⊕ a) b R) : Λ :=
  χ⁻¹ y.toRows₁.det * f (-(y.toRows₂ * y.toRows₁⁻¹))

variable (χ : MulChar R Λ) (f : Matrix a b R → Λ)

/-- The row block function at a general matrix `x` is `χ⁻¹ (det x₂) * f (x₂⁻¹ * x₁)`, where `x₂`
is the square block of the columns `a` and `x₁` the block of the columns `b`. -/
theorem rowBlockFun_apply [Fintype a] [DecidableEq a] (x : Matrix a (b ⊕ a) R) :
    χ.rowBlockFun f x = χ⁻¹ x.toCols₂.det * f (x.toCols₂⁻¹ * x.toCols₁) :=
  (rfl)

/-- The column block function at a general matrix `y` is `χ⁻¹ (det y₁) * f (-(y₂ * y₁⁻¹))`, where
`y₁` is the square block of the rows `b` and `y₂` the block of the rows `a`. -/
theorem colBlockFun_apply [Fintype b] [DecidableEq b] (y : Matrix (b ⊕ a) b R) :
    χ.colBlockFun f y = χ⁻¹ y.toRows₁.det * f (-(y.toRows₂ * y.toRows₁⁻¹)) :=
  (rfl)

/-- The row block function vanishes where the square block of the columns `a` is singular. -/
@[simp]
theorem rowBlockFun_eq_zero [Fintype a] [DecidableEq a] {x : Matrix a (b ⊕ a) R}
    (hx : ¬IsUnit x.toCols₂.det) : χ.rowBlockFun f x = 0 := by
  rw [rowBlockFun_apply, χ⁻¹.map_nonunit hx, zero_mul]

/-- The column block function vanishes where the square block of the rows `b` is singular. -/
@[simp]
theorem colBlockFun_eq_zero [Fintype b] [DecidableEq b] {y : Matrix (b ⊕ a) b R}
    (hy : ¬IsUnit y.toRows₁.det) : χ.colBlockFun f y = 0 := by
  rw [colBlockFun_apply, χ⁻¹.map_nonunit hy, zero_mul]

/-- The row block function at `h * (z 1)`, the matrix with blocks `h z` on the columns `b` and `h`
on the columns `a`, is `χ⁻¹ (det h) * f z`. -/
theorem rowBlockFun_mul_fromCols [Fintype a] [DecidableEq a] (h : GL a R) (z : Matrix a b R) :
    χ.rowBlockFun f ((h : Matrix a a R) * fromCols z 1) = χ⁻¹ (h : Matrix a a R).det * f z := by
  rw [rowBlockFun_apply, mul_fromCols, toCols₁_fromCols, toCols₂_fromCols, Matrix.mul_one,
    nonsing_inv_mul_cancel_left _ _ (isUnits_det_units h)]

/-- The column block function at `(1; -z) * h`, the matrix with blocks `h` on the rows `b` and
`-z h` on the rows `a`, is `χ⁻¹ (det h) * f z`. -/
theorem colBlockFun_fromRows_mul [Fintype b] [DecidableEq b] (h : GL b R) (z : Matrix a b R) :
    χ.colBlockFun f (fromRows 1 (-z) * (h : Matrix b b R)) = χ⁻¹ (h : Matrix b b R).det * f z := by
  rw [colBlockFun_apply, fromRows_mul, toRows₁_fromRows, toRows₂_fromRows, Matrix.one_mul,
    Matrix.neg_mul, Matrix.neg_mul, mul_nonsing_inv_cancel_right _ _ (isUnits_det_units h),
    neg_neg]

/-- **Block functions are partners.** For every function `f` of `a × b` matrices, the row block
function `x ↦ χ⁻¹ (det x₂) * f (x₂⁻¹ x₁)` and the column block function
`y ↦ χ⁻¹ (det y₁) * f (-y₂ y₁⁻¹)` are partners for `χ` over `R` itself. -/
theorem areMatrixPartners_rowBlockFun_colBlockFun [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] :
    (⊤ : Subring R).AreMatrixPartners (χ.domRestrict ⊤) (χ.rowBlockFun f) (χ.colBlockFun f) := by
  rw [Subring.areMatrixPartners_top_iff]
  refine ⟨fun x hx ↦ exists_toRows₂_inv_eq_of_isUnit_det_toCols₂ x
      (by_contra fun hu ↦ hx (rowBlockFun_eq_zero χ f hu)),
    fun y hy ↦ exists_toCols₁_eq_of_isUnit_det_toRows₁ y
      (by_contra fun hu ↦ hy (colBlockFun_eq_zero χ f hu)), fun k ↦ ?_⟩
  -- For the last rows `x = (x₁ x₂)` of `k⁻¹` and the first columns `y = (y₁; y₂)` of `k`,
  -- Jacobi's identity gives `det y₁ = det k * det x₂`, and `x * y = 0` gives `x₁ y₁ = -x₂ y₂`.
  set x := (↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂
  set y := (k : Matrix (b ⊕ a) (b ⊕ a) R).toCols₁
  have hk : IsUnit (k : Matrix (b ⊕ a) (b ⊕ a) R).det := isUnits_det_units k
  have hjac : y.toRows₁.det = (k : Matrix (b ⊕ a) (b ⊕ a) R).det * x.toCols₂.det := by
    -- The blocks of the first columns and of the last rows are the principal submatrices.
    have hys : y.toRows₁ = (k : Matrix (b ⊕ a) (b ⊕ a) R).submatrix Sum.inl Sum.inl := by
      ext i j
      simp only [y, toRows₁_apply, toCols₁_apply, submatrix_apply]
    have hxs : x.toCols₂ = (k : Matrix (b ⊕ a) (b ⊕ a) R)⁻¹.submatrix Sum.inr Sum.inr := by
      ext i j
      simp only [x, toCols₂_apply, toRows₂_apply, submatrix_apply, coe_units_inv]
    rw [hys, hxs]
    simpa only [Equiv.coe_refl, Function.id_comp] using
      det_submatrix_comp_inl_eq_det_mul_det_submatrix_comp_inr_nonsing_inv _ hk
        (Equiv.refl (b ⊕ a))
  have hxy : x.toCols₁ * y.toRows₁ = -(x.toCols₂ * y.toRows₂) := by
    have h : x * y = 0 := k.toRows₂_inv_mul_toCols₁
    rw [← fromCols_toCols x, ← fromRows_toRows y, fromCols_mul_fromRows] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [rowBlockFun_apply, colBlockFun_apply]
  by_cases hu : IsUnit x.toCols₂.det
  · have hy₁ : IsUnit y.toRows₁.det := hjac ▸ hk.mul hu
    have hf : x.toCols₂⁻¹ * x.toCols₁ = -(y.toRows₂ * y.toRows₁⁻¹) := calc
      _ = x.toCols₂⁻¹ * (x.toCols₁ * y.toRows₁) * y.toRows₁⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hy₁, Matrix.mul_one]
      _ = _ := by
        rw [hxy, Matrix.mul_neg, Matrix.neg_mul, nonsing_inv_mul_cancel_left _ _ hu]
    rw [hf, hjac, map_mul, ← mul_assoc, ← mul_assoc, apply_mul_inv_apply_of_isUnit χ hk, one_mul]
  · have hu' : ¬IsUnit y.toRows₁.det := by
      rw [hjac, IsUnit.mul_iff]
      exact fun h ↦ hu h.2
    rw [χ⁻¹.map_nonunit hu, χ⁻¹.map_nonunit hu', zero_mul, zero_mul, mul_zero]

end BlockFun

section Sum

variable [CommSemiring Λ] (χ : MulChar R Λ) (f : Matrix a b R → Λ)

/-- Pairing the row block function of `f` with a function `L` of `a × (b ⊕ a)` matrices that
transforms by `χ ∘ det` under `GL_a(R)` acting on the left reduces to a sum over `f`: the sum of
`rowBlockFun f x * L x` over all `x` is `#GL_a(R)` times the sum of `f z * L (z 1)` over all `z`,
where `(z 1)` has the block `z` on the columns `b` and the identity on the columns `a`. -/
theorem sum_rowBlockFun_mul [Fintype R] [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    {L : Matrix a (b ⊕ a) R → Λ}
    (hL : ∀ (h : GL a R) (x : Matrix a (b ⊕ a) R), L ((h : Matrix a a R) * x) =
      χ (h : Matrix a a R).det * L x) :
    ∑ x, χ.rowBlockFun f x * L x = Nat.card (GL a R) * ∑ z, f z * L (fromCols z 1) := by
  classical
  calc ∑ x, χ.rowBlockFun f x * L x
      = ∑ x with IsUnit x.toCols₂.det, χ.rowBlockFun f x * L x := by
        refine (Finset.sum_filter_of_ne fun x _ hx ↦ ?_).symm
        by_contra hu
        exact hx (by rw [rowBlockFun_eq_zero χ f hu, zero_mul])
    _ = ∑ p : GL a R × Matrix a b R, f p.2 * L (fromCols p.2 1) := by
        refine (Finset.sum_bij (fun p _ ↦ (p.1 : Matrix a a R) * fromCols p.2 1) (fun p _ ↦ ?_)
          (fun p _ p' _ hpp' ↦ ?_) (fun x hx ↦ ?_) (fun p _ ↦ ?_)).symm
        · simp [mul_fromCols]
        · rw [mul_fromCols, mul_fromCols, Matrix.mul_one, Matrix.mul_one] at hpp'
          obtain ⟨h₂, h₁⟩ := fromCols_inj hpp'
          refine Prod.ext (Units.ext h₁) ?_
          rw [h₁] at h₂
          simpa [nonsing_inv_mul_cancel_left _ _ (isUnits_det_units p'.1)] using
            congrArg ((p'.1 : Matrix a a R)⁻¹ * ·) h₂
        · have hu : IsUnit x.toCols₂.det := (Finset.mem_filter.mp hx).2
          refine ⟨(GeneralLinearGroup.mk'' _ hu, x.toCols₂⁻¹ * x.toCols₁), Finset.mem_univ _, ?_⟩
          rw [GeneralLinearGroup.val_mk'', mul_fromCols, mul_nonsing_inv_cancel_left _ _ hu,
            Matrix.mul_one, fromCols_toCols]
        · rw [rowBlockFun_mul_fromCols, hL, mul_mul_mul_comm, mul_comm (χ⁻¹ _),
            apply_mul_inv_apply_of_isUnit χ (isUnits_det_units p.1), one_mul]
    _ = _ := by
        simp [Fintype.sum_prod_type, Nat.card_eq_fintype_card]

/-- Pairing the column block function of `f` with a function `L'` of `(b ⊕ a) × b` matrices that
transforms by `χ ∘ det` under `GL_b(R)` acting on the right reduces to a sum over `f`: the sum of
`colBlockFun f y * L' y` over all `y` is `#GL_b(R)` times the sum of `f z * L' (1; -z)` over all
`z`, where `(1; -z)` has the identity on the rows `b` and the block `-z` on the rows `a`. -/
theorem sum_colBlockFun_mul [Fintype R] [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    {L' : Matrix (b ⊕ a) b R → Λ}
    (hL' : ∀ (h : GL b R) (y : Matrix (b ⊕ a) b R), L' (y * (h : Matrix b b R)) =
      χ (h : Matrix b b R).det * L' y) :
    ∑ y, χ.colBlockFun f y * L' y = Nat.card (GL b R) * ∑ z, f z * L' (fromRows 1 (-z)) := by
  classical
  calc ∑ y, χ.colBlockFun f y * L' y
      = ∑ y with IsUnit y.toRows₁.det, χ.colBlockFun f y * L' y := by
        refine (Finset.sum_filter_of_ne fun y _ hy ↦ ?_).symm
        by_contra hu
        exact hy (by rw [colBlockFun_eq_zero χ f hu, zero_mul])
    _ = ∑ p : GL b R × Matrix a b R, f p.2 * L' (fromRows 1 (-p.2)) := by
        refine (Finset.sum_bij (fun p _ ↦ fromRows 1 (-p.2) * (p.1 : Matrix b b R))
          (fun p _ ↦ ?_) (fun p _ p' _ hpp' ↦ ?_) (fun y hy ↦ ?_) (fun p _ ↦ ?_)).symm
        · simp [fromRows_mul]
        · rw [fromRows_mul, fromRows_mul, Matrix.one_mul, Matrix.one_mul] at hpp'
          obtain ⟨h₁, h₂⟩ := fromRows_inj hpp'
          refine Prod.ext (Units.ext h₁) ?_
          rw [h₁, Matrix.neg_mul, Matrix.neg_mul, neg_inj] at h₂
          simpa [mul_nonsing_inv_cancel_right _ _ (isUnits_det_units p'.1)] using
            congrArg (· * (p'.1 : Matrix b b R)⁻¹) h₂
        · have hu : IsUnit y.toRows₁.det := (Finset.mem_filter.mp hy).2
          refine ⟨(GeneralLinearGroup.mk'' _ hu, -(y.toRows₂ * y.toRows₁⁻¹)), Finset.mem_univ _,
            ?_⟩
          rw [GeneralLinearGroup.val_mk'', fromRows_mul, Matrix.one_mul, neg_neg,
            nonsing_inv_mul_cancel_right _ _ hu, fromRows_toRows]
        · rw [colBlockFun_fromRows_mul, hL', mul_mul_mul_comm, mul_comm (χ⁻¹ _),
            apply_mul_inv_apply_of_isUnit χ (isUnits_det_units p.1), one_mul]
    _ = _ := by
        simp [Fintype.sum_prod_type, Nat.card_eq_fintype_card]

end Sum

end MulChar
