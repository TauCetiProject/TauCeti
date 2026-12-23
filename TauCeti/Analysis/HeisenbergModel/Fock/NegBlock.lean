/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.ComplementaryMinor

/-!
# Determinants of the block of sign `−1`

For the signs `+1` on `p` and `−1` on `q`, the block `u₋₋` of a matrix `u` on `p ⊕ q` on the
coordinates of sign `−1` has the determinant of the lower right block of `u`.

The block of sign `−1` for the opposite signs `−ε` is the block `u₊₊` of `u` on the coordinates
of sign `+1`. For `g ∈ U(ε)`, Jacobi's complementary-minor identity
(`Matrix.det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl`) gives
`det g₊₊ = det g · det (g⁻¹)₋₋`, and `(g⁻¹)₋₋ = (g₋₋)ᴴ`.

In terms of the diagonal blocks `u.toSquareBlock ε σ` on the indices of each sign `σ`, the blocks
of `g ∈ U(ε)` are invertible (`TauCeti.Fock.det_toSquareBlock_ne_zero`), satisfy Jacobi's identity
`det g₊₊ = det g · conj (det g₋₋)` (`TauCeti.Fock.det_toSquareBlock_one_eq`), and those of `g⁻¹`
are their conjugate transposes (`TauCeti.Fock.toSquareBlock_inv`); moreover `|det g| = 1`
(`TauCeti.Fock.conj_det_mul_det`).

## Main results

* `TauCeti.Fock.det_negBlock_sumElim`: `det (negBlock (Sum.elim 1 (-1)) u) = det u₂₂`.
* `TauCeti.Fock.det_negBlock_neg`: `det (negBlock (-ε) u) = det u₊₊`.
* `TauCeti.Fock.det_posBlock`: `det g₊₊ = det g · conj (det g₋₋)` for `g ∈ U(ε)`.
* `TauCeti.Fock.det_toSquareBlock_one`, `TauCeti.Fock.toSquareBlock_neg_one`: the blocks of signs
  `1` and `-1` through `posBlock` and `negBlock`.
* `TauCeti.Fock.det_toSquareBlock_one_eq`, `TauCeti.Fock.det_toSquareBlock_ne_zero`,
  `TauCeti.Fock.toSquareBlock_inv`, `TauCeti.Fock.conj_det_mul_det`: the blocks of `g ∈ U(ε)`.

## Attribution

The statements on the blocks of each sign are adapted from `U.principalMinor_sign_ne_zero` in
`src/Lib/DiscreteSeries/FlenstedJensen/SquareIntegrability.lean` and from
`jacobi_complementary_minor`, `U.principalMinor_coe_inv` in
`src/Lib/General/LinearAlgebra/HermitianMatrices.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean).

## References

Used in `New.Space.Splitting.realMultiplier_mul_det_div_norm_nonneg` in
`src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix
open scoped ComplexConjugate

namespace TauCeti.Fock

/-- For the signs `+1` on `p` and `-1` on `q`, the block `u₋₋` of a matrix `u` on `p ⊕ q` on the
coordinates of sign `-1` has the determinant of the lower right block of `u`. -/
theorem det_negBlock_sumElim {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (u : Matrix (p ⊕ q) (p ⊕ q) ℂ) :
    (negBlock (Sum.elim (1 : p → ℤˣ) (-1 : q → ℤˣ)) u).det = u.toBlocks₂₂.det := by
  -- The coordinates of sign `-1` are those of `q`.
  obtain ⟨e, he⟩ : ∃ e : q ≃ {i // Sum.elim (1 : p → ℤˣ) (-1 : q → ℤˣ) i = -1},
      ∀ i, (e i : p ⊕ q) = Sum.inr i :=
    ⟨((Equiv.subtypeEquivRight fun i ↦ by rcases i with i | i <;> simp).trans
      Equiv.sumIsRight).symm, fun i ↦ by simp⟩
  rw [← det_submatrix_equiv_self e]
  congr 1
  ext i j
  rw [submatrix_apply, negBlock_apply, he, he]
  simp only [toBlocks₂₂, of_apply]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-- The block of sign `-1` for the signs `-ε` is the block `u₊₊` of sign `1` for `ε`, up to the
names of the indices: `det (negBlock (-ε) u) = det u₊₊`. -/
theorem det_negBlock_neg (u : Matrix ι ι ℂ) : (negBlock (-ε) u).det = (posBlock ε u).det := by
  -- The indices of sign `-1` for `-ε` are those of sign other than `-1` for `ε`.
  have hσ (i : ι) : ε i ≠ -1 ↔ (-ε) i = -1 := by
    rw [Pi.neg_apply, neg_eq_iff_eq_neg]
    exact Int.units_ne_iff_eq_neg
  rw [← det_submatrix_equiv_self (Equiv.subtypeEquivRight hσ)]
  congr 1
  ext i j
  simp only [submatrix_apply, negBlock_apply, posBlock_apply, Equiv.subtypeEquivRight_apply_coe]

/-- **Jacobi's complementary minor for `U(ε)`.** For `g ∈ U(ε)`, the block `g₊₊` of sign `1` has
determinant `det g · conj (det g₋₋)`. -/
theorem det_posBlock (g : unitaryGroup ε) :
    (posBlock ε ((g : GL ι ℂ) : Matrix ι ι ℂ)).det =
      ((g : GL ι ℂ) : Matrix ι ι ℂ).det * conj (negBlock ε ((g : GL ι ℂ) : Matrix ι ι ℂ)).det := by
  set e := Equiv.sumCompl fun i ↦ ε i = -1
  -- Jacobi: the minor of `g` off the indices of sign `-1` is `det g` times the complementary
  -- minor of `g⁻¹`, which is `(g₋₋)ᴴ` by `negBlock_inv`.
  have hJ := det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl
    ((g : GL ι ℂ) : Matrix ι ι ℂ) (((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ)
    (by rw [Subgroup.coe_inv, Units.mul_inv]) e 1 1
  simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul] at hJ
  have hpos : posBlock ε ((g : GL ι ℂ) : Matrix ι ι ℂ) =
      ((g : GL ι ℂ) : Matrix ι ι ℂ).submatrix (⇑(1 : Equiv.Perm ι) ∘ ⇑e ∘ Sum.inr)
        (⇑(1 : Equiv.Perm ι) ∘ ⇑e ∘ Sum.inr) := by
    ext i j
    simp only [posBlock_apply, submatrix_apply, Equiv.Perm.coe_one, CompTriple.comp_eq,
      Function.comp_apply, Equiv.sumCompl_apply_inr, e]
  have hinv : (((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ).submatrix
      (⇑(1 : Equiv.Perm ι) ∘ ⇑e ∘ Sum.inl) (⇑(1 : Equiv.Perm ι) ∘ ⇑e ∘ Sum.inl) =
        negBlock ε (((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) := by
    ext i j
    simp only [InvMemClass.coe_inv, coe_units_inv, Equiv.Perm.coe_one, CompTriple.comp_eq,
      submatrix_apply, Function.comp_apply, Equiv.sumCompl_apply_inl, negBlock_apply, e]
  rw [hpos, hJ, hinv, negBlock_inv, det_conjTranspose, Complex.star_def]

variable (ε) in
/-- The block of a matrix on the indices of sign `1` has the determinant of its positive block. -/
theorem det_toSquareBlock_one (u : Matrix ι ι ℂ) :
    (u.toSquareBlock ε 1).det = (posBlock ε u).det := by
  -- The indices of sign `1` are those of sign other than `-1`.
  let e : {i // ε i = 1} ≃ {i // ε i ≠ -1} :=
    Equiv.subtypeEquivRight fun i ↦ by rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  have h_block : (posBlock ε u).submatrix e e = u.toSquareBlock ε 1 := by
    ext i j
    simp [e]
  rw [← h_block, det_submatrix_equiv_self]

omit [Fintype ι] [DecidableEq ι] in
variable (ε) in
/-- The block of a matrix on the indices of sign `-1` is its negative block. -/
theorem toSquareBlock_neg_one (u : Matrix ι ι ℂ) : u.toSquareBlock ε (-1) = negBlock ε u := by
  ext i j
  simp

/-- **Jacobi's complementary minor for `U(ε)`**, for the blocks of the two signs:
`det g₊₊ = det g · conj (det g₋₋)`. -/
theorem det_toSquareBlock_one_eq (g : unitaryGroup ε) :
    (((g : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε 1).det =
      ((g : GL ι ℂ) : Matrix ι ι ℂ).det *
        conj (((g : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε (-1)).det := by
  rw [det_toSquareBlock_one, toSquareBlock_neg_one, det_posBlock]

/-- The blocks of a signed unitary matrix on the indices of either sign are invertible. -/
theorem det_toSquareBlock_ne_zero (g : unitaryGroup ε) (σ : ℤˣ) :
    (((g : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε σ).det ≠ 0 := by
  have h_neg : (((g : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε (-1)).det ≠ 0 := by
    rw [toSquareBlock_neg_one]
    have h := multiplier_ne_zero g
    rwa [multiplier_apply, map_ne_zero] at h
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [det_toSquareBlock_one_eq]
    exact mul_ne_zero (GeneralLinearGroup.det_ne_zero _) ((map_ne_zero _).2 h_neg)
  · exact h_neg

/-- The block of `g⁻¹` on the indices of one sign is the conjugate transpose of that of `g`, for
`g ∈ U(ε)`. -/
theorem toSquareBlock_inv (g : unitaryGroup ε) (σ : ℤˣ) :
    (((g⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε σ =
      (((g : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε σ)ᴴ := by
  rw [val_inv_unitaryGroup, signMatrix_eq_diagonal]
  ext i j
  have hi : ε i = σ := i.property
  have hj : ε j = σ := j.property
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp [toSquareBlock_def, diagonal_mul, mul_diagonal, hi, hj]

/-- The determinant of a signed unitary matrix has modulus one: `conj (det g) * det g = 1`. -/
theorem conj_det_mul_det (g : unitaryGroup ε) :
    conj ((g : GL ι ℂ) : Matrix ι ι ℂ).det * ((g : GL ι ℂ) : Matrix ι ι ℂ).det = 1 :=
  Unitary.mem_iff_star_mul_self.1
    (det_mem_unitary_of_mem_unitaryGroupOf isUnit_signMatrix g.property)

end TauCeti.Fock

