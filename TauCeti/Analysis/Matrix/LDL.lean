/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.LDL
public import TauCeti.LinearAlgebra.Matrix.GaussianElimination
import TauCeti.LinearAlgebra.Matrix.PosDef.Sylvester
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# The diagonals of the LDL decomposition

Mathlib's LDL decomposition writes a positive-definite matrix `S` as `L * D * Lᴴ` with `L` lower
triangular and `D` diagonal, but records nothing about the individual diagonal entries. This file
supplies them: the diagonal of `D` is positive, and both `LDL.lowerInv` and `LDL.lower` carry `1`
on the diagonal, so the lower factor of the decomposition is unitriangular.

Together these give the Cholesky factorization over `ℝ` or `ℂ`: writing `S = L D Lᴴ`, the matrix
`B = √D Lᴴ` is upper triangular with positive diagonal and `Bᴴ B = S`.

## Main results

* `LDL.diagEntries_pos` — the diagonal entries of `D` are positive.
* `LDL.lowerInv_apply_diag` and `LDL.lower_apply_diag` — the lower factor of the LDL
  decomposition and its inverse are unitriangular.
* `Matrix.PosDef.exists_isUpperTriangular_conjTranspose_mul_mul_eq_one` — a positive-definite
  matrix `S` is normalized to `1` by an upper triangular change of basis: `Pᴴ * S * P = 1`.
* `Matrix.PosDef.exists_conjTranspose_mul_mul_eq_one` — the same normalization for an index type
  without an order, where `P` is not required to be triangular.
* `Matrix.PosDef.exists_isUpperTriangular_conjTranspose_mul_self_eq` — a positive-definite matrix
  is `Bᴴ B` for an upper triangular `B` with positive diagonal (Cholesky factorization).
* `Matrix.IsUpperTriangular.det_leadingBlock_conjTranspose_mul_self` and
  `Matrix.IsUpperTriangular.re_det_leadingBlock_conjTranspose_mul_self_succ_div` — for `T` upper
  triangular, the leading principal minors of `Tᴴ T` are the products of the first `‖Tᵢᵢ‖²`, and the
  ratios of consecutive ones are the `‖Tᵢᵢ‖²`.
* `Matrix.PosDef.isLU_ldl` — the LDL decomposition `S = L D Lᴴ` is the LU factorization
  `S = L (D Lᴴ)`.
* `Matrix.PosDef.gaussLower_eq_ldlLower`, `Matrix.PosDef.gaussReduced_eq_ldlDiag_mul`,
  `Matrix.PosDef.gaussPivot_eq_ldlDiagEntries` — for a positive-definite matrix `A = L D Lᴴ`,
  elimination without pivoting gives the multiplier matrix `L`, the reduced matrix `D Lᴴ`,
  and the diagonal entries of `D` as pivots.
-/

public section

open scoped ComplexOrder Matrix

namespace TauCeti

variable {𝕜 n : Type*} [RCLike 𝕜] [LinearOrder n]
  [LocallyFiniteOrderBot n] [Fintype n] {S : Matrix n n 𝕜} (hS : S.PosDef)

/-- The diagonal entries in Mathlib's LDL decomposition of a positive-definite matrix are
positive. -/
theorem _root_.LDL.diagEntries_pos (i : n) : 0 < LDL.diagEntries hS i := by
  have hdiag : (LDL.diag hS).PosDef := by
    rw [LDL.diag_eq_lowerInv_conj]
    exact hS.mul_mul_conjTranspose_same
      (Matrix.vecMul_injective_of_invertible (LDL.lowerInv hS))
  simpa [LDL.diag] using hdiag.diag_pos (i := i)

/-- The lower factor in Mathlib's LDL decomposition is unitriangular: its inverse is the
Gram-Schmidt matrix, which carries `1` on the diagonal. -/
@[simp]
theorem _root_.LDL.lowerInv_apply_diag (i : n) : LDL.lowerInv hS i i = 1 := by
  let := Sᵀ.toNormedAddCommGroup hS.transpose
  let := Sᵀ.toInnerProductSpace hS.transpose.posSemidef
  rw [LDL.lowerInv]
  simpa only [Pi.basisFun_repr] using
    (Pi.basisFun 𝕜 n).repr_gramSchmidt_self_eq_one i

/-- The lower factor in Mathlib's LDL decomposition carries `1` on the diagonal, being the
inverse of a matrix that does. -/
@[simp]
theorem _root_.LDL.lower_apply_diag (i : n) : LDL.lower hS i i = 1 := by
  have htri : (LDL.lowerInv hS)ᵀ.IsUpperTriangular :=
    (LDL.isLowerTriangular_lowerInv hS).transpose
  have hinv := Matrix.inv_apply_diag_of_isUpperTriangular htri
    (LDL.lowerInv_apply_diag hS i)
  simpa [LDL.lower, ← Matrix.transpose_nonsing_inv] using hinv

include hS in
open Matrix in
/-- **Cholesky factorization**: a positive-definite matrix over `ℝ` or `ℂ` is `Bᴴ B` for an upper
triangular `B` with positive diagonal. Writing the LDL decomposition as `S = L D Lᴴ`, with `L`
lower unitriangular and `D` diagonal with positive real entries, take `B = √D Lᴴ`. -/
theorem _root_.Matrix.PosDef.exists_isUpperTriangular_conjTranspose_mul_self_eq :
    ∃ B : Matrix n n 𝕜, B.IsUpperTriangular ∧ (∀ i, 0 < B i i) ∧ Bᴴ * B = S := by
  have hd := LDL.diagEntries_pos hS
  -- the diagonal entries of `D` are the positive reals `re (d i)`
  have hre (i : n) : ((RCLike.re (LDL.diagEntries hS i) : ℝ) : 𝕜) = LDL.diagEntries hS i := by
    obtain ⟨x, -, hx⟩ := RCLike.pos_iff_exists_ofReal.1 (hd i)
    rw [← hx, RCLike.ofReal_re]
  set t : n → 𝕜 := fun i => ((√(RCLike.re (LDL.diagEntries hS i)) : ℝ) : 𝕜) with ht_def
  have ht (i : n) : 0 < t i :=
    RCLike.ofReal_pos.2 (Real.sqrt_pos.2 (RCLike.pos_iff.1 (hd i)).1)
  have htt : (diagonal t)ᴴ * diagonal t = LDL.diag hS := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, LDL.diag]
    congr 1
    funext i
    rw [Pi.star_apply, ht_def, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul,
      Real.mul_self_sqrt (RCLike.pos_iff.1 (hd i)).1.le, hre]
  have hLH := (LDL.isLowerTriangular_lower hS).conjTranspose_of_toDual (b := id)
  refine ⟨diagonal t * (LDL.lower hS)ᴴ, (blockTriangular_diagonal _).mul hLH, fun i => ?_, ?_⟩
  · have hdiag := congrFun (IsUpperTriangular.diag_mul (blockTriangular_diagonal t) hLH) i
    simp only [Pi.mul_apply, diag_apply] at hdiag
    rw [hdiag, diagonal_apply_eq, conjTranspose_apply, LDL.lower_apply_diag, star_one, mul_one]
    exact ht i
  · calc (diagonal t * (LDL.lower hS)ᴴ)ᴴ * (diagonal t * (LDL.lower hS)ᴴ)
        = LDL.lower hS * ((diagonal t)ᴴ * diagonal t) * (LDL.lower hS)ᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = S := by rw [htt, LDL.lower_conj_diag]

open Matrix in
/-- **The LDL decomposition is an LU factorization.** For positive-definite `S`, Mathlib's LDL
decomposition `S = L D Lᴴ` gives the LU factorization `S = L (D Lᴴ)`: `L` is unit lower
triangular and `D Lᴴ` is upper triangular. -/
theorem _root_.Matrix.PosDef.isLU_ldl :
    IsLU S (LDL.lower hS) (LDL.diag hS * (LDL.lower hS)ᴴ) where
  isLowerTriangular := LDL.isLowerTriangular_lower hS
  left_apply_self := LDL.lower_apply_diag hS
  isUpperTriangular := by
    rw [LDL.diag]
    exact (blockTriangular_diagonal _).mul
      ((LDL.isLowerTriangular_lower hS).conjTranspose_of_toDual (b := id))
  mul_eq := by rw [← Matrix.mul_assoc, LDL.lower_conj_diag]

end TauCeti

namespace Matrix.PosDef

section

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}

/-- The two statements of `gaussLower_eq_ldlLower` and `gaussReduced_eq_ldlDiag_mul`, from the
uniqueness of the LU decomposition. -/
private theorem gaussLower_eq_and_gaussReduced_eq (hA : A.PosDef) :
    gaussLower A = LDL.lower hA ∧ gaussReduced A n = LDL.diag hA * (LDL.lower hA)ᴴ := by
  have hmin (k : ℕ) (hk : k < n) : (A.leadingBlock k hk.le).det ≠ 0 :=
    ((posDef_iff_forall_det_leadingMinor_pos hA.isHermitian).1 hA k hk.le).ne'
  exact (isLU_gaussLower_gaussReduced A ((gaussPivot_ne_zero_iff A).2 hmin)).unique
    hA.isLU_ldl hmin

/-- For a positive-definite matrix `A = L D Lᴴ`, the multipliers of elimination without pivoting
are the entries of the unit lower triangular factor `L` of the LDL decomposition. -/
theorem gaussLower_eq_ldlLower (hA : A.PosDef) : gaussLower A = LDL.lower hA :=
  (gaussLower_eq_and_gaussReduced_eq hA).1

/-- For a positive-definite matrix `A = L D Lᴴ`, elimination without pivoting reduces `A` to the
upper triangular matrix `D Lᴴ` of the LDL decomposition. -/
theorem gaussReduced_eq_ldlDiag_mul (hA : A.PosDef) :
    gaussReduced A n = LDL.diag hA * (LDL.lower hA)ᴴ :=
  (gaussLower_eq_and_gaussReduced_eq hA).2

/-- The pivots of elimination on a positive-definite matrix are the diagonal entries of
the factor `D` in its LDL decomposition. -/
theorem gaussPivot_eq_ldlDiagEntries (hA : A.PosDef) (k : Fin n) :
    gaussPivot A k = LDL.diagEntries hA k := by
  rw [← gaussReduced_apply_self A k.isLt.le, gaussReduced_eq_ldlDiag_mul hA, LDL.diag,
    diagonal_mul, conjTranspose_apply, LDL.lower_apply_diag, star_one, mul_one]

end

variable {𝕜 n : Type*} [RCLike 𝕜] [LinearOrder n] [Fintype n] {S : Matrix n n 𝕜}

/-- **A positive-definite matrix is normalized to `1` by an upper triangular change of basis**:
there is an upper triangular `P` with `Pᴴ * S * P = 1`. If `L * S * Lᴴ = D` is the `LDL`
decomposition, then `P = Lᴴ * D^{-1/2}`. -/
theorem exists_isUpperTriangular_conjTranspose_mul_mul_eq_one (hS : S.PosDef) :
    ∃ P : Matrix n n 𝕜, P.IsUpperTriangular ∧ Pᴴ * S * P = 1 := by
  -- Mathlib's `LDL` decomposition is stated for a `LocallyFiniteOrderBot` index type. Every finite
  -- linear order is one, and the conclusion does not depend on the choice of instance.
  let : LocallyFiniteOrderBot n :=
    LocallyFiniteOrderBot.ofIic n (fun a => Finset.univ.filter (· ≤ a)) (by simp)
  have hd : ∀ i, ∃ x : ℝ, 0 < x ∧ (x : 𝕜) = LDL.diagEntries hS i := fun i =>
    RCLike.pos_iff_exists_ofReal.1 (LDL.diagEntries_pos hS i)
  choose x hx hxd using hd
  -- `c = D^{-1/2}`, so that `cᴴ D c = 1`
  set c : n → 𝕜 := fun i => ((Real.sqrt (x i))⁻¹ : ℝ)
  have hc : ∀ i, star (c i) * LDL.diagEntries hS i * c i = 1 := fun i => by
    have h : (Real.sqrt (x i))⁻¹ * x i * (Real.sqrt (x i))⁻¹ = 1 := by
      have h0 := (Real.sqrt_pos.2 (hx i)).ne'
      field_simp
      exact (Real.sq_sqrt (hx i).le).symm
    rw [← hxd i]
    simp only [c, RCLike.star_def, RCLike.conj_ofReal]
    exact_mod_cast h
  refine ⟨(LDL.lowerInv hS)ᴴ * diagonal c, ?_, ?_⟩
  · refine BlockTriangular.mul (fun i j hij => ?_) (blockTriangular_diagonal c)
    have h0 : LDL.lowerInv hS j i = 0 :=
      LDL.isLowerTriangular_lowerInv hS (OrderDual.toDual_lt_toDual.2 hij)
    rw [conjTranspose_apply, h0, star_zero]
  · calc ((LDL.lowerInv hS)ᴴ * diagonal c)ᴴ * S * ((LDL.lowerInv hS)ᴴ * diagonal c)
        = (diagonal c)ᴴ * (LDL.lowerInv hS * S * (LDL.lowerInv hS)ᴴ) * diagonal c := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by
          rw [← LDL.diag_eq_lowerInv_conj, LDL.diag, diagonal_conjTranspose,
            diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
          exact congrArg diagonal (funext hc)

omit [LinearOrder n] in
/-- **A positive-definite matrix is normalized to `1` by a change of basis**: there is a matrix
`P` with `Pᴴ * S * P = 1`. For a linearly ordered index type, `P` can be taken upper triangular:
see `Matrix.PosDef.exists_isUpperTriangular_conjTranspose_mul_mul_eq_one`. -/
theorem exists_conjTranspose_mul_mul_eq_one [DecidableEq n] (hS : S.PosDef) :
    ∃ P : Matrix n n 𝕜, Pᴴ * S * P = 1 := by
  let : LinearOrder n := LinearOrder.lift' _ (Fintype.equivFin n).injective
  obtain ⟨P, -, hP⟩ := hS.exists_isUpperTriangular_conjTranspose_mul_mul_eq_one
  -- the order brings its own decidable equality, which gives the same identity matrix
  exact ⟨P, by convert hP⟩

end Matrix.PosDef

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The leading principal minor of order `k` of `Tᴴ T`, for `T` upper triangular, is the product
of the first `k` squared diagonal moduli `‖Tᵢᵢ‖²`. -/
theorem IsUpperTriangular.det_leadingBlock_conjTranspose_mul_self {T : Matrix (Fin n) (Fin n) 𝕜}
    (hT : T.IsUpperTriangular) (k : ℕ) (hk : k ≤ n) :
    ((Tᴴ * T).leadingBlock k hk).det =
      ((∏ i : Fin k, ‖T (Fin.castLE hk i) (Fin.castLE hk i)‖ ^ 2 : ℝ) : 𝕜) := by
  rw [leadingBlock_mul_of_isUpperTriangular hT, leadingBlock_conjTranspose, det_mul,
    det_conjTranspose, det_of_isUpperTriangular (hT.leadingBlock k hk), RCLike.star_def,
    RCLike.conj_mul, norm_prod]
  simp [Finset.prod_pow]

/-- For `T` upper triangular, the ratio of the leading principal minors of `Tᴴ T` of orders `i + 1`
and `i` is `‖Tᵢᵢ‖²`, provided the earlier diagonal entries do not vanish. -/
theorem IsUpperTriangular.re_det_leadingBlock_conjTranspose_mul_self_succ_div
    {T : Matrix (Fin n) (Fin n) 𝕜} (hT : T.IsUpperTriangular) {i : Fin n}
    (hd : ∀ j < i, T j j ≠ 0) :
    RCLike.re ((Tᴴ * T).leadingBlock (i + 1) i.isLt).det /
      RCLike.re ((Tᴴ * T).leadingBlock i i.isLt.le).det = ‖T i i‖ ^ 2 := by
  have hlast : Fin.castLE i.isLt (Fin.last i) = i := Fin.ext (Fin.val_last _)
  rw [hT.det_leadingBlock_conjTranspose_mul_self, hT.det_leadingBlock_conjTranspose_mul_self,
    RCLike.ofReal_re, RCLike.ofReal_re, Fin.prod_univ_castSucc]
  simp only [Fin.castLE_castSucc, hlast]
  exact mul_div_cancel_left₀ _
    (Finset.prod_ne_zero_iff.2 fun j _ ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (hd _ j.isLt)))

end Matrix
