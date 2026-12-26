/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.GramSection.DualFrame
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order

/-!
# Realizing cross Gram matrices of Bessel frames

In the split Hermitian space, fix the standard frame of isotropic vectors followed by the
negative unit vector. For an invertible matrix `Z` whose inverse has last diagonal entry of
modulus at most one, we continuously choose a second frame with the same Gram matrix and with
cross Gram `Z` against the standard frame. These frames supply the prescribed columns of an
isometry realizing the cross Gram. Normalizing the second frame on the right by `Z⁻¹` reduces
the cross Gram condition to the identity.

`TauCeti.besselGramFrame` is an entrywise adaptation of `New.RealPlace.sectionFrame Z Zᴴ`;
its normalized coefficients use `New.RealPlace.sectionCoeff`. The Bessel coordinates and
open-cell condition are those of `New.RealPlace.gramSection`. All three are from
`grh/src/New/Spanning/Bessel/GramSection.lean` of lsernau/grh-lean, revision `72fead1`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). The Lean code is
adapted from the open Tau Ceti pull request #48599 by sqrt-of-2.

## Main results

* `TauCeti.besselNormalizedFrame`: the frame for given coefficients, with cross Gram the identity
  (`besselNormalizedFrame_cross`), self-Gram `-(ā_i a_j)` when `|t|² = 1 - |a_r|²`
  (`besselNormalizedFrame_gram`), joint continuity in the coefficients
  (`continuous_besselNormalizedFrame`) and its decomposition `besselNormalizedFrame_eq`.
* `TauCeti.single_eStar_eq_besselNormalizedFrame_mulVec_add`: the dual vectors `e*_m` in terms of
  the normalized frame and the standard frame.
* `TauCeti.besselGramFrame` (`besselGramFrame_def`), with cross Gram `Z`
  (`besselGramFrame_crossGram`), the self-Gram of the standard frame (`besselGramFrame_selfGram`)
  and continuity (`continuousOn_besselGramFrame`).
* `besselGramFrame_crossGram_left`, `besselGramFrame_crossGram_right`: the cross Grams as products.
-/

public section

open Matrix

namespace TauCeti

open Fin

variable {r : ℕ} {κ : Type*} [DecidableEq κ]

/-- The normalized Bessel Gram frame with coefficients `a`, and with the arbitrary complex
coefficient `t` placed at the positive coordinate `x_k`. Its column `m < r` is
`e*_m - (a_m / 2) ∑_{j < r} ā_j e_j` and its last column is `t x_k - z - a_r ∑_{j < r} ā_j e_j`.
It has cross Gram the identity with the standard Bessel frame, and if `|t|² = 1 - |a_r|²` its
self-Gram is the matrix `-(ā_i a_j)`. The frame `TauCeti.besselGramFrame k Z` is this frame for
`a` the last row of `Z⁻¹` and `t = √(1 - |a_r|²)`, multiplied by `Z` (`besselGramFrame_def`). -/
noncomputable def besselNormalizedFrame (k : κ) (a : Fin (r + 1) → ℂ) (t : ℂ) :
    Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ :=
  besselDualFrameOfGram k (-vecMulVec (star a) a) t

/-- The normalized frame specializes the dual frame to the negative outer product of `a`. -/
theorem besselNormalizedFrame_def (k : κ) (a : Fin (r + 1) → ℂ) (t : ℂ) :
    besselNormalizedFrame k a t = besselDualFrameOfGram k (-vecMulVec (star a) a) t :=
  (rfl)

local notation "J" => splitGram r (middleGram (κ := κ) (1 : ℂ))

/-- The normalized frame has cross Gram the identity with the standard Bessel frame, for all
coefficients `a` and `t`. -/
theorem besselNormalizedFrame_cross [Fintype κ] (k : κ) (a : Fin (r + 1) → ℂ)
    (t : ℂ) :
    (J * besselNormalizedFrame k a t).submatrix besselFrame id = 1 :=
  besselDualFrameOfGram_cross k _ t

open scoped ComplexOrder in
/-- If `|t|² = 1 - |a_r|²`, the self-Gram of the normalized frame is the matrix `-(ā_i a_j)`. -/
theorem besselNormalizedFrame_gram [Fintype κ] (k : κ) (a : Fin (r + 1) → ℂ) (t : ℂ)
    (ht : star t * t = 1 - star (a (last r)) * a (last r)) :
    (besselNormalizedFrame k a t)ᴴ * J * besselNormalizedFrame k a t = -vecMulVec (star a) a := by
  refine besselDualFrameOfGram_gram k ?_ ?_
  · exact (Matrix.posSemidef_vecMulVec_star_self a).isHermitian.neg
  · simpa [vecMulVec_apply, sub_eq_add_neg] using ht

/-- The normalized frame depends continuously on the coefficients `(a, t)`. -/
theorem continuous_besselNormalizedFrame (k : κ) :
    Continuous (fun p : (Fin (r + 1) → ℂ) × ℂ ↦ besselNormalizedFrame k p.1 p.2) := by
  refine (continuous_besselDualFrameOfGram k).comp
    (f := fun p : (Fin (r + 1) → ℂ) × ℂ ↦ (-vecMulVec (star p.1) p.1, p.2)) ?_
  exact (continuous_fst.star.matrix_vecMulVec continuous_fst).neg.prodMk continuous_snd

/-- The chosen columns with prescribed cross Gram `Z` against the standard Bessel frame.
The positive coordinate `k` supplies the correction to the self-Gram. If `Z` is invertible
and the last diagonal entry of `Z⁻¹` has norm at most one, the self-Gram equals that of the
standard frame: `-1` in the last diagonal entry and zero everywhere else. -/
noncomputable def besselGramFrame (k : κ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ :=
  besselNormalizedFrame k (Z⁻¹ (last r)) (Real.sqrt (1 - ‖Z⁻¹ (last r) (last r)‖ ^ 2)) * Z

/-- `TauCeti.besselGramFrame k Z` is the normalized frame for the last row of `Z⁻¹`, multiplied
by `Z`. -/
theorem besselGramFrame_def (k : κ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    besselGramFrame k Z =
      besselNormalizedFrame k (Z⁻¹ (last r)) (Real.sqrt (1 - ‖Z⁻¹ (last r) (last r)‖ ^ 2)) * Z :=
  (rfl)

private theorem besselGramFrame_row (k : κ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (i : BesselIndex r κ) :
    (besselGramFrame k Z).row i =
      (besselNormalizedFrame k (Z⁻¹ (last r))
        (Real.sqrt (1 - ‖Z⁻¹ (last r) (last r)‖ ^ 2))).row i ᵥ* Z := by
  rw [besselGramFrame, Matrix.row_mul_eq_vecMul_row]

/-- The `e_i` row is the corresponding coefficient row of the normalized frame multiplied
by `Z`. The coefficient at a non-last index has a factor of `1/2`. -/
theorem besselGramFrame_apply_inl (k : κ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (i : Fin r) (j : Fin (r + 1)) :
    besselGramFrame k Z (.inl i) j =
      (lastCases (-star (Z⁻¹ (last r) i.castSucc) * Z⁻¹ (last r) (last r))
        (fun l ↦ -(star (Z⁻¹ (last r) i.castSucc) * Z⁻¹ (last r) l.castSucc) / 2) ᵥ* Z) j := by
  simpa only [Matrix.row_apply, besselNormalizedFrame, besselDualFrameOfGram_apply,
    Matrix.neg_apply, vecMulVec_apply, Pi.star_apply, neg_mul, Matrix.row_apply'] using
    congrFun (besselGramFrame_row k Z (.inl i)) j

/-- Only the positive coordinate at `k` can be nonzero; its row is a multiple of the last
row of `Z`, with coefficient given by the square root of the inverse-corner defect. -/
@[simp] theorem besselGramFrame_apply_x (k : κ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (i : κ) (j : Fin (r + 1)) :
    besselGramFrame k Z (.inr (.inl (.inl i))) j =
      (if i = k then (Real.sqrt (1 - ‖Z⁻¹ (last r) (last r)‖ ^ 2) : ℂ) else 0) * Z (last r) j := by
  simpa only [Matrix.row_apply, besselNormalizedFrame, besselDualFrameOfGram_apply,
    Matrix.row_apply', Matrix.single_vecMul,
    Pi.smul_apply, smul_eq_mul] using congrFun (besselGramFrame_row k Z (.inr (.inl (.inl i)))) j

/-- The row at the negative coordinate `z` is the negative of the last row of `Z`. -/
@[simp] theorem besselGramFrame_apply_z (k : κ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (j : Fin (r + 1)) :
    besselGramFrame k Z (BesselIndex.z r κ) j = -Z (last r) j := by
  simpa only [Matrix.row_apply, BesselIndex.z, besselNormalizedFrame, besselDualFrameOfGram_apply,
    Matrix.row_apply',
    Matrix.single_vecMul, Pi.smul_apply, smul_eq_mul, neg_one_mul] using
    congrFun (besselGramFrame_row k Z (BesselIndex.z r κ)) j

/-- The row at `e*_i` is row `i.castSucc` of `Z`. -/
@[simp] theorem besselGramFrame_apply_eStar (k : κ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (i : Fin r) (j : Fin (r + 1)) :
    besselGramFrame k Z (.inr (.inr i)) j = Z i.castSucc j := by
  simpa only [Matrix.row_apply, besselNormalizedFrame, besselDualFrameOfGram_apply,
    Matrix.row_apply',
    Matrix.single_one_vecMul] using
    congrFun (besselGramFrame_row k Z (.inr (.inr i))) j

/-- The cross Gram with the standard Bessel frame is `Z`, with no restriction on `Z`. -/
@[simp] theorem besselGramFrame_crossGram [Fintype κ] (k : κ)
    (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    (J * besselGramFrame k Z).submatrix besselFrame id = Z := by
  rw [besselGramFrame, ← Matrix.mul_assoc,
    Matrix.submatrix_mul _ _ besselFrame id id Function.bijective_id]
  simp only [besselNormalizedFrame_cross, Matrix.submatrix_id_id, Matrix.one_mul]

local notation "E" => Matrix.submatrix (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ)
  (Equiv.refl _) (besselFrame (ϱ := r) (κ := κ))

local notation "S" => Matrix.submatrix (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ)
  (Equiv.refl _)
  (snoc (α := fun _ ↦ BesselIndex r κ) (fun j ↦ Sum.inr (Sum.inr j)) (BesselIndex.z r κ))

/-- **Decomposition of the normalized frame**: `TauCeti.besselNormalizedFrame k a t` is `t` at
`(x_k, r)`, plus the column selection `S`, which sends the basis vector of index `j < r` to `e*_j`
and the last one to `z`, times `diagonal (snoc 1 (-1))`, which negates the last column. It then
subtracts the rank-one part `ā_j a_l w_l` in the rows `e_j`, with `w_l = 1/2` for `l < r` and
`w_r = 1`: the standard frame `E` (sending `j < r` to `e_j` and the last index to `z`) times
`diagonal (snoc 1 0)`, which drops the `z` column, times `vecMulVec (star a) a`, times
`diagonal (snoc (1/2) 1)`. -/
theorem besselNormalizedFrame_eq (k : κ) (a : Fin (r + 1) → ℂ) (t : ℂ) :
    besselNormalizedFrame k a t =
      single (Sum.inr (Sum.inl (Sum.inl k)) : BesselIndex r κ) (last r) t +
        S * diagonal (snoc (1 : Fin r → ℂ) (-1)) -
        E * diagonal (snoc (1 : Fin r → ℂ) 0) * vecMulVec (star a) a *
          diagonal (snoc (fun _ : Fin r ↦ (2⁻¹ : ℂ)) 1) := by
  ext i j
  rcases i with i | ((i | ⟨⟩) | i) <;> induction j using lastCases <;>
    simp [besselNormalizedFrame, besselDualFrameOfGram_apply, Matrix.mul_apply, vecMulVec_apply,
      Matrix.one_apply, diagonal_apply, Fin.sum_univ_castSucc, single_apply,
      (Fin.castSucc_ne_last _).symm, eq_comm (a := k)] <;>
    grind

/-- The dual vector `e*_m` in terms of the normalized frame `Φ` and the standard frame `E`: for
`m < r`, `e*_m = Φ e_m + E β` with `β_i = ā_i a_m / 2` for `i < r` and `β_r = 0`. -/
theorem single_eStar_eq_besselNormalizedFrame_mulVec_add (k : κ) (a : Fin (r + 1) → ℂ)
    (t : ℂ) (m : Fin r) :
    Pi.single (Sum.inr (Sum.inr m)) 1 =
      besselNormalizedFrame k a t *ᵥ Pi.single m.castSucc 1 +
        E *ᵥ lastCases 0 (fun i ↦ star (a i.castSucc) * a m.castSucc / 2) := by
  ext i
  rcases i with i | ((i | i) | i) <;>
    simp [besselNormalizedFrame_def, besselDualFrameOfGram_apply, vecMulVec_apply,
      Matrix.mulVec_eq_sum, Matrix.one_apply, Fin.sum_univ_castSucc, (Fin.castSucc_lt_last m).ne,
      Pi.single_apply, eq_comm]
  ring

/-- The cross Gram `Eᴴ J Φ` with the standard frame `E` as a matrix product: it is `Z`. -/
theorem besselGramFrame_crossGram_left [Fintype κ] (k : κ)
    (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) : Eᴴ * J * besselGramFrame k Z = Z := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun₂ (besselGramFrame_crossGram k Z) i j

/-- The conjugate cross Gram `Φᴴ J E` with the standard frame `E` is `Zᴴ`. -/
theorem besselGramFrame_crossGram_right [Fintype κ] (k : κ)
    (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) : (besselGramFrame k Z)ᴴ * J * E = Zᴴ := by
  have hJ : (J).IsHermitian := isHermitian_hyperbolicGram (isHermitian_middleGram (by simp))
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hJ.eq] using
    congrArg conjTranspose (besselGramFrame_crossGram_left k Z)

/-- At every invertible `Z` with inverse corner of norm at most one, the chosen frame has the
same self-Gram as the standard frame: the last diagonal entry is `-1` and all others are zero. -/
theorem besselGramFrame_selfGram [Fintype κ] (k : κ) {Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
    (hZ : IsUnit Z) (h : ‖Z⁻¹ (last r) (last r)‖ ≤ 1) :
    (besselGramFrame k Z)ᴴ * J * besselGramFrame k Z = single (last r) (last r) (-1) := by
  let a := Z⁻¹.row (last r)
  let t := Real.sqrt (1 - ‖a (last r)‖ ^ 2)
  have ht_sq : t ^ 2 = 1 - ‖a (last r)‖ ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (by
      simpa [a] using pow_le_pow_left₀ (norm_nonneg _) h 2))
  have ht : star (t : ℂ) * t = 1 - star (a (last r)) * a (last r) := by
    simpa only [Complex.star_def, Complex.conj_ofReal, Complex.conj_mul', Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_mul, pow_two] using congrArg Complex.ofReal ht_sq
  have hrow : a ᵥ* Z = Pi.single (last r) 1 := by
    dsimp only [a]
    rw [← Matrix.row_mul_eq_vecMul_row,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hZ)]
    funext j
    simp only [Matrix.row_apply, Matrix.one_eq_pi_single]
  calc
    _ = Zᴴ * ((besselNormalizedFrame k a t)ᴴ * J * besselNormalizedFrame k a t) * Z := by
      simp only [besselGramFrame, conjTranspose_mul, Matrix.mul_assoc, a, t, Matrix.row_apply']
    _ = -vecMulVec (star (a ᵥ* Z)) (a ᵥ* Z) := by
      rw [besselNormalizedFrame_gram k a t ht]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
        Matrix.mulVec_conjTranspose, star_star]
    _ = _ := by
      rw [hrow, Pi.star_single, star_one, ← Matrix.single_eq_single_vecMulVec_single,
        Matrix.single_neg]

/-- The Bessel frame construction is continuous on the whole invertible locus, not just where
its self-Gram equals that of the standard frame. -/
theorem continuousOn_besselGramFrame (k : κ) :
    ContinuousOn (besselGramFrame (r := r) k) {Z | IsUnit Z} := by
  unfold besselGramFrame
  intro Z hZ
  have hinv :=
    continuous_id.continuousAt.matrix_inv ((Matrix.isUnit_iff_isUnit_det Z).mp hZ).ne_zero
  have hrow : ContinuousAt (fun M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ ↦
      M⁻¹ (last r)) Z := (continuous_apply _).continuousAt.comp hinv
  have ha := (continuous_apply (last r)).continuousAt.comp hrow
  have ht : ContinuousAt (fun M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ ↦
      (Real.sqrt (1 - ‖M⁻¹ (last r) (last r)‖ ^ 2) : ℂ)) Z := by
    exact Complex.continuous_ofReal.continuousAt.comp
      (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (ha.norm.pow 2)))
  have hframe := (continuous_besselNormalizedFrame k).continuousAt.comp (hrow.prodMk ht)
  exact ((continuous_fst.matrix_mul continuous_snd).continuousAt.comp
    (hframe.prodMk continuousAt_id)).continuousWithinAt

end TauCeti
